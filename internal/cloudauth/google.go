package cloudauth

import (
	"context"
	"crypto"
	"crypto/rand"
	"crypto/rsa"
	"crypto/sha256"
	"crypto/x509"
	"encoding/base64"
	"encoding/json"
	"encoding/pem"
	"errors"
	"fmt"
	"io"
	"net/http"
	"net/url"
	"strings"
	"sync"
	"time"
)

// ServiceAccount is the part of a Google service-account key file the token flow reads.
type ServiceAccount struct {
	ClientEmail  string `json:"client_email"`
	PrivateKeyID string `json:"private_key_id"`
	PrivateKey   string `json:"private_key"`
	TokenURI     string `json:"token_uri"`
	ProjectID    string `json:"project_id"`
}

// ParseServiceAccount reads a service-account key file's JSON.
func ParseServiceAccount(b []byte) (*ServiceAccount, *rsa.PrivateKey, error) {
	var sa ServiceAccount
	if err := json.Unmarshal(b, &sa); err != nil {
		return nil, nil, fmt.Errorf("service account key: not JSON")
	}
	if sa.ClientEmail == "" || sa.PrivateKey == "" {
		return nil, nil, fmt.Errorf("service account key: client_email or private_key missing")
	}
	blk, _ := pem.Decode([]byte(sa.PrivateKey))
	if blk == nil {
		return nil, nil, fmt.Errorf("service account key: private_key is not PEM")
	}
	var key *rsa.PrivateKey
	if k, err := x509.ParsePKCS8PrivateKey(blk.Bytes); err == nil {
		rk, ok := k.(*rsa.PrivateKey)
		if !ok {
			return nil, nil, fmt.Errorf("service account key: not an RSA key")
		}
		key = rk
	} else if k, err2 := x509.ParsePKCS1PrivateKey(blk.Bytes); err2 == nil {
		key = k
	} else {
		return nil, nil, fmt.Errorf("service account key: private_key unreadable")
	}
	return &sa, key, nil
}

// Assertion is the signed JWT (RS256) a service account exchanges for an access token.
func Assertion(sa *ServiceAccount, key *rsa.PrivateKey, aud, scope string, now time.Time) (string, error) {
	enc := base64.RawURLEncoding
	h, _ := json.Marshal(map[string]string{"alg": "RS256", "typ": "JWT", "kid": sa.PrivateKeyID})
	c, _ := json.Marshal(map[string]any{"iss": sa.ClientEmail, "scope": scope, "aud": aud,
		"iat": now.Unix(), "exp": now.Add(time.Hour).Unix()})
	signing := enc.EncodeToString(h) + "." + enc.EncodeToString(c)
	sum := sha256.Sum256([]byte(signing))
	sig, err := rsa.SignPKCS1v15(rand.Reader, key, crypto.SHA256, sum[:])
	if err != nil {
		return "", err
	}
	return signing + "." + enc.EncodeToString(sig), nil
}

// TokenError is a token endpoint's refusal or failure.
type TokenError struct {
	Status int
	Msg    string
}

func (e *TokenError) Error() string {
	return fmt.Sprintf("oauth token endpoint: status %d: %s", e.Status, e.Msg)
}

type token struct {
	value   string
	expires time.Time
}

// TokenSource exchanges service-account keys for access tokens and caches each until shortly
// before it expires (RefreshBefore), so one exchange serves many requests.
type TokenSource struct {
	Client        *http.Client
	Now           func() time.Time
	RefreshBefore time.Duration
	// TokenURL overrides the key file's token_uri (tests, private endpoints).
	TokenURL string
	// DefaultTokenURL is the token endpoint of a key file without token_uri, and Scope the scope
	// the token is asked for: the provider adapter that uses the source sets both.
	DefaultTokenURL string
	Scope           string

	mu     sync.Mutex
	cache  map[string]token
	inProg map[string]*sync.Mutex
	// Exchanges counts token-endpoint calls (tests).
	Exchanges int
}

// NewTokenSource is a token source with a 5-minute refresh margin.
func NewTokenSource(c *http.Client) *TokenSource {
	return &TokenSource{Client: c, Now: time.Now, RefreshBefore: 5 * time.Minute, cache: map[string]token{},
		inProg: map[string]*sync.Mutex{}}
}

// Token answers an access token for the key file's JSON.
func (ts *TokenSource) Token(ctx context.Context, keyJSON []byte) (string, error) {
	id := string(sha256Sum(keyJSON))
	ts.mu.Lock()
	if t, ok := ts.cache[id]; ok && ts.Now().Add(ts.RefreshBefore).Before(t.expires) {
		ts.mu.Unlock()
		return t.value, nil
	}
	m := ts.inProg[id]
	if m == nil {
		m = &sync.Mutex{}
		ts.inProg[id] = m
	}
	ts.mu.Unlock()
	m.Lock() // one exchange at a time per key
	defer m.Unlock()
	ts.mu.Lock()
	if t, ok := ts.cache[id]; ok && ts.Now().Add(ts.RefreshBefore).Before(t.expires) {
		ts.mu.Unlock()
		return t.value, nil
	}
	ts.mu.Unlock()
	t, err := ts.exchange(ctx, keyJSON)
	if err != nil {
		return "", err
	}
	ts.mu.Lock()
	ts.cache[id] = t
	ts.mu.Unlock()
	return t.value, nil
}

func sha256Sum(b []byte) []byte {
	s := sha256.Sum256(b)
	return s[:]
}

func (ts *TokenSource) exchange(ctx context.Context, keyJSON []byte) (token, error) {
	sa, key, err := ParseServiceAccount(keyJSON)
	if err != nil {
		return token{}, err
	}
	aud := sa.TokenURI
	if ts.TokenURL != "" {
		aud = ts.TokenURL
	}
	if aud == "" {
		aud = ts.DefaultTokenURL
	}
	if aud == "" {
		return token{}, fmt.Errorf("service account key: no token_uri")
	}
	now := ts.Now()
	jwt, err := Assertion(sa, key, aud, ts.Scope, now)
	if err != nil {
		return token{}, err
	}
	form := url.Values{"grant_type": {"urn:ietf:params:oauth:grant-type:jwt-bearer"}, "assertion": {jwt}}
	req, err := http.NewRequestWithContext(ctx, "POST", aud, strings.NewReader(form.Encode()))
	if err != nil {
		return token{}, err
	}
	req.Header.Set("content-type", "application/x-www-form-urlencoded")
	ts.mu.Lock()
	ts.Exchanges++
	ts.mu.Unlock()
	resp, err := ts.Client.Do(req)
	if err != nil {
		return token{}, &TokenError{0, err.Error()}
	}
	defer resp.Body.Close()
	b, _ := io.ReadAll(io.LimitReader(resp.Body, 1<<20))
	if resp.StatusCode != 200 {
		var e struct {
			Error string `json:"error"`
			Desc  string `json:"error_description"`
		}
		json.Unmarshal(b, &e)
		msg := strings.TrimSpace(e.Error + " " + e.Desc)
		if msg == "" {
			msg = "refused"
		}
		return token{}, &TokenError{resp.StatusCode, msg}
	}
	var t struct {
		AccessToken string `json:"access_token"`
		ExpiresIn   int64  `json:"expires_in"`
	}
	if json.Unmarshal(b, &t) != nil || t.AccessToken == "" {
		return token{}, &TokenError{resp.StatusCode, "no access_token in the answer"}
	}
	if t.ExpiresIn <= 0 {
		t.ExpiresIn = 3600
	}
	return token{t.AccessToken, now.Add(time.Duration(t.ExpiresIn) * time.Second)}, nil
}

// ErrNoKey is a provider whose key file could not be read.
var ErrNoKey = errors.New("no credentials")

// NewServiceAccountKey makes a throwaway service-account key file (2048-bit RSA) whose token_uri is
// tokenURL: for tests against a fake token endpoint.
func NewServiceAccountKey(tokenURL string) ([]byte, *rsa.PrivateKey, error) {
	k, err := rsa.GenerateKey(rand.Reader, 2048)
	if err != nil {
		return nil, nil, err
	}
	der, _ := x509.MarshalPKCS8PrivateKey(k)
	p := pem.EncodeToMemory(&pem.Block{Type: "PRIVATE KEY", Bytes: der})
	b, _ := json.Marshal(map[string]string{"type": "service_account", "project_id": "proj", "private_key_id": "kid1",
		"private_key": string(p), "client_email": "sa@proj.iam.gserviceaccount.com", "token_uri": tokenURL})
	return b, k, nil
}
