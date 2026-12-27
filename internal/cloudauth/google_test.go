package cloudauth

import (
	"context"
	"crypto"
	"crypto/rsa"
	"crypto/sha256"
	"encoding/base64"
	"encoding/json"
	"errors"
	"fmt"
	"net/http"
	"net/http/httptest"
	"strings"
	"sync"
	"testing"
	"time"
)

func FakeKey(t testing.TB, tokenURL string) ([]byte, *rsa.PrivateKey) {
	b, k, err := NewServiceAccountKey(tokenURL)
	if err != nil {
		t.Fatal(err)
	}
	return b, k
}

// fakeOAuth verifies the JWT bearer assertion as Google's token endpoint does and answers a
// token valid for ttl seconds (or fails with status fail when set).
type fakeOAuth struct {
	pub        *rsa.PublicKey
	ttl        int64
	fail       int
	mu         sync.Mutex
	calls      int
	lastClaims map[string]any
}

func (f *fakeOAuth) ServeHTTP(w http.ResponseWriter, r *http.Request) {
	f.mu.Lock()
	defer f.mu.Unlock()
	f.calls++
	if f.fail != 0 {
		w.WriteHeader(f.fail)
		fmt.Fprint(w, `{"error":"invalid_grant","error_description":"bad key"}`)
		return
	}
	r.ParseForm()
	if r.Form.Get("grant_type") != "urn:ietf:params:oauth:grant-type:jwt-bearer" {
		w.WriteHeader(400)
		return
	}
	parts := strings.Split(r.Form.Get("assertion"), ".")
	if len(parts) != 3 {
		w.WriteHeader(400)
		return
	}
	sig, _ := base64.RawURLEncoding.DecodeString(parts[2])
	sum := sha256.Sum256([]byte(parts[0] + "." + parts[1]))
	if rsa.VerifyPKCS1v15(f.pub, crypto.SHA256, sum[:], sig) != nil {
		w.WriteHeader(401)
		fmt.Fprint(w, `{"error":"invalid_grant","error_description":"signature"}`)
		return
	}
	cb, _ := base64.RawURLEncoding.DecodeString(parts[1])
	json.Unmarshal(cb, &f.lastClaims)
	fmt.Fprintf(w, `{"access_token":"tok-%d","expires_in":%d,"token_type":"Bearer"}`, f.calls, f.ttl)
}

func TestTokenFlow(t *testing.T) {
	f := &fakeOAuth{ttl: 3600}
	srv := httptest.NewServer(f)
	defer srv.Close()
	key, pk := FakeKey(t, srv.URL+"/token")
	f.pub = &pk.PublicKey
	now := time.Unix(1_800_000_000, 0)
	ts := NewTokenSource(srv.Client())
	ts.Scope = testScope
	ts.Now = func() time.Time { return now }

	tok, err := ts.Token(context.Background(), key)
	if err != nil || tok != "tok-1" {
		t.Fatalf("first token %q %v", tok, err)
	}
	c := f.lastClaims
	if c["iss"] != "sa@proj.iam.gserviceaccount.com" || c["aud"] != srv.URL+"/token" || c["scope"] != testScope {
		t.Fatalf("claims %v", c)
	}
	// Cached across calls, also concurrent ones.
	var wg sync.WaitGroup
	for i := 0; i < 20; i++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			if tk, err := ts.Token(context.Background(), key); err != nil || tk != "tok-1" {
				t.Errorf("cached token %q %v", tk, err)
			}
		}()
	}
	wg.Wait()
	if f.calls != 1 {
		t.Fatalf("token endpoint called %d times, want 1", f.calls)
	}
	// 54 minutes later: still more than the 5 minute margin left.
	now = now.Add(54 * time.Minute)
	if tk, _ := ts.Token(context.Background(), key); tk != "tok-1" || f.calls != 1 {
		t.Fatalf("at 54 min: %q after %d calls", tk, f.calls)
	}
	// 56 minutes: within the margin, refreshed before expiry.
	now = now.Add(2 * time.Minute)
	if tk, _ := ts.Token(context.Background(), key); tk != "tok-2" || f.calls != 2 {
		t.Fatalf("at 56 min: %q after %d calls", tk, f.calls)
	}
}

func TestTokenErrors(t *testing.T) {
	f := &fakeOAuth{fail: 400}
	srv := httptest.NewServer(f)
	defer srv.Close()
	key, _ := FakeKey(t, srv.URL+"/token")
	ts := NewTokenSource(srv.Client())
	ts.Scope = testScope
	_, err := ts.Token(context.Background(), key)
	var te *TokenError
	if !errors.As(err, &te) || te.Status != 400 || !strings.Contains(te.Msg, "invalid_grant") {
		t.Fatalf("error %v", err)
	}
	if _, err := ts.Token(context.Background(), []byte(`{"client_email":"x"}`)); err == nil {
		t.Fatal("a key without private_key must fail")
	}
	srv.Close()
	if _, err := ts.Token(context.Background(), key); !errors.As(err, &te) || te.Status != 0 {
		t.Fatalf("unreachable endpoint: %v", err)
	}
}

const testScope = "https://www.googleapis.com/auth/cloud-platform"
