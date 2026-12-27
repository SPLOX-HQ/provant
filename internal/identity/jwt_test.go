package identity

import (
	"crypto/ed25519"
	"encoding/base64"
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"sync"
	"syscall"
	"testing"
	"time"

	"github.com/SPLOX-HQ/provant/internal/core"
)

const (
	header = `{"alg":"EdDSA","kid":"k1","typ":"JWT"}`
	claims = `{"iss":"fixture","exp":101,"nbf":100,"aud":["other","gateway"]}`
)

func generate(t *testing.T) ed25519.PrivateKey {
	t.Helper()
	_, key, err := ed25519.GenerateKey(nil)
	if err != nil {
		t.Fatal(err)
	}
	return key
}

func signed(key ed25519.PrivateKey, h, p string) string {
	encode := base64.RawURLEncoding.EncodeToString
	msg := encode([]byte(h)) + "." + encode([]byte(p))
	return msg + "." + encode(ed25519.Sign(key, []byte(msg)))
}

func publicJWK(key ed25519.PrivateKey) string {
	x := base64.RawURLEncoding.EncodeToString(key.Public().(ed25519.PublicKey))
	return `{"kty":"OKP","crv":"Ed25519","kid":"k1","x":"` + x + `","alg":"EdDSA","use":"sig","key_ops":["verify"]}`
}

func write(t *testing.T, path, text string) {
	t.Helper()
	if err := os.WriteFile(path, []byte(text), 0600); err != nil {
		t.Fatal(err)
	}
}

func fixture(t *testing.T) (Config, ed25519.PrivateKey) {
	t.Helper()
	dir := t.TempDir()
	c := Config{Issuer: "fixture", Audience: "gateway", JWKSFile: filepath.Join(dir, "keys.json"),
		SecretFile: filepath.Join(dir, "secret"), URL: "https://identity.invalid/check"}
	key := generate(t)
	write(t, c.JWKSFile, `{"keys":[`+publicJWK(key)+`]}`)
	write(t, c.SecretFile, "synthetic-only\r\n")
	return c, key
}

func engine(t *testing.T) Judge {
	t.Helper()
	c, err := core.FromEnv("../../core/app")
	if err != nil {
		t.Fatal(err)
	}
	return c
}

func mustClient(t *testing.T, cfg Config) *Client {
	t.Helper()
	c, err := New(cfg, engine(t))
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(c.http.CloseIdleConnections)
	return c
}

func TestVerify(t *testing.T) {
	cfg, key := fixture(t)
	c := mustClient(t, cfg)
	now := time.Unix(100, 0)
	good := signed(key, header, claims)
	if err := c.Verify(good, now); err != nil {
		t.Fatal(err)
	}
	if c.Verify(good, now.Add(time.Second)) == nil || c.Verify(good, now.Add(-time.Second)) == nil {
		t.Fatal("accepted outside [nbf, exp)")
	}
	for _, h := range []string{
		`{"alg":"none","kid":"k1"}`, `{"alg":"HS256","kid":"k1"}`, `{"alg":"EdDSA"}`,
		`{"alg":"EdDSA","kid":""}`, `{"alg":"EdDSA","kid":"wrong"}`, `{"alg":"EdDSA","kid":1}`,
		`{"alg":"EdDSA","kid":"bad","k\u0069d":"k1"}`, `{"ALG":"none","alg":"EdDSA","kid":"k1"}`,
		`{"alg":"EdDSA","kid":"k1","crit":["b64"],"b64":false}`, `{"alg":"EdDSA","kid":"k1","jku":"https://invalid"}`,
		`{"alg":"EdDSA","kid":"k1","jwk":{}}`, `{"alg":"EdDSA","kid":"k1","typ":null}`, header + `{}`,
	} {
		if c.Verify(signed(key, h, claims), now) == nil {
			t.Errorf("accepted header %s", h)
		}
	}
	for _, p := range []string{
		`{}`, `{"iss":"fixture","aud":"gateway"}`, `{"exp":101,"aud":"gateway"}`,
		`{"iss":"fixture","exp":101}`, `{"iss":"fixture","exp":101,"aud":"else"}`,
		`{"iss":"fixture","exp":101,"aud":["gateway",null]}`, `{"iss":"fixture","exp":101,"aud":[]}`,
		strings.Replace(claims, "fixture", "Fixture", 1), strings.Replace(claims, "101", `"101"`, 1),
		strings.Replace(claims, "101", "101.5", 1), strings.Replace(claims, "101", "9223372036854775808", 1),
		strings.Replace(claims, "100", "null", 1), `{"exp":1,` + claims[1:], `{"\u0069ss":"bad",` + claims[1:],
		`{"extra":{"d":1,"d":2},` + claims[1:], `{"x":"\ud800",` + claims[1:], claims + ` null`,
	} {
		if c.Verify(signed(key, header, p), now) == nil {
			t.Errorf("accepted claims %s", p)
		}
	}
	for _, raw := range []string{"", "Bearer " + good, good + "=", good + ".", good[:len(good)-1], good[:5] + "\n" + good[5:],
		signed(generate(t), header, claims), strings.Repeat("a", maxToken+1)} {
		if err := c.Verify(raw, now); err == nil || (raw != "" && strings.Contains(err.Error(), raw)) {
			t.Error("invalid token accepted or echoed")
		}
	}
	cfg.Audience = ""
	if err := mustClient(t, cfg).Verify(signed(key, `{"alg":"EdDSA","kid":"k1"}`, `{"iss":"fixture","exp":101}`), now); err != nil {
		t.Fatal(err)
	}
}

func TestJWKSRejected(t *testing.T) {
	cfg, key := fixture(t)
	jwk := publicJWK(key)
	for _, str := range []string{
		"", "{}", jwk + "," + jwk, `{"kid":"bad",` + jwk[1:], `{"d":"private",` + jwk[1:],
		strings.Replace(jwk, `"EdDSA"`, `"none"`, 1), strings.Replace(jwk, "Ed25519", "Ed448", 1),
		strings.Replace(jwk, "OKP", "RSA", 1), strings.Replace(jwk, `"sig"`, `"enc"`, 1),
		strings.Replace(jwk, `"verify"`, `"sign"`, 1), strings.Replace(jwk, `"x":"`, `"x":"xx`, 1),
		strings.Replace(jwk, "k1", " ", 1), strings.Repeat(" ", maxJWKS) + jwk,
		`{"kty":"OKP","crv":"Ed25519","kid":"k1","x":"` + strings.Repeat("A", 43) + `"}`,
	} {
		write(t, cfg.JWKSFile, `{"keys":[`+str+`]}`)
		if _, err := New(cfg, engine(t)); err == nil {
			t.Errorf("accepted invalid JWK (length %d)", len(str))
		}
	}
}

func TestDeviceKeySet(t *testing.T) {
	cfg, key := fixture(t)
	keys := make([]string, 1024)
	for i := range keys {
		keys[i] = strings.Replace(publicJWK(key), `"kid":"k1"`, fmt.Sprintf(`"kid":"k%d"`, i), 1)
	}
	write(t, cfg.JWKSFile, `{"keys":[`+strings.Join(keys, ",")+`]}`)
	if err := mustClient(t, cfg).Verify(signed(key, header, claims), time.Unix(100, 0)); err != nil {
		t.Fatal(err)
	}
}

func TestRotation(t *testing.T) {
	cfg, first := fixture(t)
	second := generate(t)
	now := time.Unix(100, 0)
	old, next := signed(first, header, claims), signed(second, header, claims)
	file := cfg.JWKSFile
	replace := func(s string) {
		t.Helper()
		write(t, file+".new", s)
		if err := os.Chtimes(file+".new", now, now); err != nil {
			t.Fatal(err)
		}
		if err := os.Rename(file+".new", file); err != nil {
			t.Fatal(err)
		}
	}
	// Same kid, length and timestamps. Removal must work even without a kid miss.
	replace(`{"keys":[` + publicJWK(first) + `]}`)
	c := mustClient(t, cfg)
	if c.Verify(old, now) != nil || c.Verify(next, now) == nil {
		t.Fatal("wrong pre-rotation result")
	}
	replace(`{"keys":[` + publicJWK(second) + `]}`)
	var wg sync.WaitGroup
	for range 16 {
		wg.Go(func() {
			if c.Verify(old, now) == nil || c.Verify(next, now) != nil {
				t.Error("wrong post-rotation result")
			}
		})
	}
	wg.Wait()
	replace(`{"keys":[]}`)
	if c.Verify(next, now) == nil {
		t.Fatal("used stale key on broken replacement")
	}
	replace(fmt.Sprintf(`{"keys":[%s,%s]}`, publicJWK(first), strings.Replace(publicJWK(second), "k1", "k2", 1)))
	if c.Verify(old, now) != nil || c.Verify(signed(second, strings.Replace(header, "k1", "k2", 1), claims), now) != nil {
		t.Fatal("did not recover with overlapping keys")
	}
	if err := os.Remove(file); err != nil {
		t.Fatal(err)
	}
	if c.Verify(old, now) == nil {
		t.Fatal("used removed key set")
	}
	if err := syscall.Mkfifo(file, 0600); err != nil {
		t.Fatal(err)
	}
	if c.Verify(old, now) == nil {
		t.Fatal("accepted non-regular key set")
	}
}
