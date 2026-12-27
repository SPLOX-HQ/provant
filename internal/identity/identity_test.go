package identity

import (
	"context"
	"crypto/ed25519"
	"encoding/json"
	"fmt"
	"io"
	"maps"
	"net/http"
	"net/http/httptest"
	"os"
	"strings"
	"sync/atomic"
	"testing"
	"time"
)

func TestNew(t *testing.T) {
	cfg, _ := fixture(t)
	for _, endpoint := range []string{"http://127.0.0.1:8000/check", "http://[::1]/", "https://issuer.invalid:8443/path"} {
		cfg.URL = endpoint
		mustClient(t, cfg)
	}
	for _, endpoint := range []string{"", "authorize", "file:///tmp/file", "http://localhost", "http://127.1", "http://127.0.0.1.invalid",
		"http://192.0.2.1/", "http://[::]", "https:///check", "https://user:pass@issuer.invalid", "https://issuer.invalid#frag",
		"https://issuer.invalid/?s=secret", "https://issuer.invalid:0/", "http://127.0.0.1:65536", "http://[::1%25zone]/",
		"https://issuer..invalid/", "https://issuer.invalid/%0d%0a", "https://[bad]/"} {
		bad := cfg
		bad.URL = endpoint
		if _, err := New(bad, engine(t)); err == nil {
			t.Errorf("accepted URL %q", endpoint)
		}
	}
	for _, field := range []string{"issuer", "audience", "secret", "keys"} {
		bad := cfg
		switch field {
		case "issuer":
			bad.Issuer = ""
		case "audience":
			bad.Audience = " "
		case "secret":
			bad.SecretFile = ""
		case "keys":
			bad.JWKSFile = t.TempDir()
		}
		if _, err := New(bad, engine(t)); err == nil {
			t.Errorf("accepted invalid %s", field)
		}
	}
	for _, secret := range []string{"", "\n", " ", "synthetic-only\r\nsecond", "synthetic-only\x00", strings.Repeat("x", maxSecret+1)} {
		write(t, cfg.SecretFile, secret)
		if _, err := New(cfg, engine(t)); err == nil || strings.Contains(err.Error(), "synthetic-only") {
			t.Error("accepted or echoed invalid secret")
		}
	}
}

func liveGrant(key ed25519.PrivateKey) string {
	return signed(key, header, fmt.Sprintf(`{"iss":"fixture","aud":"gateway","exp":%d,"user":"not-authoritative"}`, time.Now().Add(time.Hour).Unix()))
}

func TestAuthorize(t *testing.T) {
	cfg, key := fixture(t)
	raw := liveGrant(key)
	var hits atomic.Int32
	srv := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		hits.Add(1)
		if r.Method != "POST" || r.RequestURI != "/prefix/authorize" || r.Header.Get("Authorization") != "Bearer "+raw ||
			r.Header.Get("X-Gateway-Secret") != "synthetic-only" || r.Header.Get("Content-Type") != "application/json" {
			t.Error("wrong request target or headers")
		}
		var body map[string]string
		if json.NewDecoder(r.Body).Decode(&body) != nil || !maps.Equal(body, map[string]string{"id": "req_1", "api": "responses", "model": "public route"}) {
			t.Error("unexpected authorization body")
		}
		io.WriteString(w, `{"allowed":true,"user":"u","account":"payer","model":"public route","attributes":{"tenant.id":"one","scope":"read only"}}`)
	}))
	defer srv.Close()
	cfg.URL = srv.URL + "/prefix/authorize"
	c := mustClient(t, cfg)
	tr := c.http.Transport.(*http.Transport)
	if tr.Proxy != nil || c.http.Timeout <= 0 || tr.MaxResponseHeaderBytes <= 0 || tr.MaxConnsPerHost <= 0 {
		t.Fatal("unbounded or proxied authorization client")
	}
	status, answer := c.Authorize(t.Context(), raw, "req_1", "public route", "responses")
	p, code := decision(t, "public route", status, answer)
	if status != 200 || code != 200 || p.User != "u" || p.Account != "payer" ||
		!maps.Equal(p.Attributes, map[string]string{"tenant.id": "one", "scope": "read only"}) {
		t.Fatalf("got %v, %d", p, code)
	}
	for _, bad := range []string{"not-a-jwt", signed(key, header, claims)} {
		if status, answer := c.Authorize(t.Context(), bad, "req_1", "route", "chat"); status != 401 || answer != nil {
			t.Errorf("got %v, %d, want no question asked", answer, status)
		}
	}
	ctx, cancel := context.WithCancel(t.Context())
	cancel()
	if status, _ := c.Authorize(ctx, raw, "req_1", "public route", "responses"); status != 0 {
		t.Fatal("canceled authorization did not fail closed")
	}
	if err := os.Remove(cfg.JWKSFile); err != nil {
		t.Fatal(err)
	}
	if status, _ := c.Authorize(t.Context(), raw, "req_1", "route", "chat"); status != 0 || hits.Load() != 1 {
		t.Fatal("local failure reached authority or did not fail closed")
	}
}

const allow = `{"allowed":true,"user":"u","account":"a","model":"m"}`

type caller struct {
	User, Account string
	Attributes    map[string]string
}

// decision is who the core says the caller is by an answer of the authority, or the status it is refused with.
func decision(t *testing.T, model string, status int, answer map[string]any) (caller, int) {
	t.Helper()
	var a struct {
		caller
		Refused *struct{ Status int }
	}
	if err := engine(t).RunJSON("principal", map[string]any{"model": model, "status": status, "answer": answer, "issuer": "fixture"}, &a); err != nil {
		t.Fatal(err)
	}
	if a.Refused != nil {
		return a.caller, a.Refused.Status
	}
	return a.caller, 200
}

func TestDecisions(t *testing.T) {
	if p, code := decision(t, "m", 200, parseObject([]byte(allow))); code != 200 || p.User != "u" || len(p.Attributes) != 0 {
		t.Fatal("optional attributes required")
	}
	if _, code := decision(t, "m", 200, parseObject([]byte(`{"allowed":false}`))); code != 403 {
		t.Fatal("explicit refusal ignored")
	}
	malformed := []string{
		`null`, `{}`, `[]`, allow + `{}`, allow + ` junk`, `{"user":"u","account":"a","model":"m"}`,
		`{"allowed":false,` + allow[1:], `{"all\u006fwed":false,` + allow[1:], `{"USER":"other",` + allow[1:],
		`{"unknown":true,` + allow[1:], strings.Replace(allow, "true", `"true"`, 1), strings.Replace(allow, "true", `[]`, 1),
		strings.Replace(allow, `"u"`, `"key:reserved"`, 1), strings.Replace(allow, `"u"`, `null`, 1),
		strings.Replace(allow, `"a"`, `" "`, 1), strings.Replace(allow, `"m"`, `"other"`, 1),
		strings.Replace(allow, `"u"`, `"\ud800"`, 1), strings.Replace(allow, `"u"`, "\"\xff\"", 1),
	}
	for _, attrs := range []string{`null`, `[]`, `{"x":null}`, `{"x":1}`, `{"x":{}}`, `{"x":""}`, `{"x":"a\nb"}`,
		`{"":"x"}`, `{"bad key":"x"}`, `{"a":"one","\u0061":"two"}`, `{"a":"one","A":"two"}`,
		`{"` + strings.Repeat("x", 65) + `":"v"}`, `{"x":"` + strings.Repeat("x", 257) + `"}`,
		strings.Repeat("[", 40) + strings.Repeat("]", 40)} {
		malformed = append(malformed, `{"attributes":`+attrs+`,`+allow[1:])
	}
	tooMany := make(map[string]string)
	for i := range 33 {
		tooMany[fmt.Sprintf("field%d", i)] = "v"
	}
	attrs, _ := json.Marshal(tooMany)
	malformed = append(malformed, `{"attributes":`+string(attrs)+`,`+allow[1:])
	for i, body := range malformed {
		if p, status := decision(t, "m", 200, parseObject([]byte(body))); p.User != "" || status != 503 {
			t.Errorf("malformed decision %d: %v, %d", i, p, status)
		}
	}
}

func TestHTTPFailures(t *testing.T) {
	cfg, key := fixture(t)
	raw := liveGrant(key)
	var leaked atomic.Bool
	other := httptest.NewServer(http.HandlerFunc(func(http.ResponseWriter, *http.Request) { leaked.Store(true) }))
	defer other.Close()
	for _, tc := range []struct{ status, want int }{{401, 401}, {403, 403}, {404, 404}, {503, 503}, {402, 402}, {429, 503}, {500, 503}, {201, 503}, {302, 503}, {307, 503}, {308, 503}, {200, 503}} {
		srv := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
			w.Header().Set("Location", other.URL)
			w.WriteHeader(tc.status)
			io.WriteString(w, allow)
			if tc.status == 200 {
				io.WriteString(w, strings.Repeat(" ", maxResponse))
			}
		}))
		cfg.URL = srv.URL
		status, answer := mustClient(t, cfg).Authorize(t.Context(), raw, "req_a", "m", "chat")
		srv.Close()
		if _, code := decision(t, "m", status, answer); status != tc.status || code != tc.want || leaked.Load() {
			t.Errorf("status %d: got %d or leaked a request", tc.status, status)
		}
	}
}

func TestContextBoundsBodyRead(t *testing.T) {
	cfg, key := fixture(t)
	srv := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		io.Copy(io.Discard, r.Body)
		io.WriteString(w, allow)
		w.(http.Flusher).Flush()
		<-r.Context().Done()
	}))
	defer srv.Close()
	cfg.URL = srv.URL
	c := mustClient(t, cfg)
	ctx, cancel := context.WithTimeout(t.Context(), 100*time.Millisecond)
	defer cancel()
	if status, answer := c.Authorize(ctx, liveGrant(key), "req_a", "m", "chat"); status != 200 || answer != nil || ctx.Err() == nil {
		t.Fatal("accepted an incomplete response")
	}
}
