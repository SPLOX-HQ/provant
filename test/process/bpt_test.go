package process

import (
	"net/http/httptest"
	"os"
	"strings"
	"syscall"
	"testing"
	"time"

	"github.com/SPLOX-HQ/provant/internal/mock"
	"github.com/SPLOX-HQ/provant/internal/testproc"
)

// small is models.small of e2e.json as the file writes its price (the member bytes_per_token is
// added after it).
const smallPrice = `"price": {"in": 0.1, "out": 0.4, "cache_read": 0.01, "cache_write": 0.1}`

// TestBytesPerTokenRefused: models.<name>.bytes_per_token is a positive number or {num, den}; 0 or
// a zero denominator is refused. At start the gateway exits non-zero with an error naming
// models.small.bytes_per_token; a reload of such a file (POST /v1/admin/reload, SIGHUP) answers that
// error and keeps the running config. A positive value ({num: 7, den: 2}) is accepted.
func TestBytesPerTokenRefused(t *testing.T) {
	bin := testproc.Build(t)
	us := httptest.NewServer(&mock.Upstream{})
	defer us.Close()
	dir := t.TempDir()
	db := dbFor(t, dir)
	for _, bad := range []string{`0`, `{"num": 4, "den": 0}`, `{"num": 0, "den": 3}`} {
		cfg := testproc.Config(t, dir, us.URL, "", smallPrice, smallPrice+`, "bytes_per_token": `+bad)
		q := testproc.StartNoWait(t, bin, cfg, testproc.Addr(t, 78), "PROVANT_DB="+db, "PROVANT_ADMIN_TOKEN="+adminTok)
		code, done := q.Wait(30 * time.Second)
		if !done || code == 0 {
			t.Fatalf("bytes_per_token %s: exit %d (ended %v), want a refused start:\n%s", bad, code, done, q.Log())
		}
		if !strings.Contains(q.Log(), "models.small.bytes_per_token") {
			t.Fatalf("bytes_per_token %s: the refusal does not name models.small.bytes_per_token:\n%s", bad, q.Log())
		}
		t.Logf("PASS bytes_per_token %s at start: refused (exit %d), the error names models.small.bytes_per_token", bad, code)
	}
	good := testproc.Config(t, dir, us.URL, "", smallPrice, smallPrice+`, "bytes_per_token": {"num": 7, "den": 2}`)
	text, _ := os.ReadFile(good)
	p := testproc.Start(t, bin, good, testproc.Addr(t, 78), "PROVANT_DB="+db, "PROVANT_ADMIN_TOKEN="+adminTok)
	defer func() {
		p.Signal(syscall.SIGTERM)
		p.Wait(30 * time.Second)
	}()
	if st, b := call(t, p, "POST", "/v1/admin/users", adminTok, map[string]any{"id": "bpt", "plan": "pro"}); st != 201 {
		t.Fatalf("user: %d %s", st, b)
	}
	served := func(what string) {
		st, b := call(t, p, "POST", "/v1/chat/completions", appKey, map[string]any{"model": "cheap", "max_tokens": 20,
			"user": "bpt", "messages": []any{map[string]any{"role": "user", "content": "hello"}}})
		if st != 200 {
			t.Fatalf("%s: %d %s", what, st, b)
		}
	}
	served("bytes_per_token 7/2")
	t.Log("PASS bytes_per_token {num: 7, den: 2}: accepted, served")
	for _, bad := range []string{`0`, `{"num": 4, "den": 0}`} {
		os.WriteFile(good, []byte(strings.Replace(string(text), `"bytes_per_token": {"num": 7, "den": 2}`, `"bytes_per_token": `+bad, 1)), 0o600)
		st, b := call(t, p, "POST", "/v1/admin/reload", adminTok, nil)
		if st == 200 || !strings.Contains(string(b), `"reloaded":false`) || !strings.Contains(string(b), "models.small.bytes_per_token") {
			t.Fatalf("reload with bytes_per_token %s: %d %s (want reloaded false, naming models.small.bytes_per_token)", bad, st, b)
		}
		served("after the refused reload")
		p.Signal(syscall.SIGHUP)
		time.Sleep(500 * time.Millisecond)
		served("after the refused SIGHUP")
		t.Logf("PASS bytes_per_token %s by reload: %d, the answer names models.small.bytes_per_token, the running config kept; SIGHUP refused, still served", bad, st)
	}
	if !strings.Contains(p.Log(), "reload refused, old config kept") || !strings.Contains(p.Log(), "models.small.bytes_per_token") {
		t.Fatalf("the SIGHUP refusal is not logged with the member:\n%s", p.Log())
	}
}
