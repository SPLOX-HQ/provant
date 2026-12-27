package process

import (
	"crypto/rand"
	"encoding/hex"
	"os"
	"path/filepath"
	"strings"
	"syscall"
	"testing"
	"time"

	"github.com/SPLOX-HQ/provant/internal/testproc"
)

func secret() string {
	var b [16]byte
	rand.Read(b[:])
	return "tok-" + hex.EncodeToString(b[:])
}

// adminStatus is the status of GET /v1/admin/users with the token.
func adminStatus(t *testing.T, p *testproc.Proc, tok string) int {
	st, _ := call(t, p, "GET", "/v1/admin/users", tok, nil)
	return st
}

// waitStatus polls until the token's admin status is want (a SIGHUP reload is asynchronous).
func waitStatus(t *testing.T, p *testproc.Proc, tok string, want int, what string) {
	t.Helper()
	for i := 0; i < 100; i++ {
		if adminStatus(t, p, tok) == want {
			return
		}
		time.Sleep(50 * time.Millisecond)
	}
	t.Fatalf("%s: admin status %d, want %d\n%s", what, adminStatus(t, p, tok), want, p.Log())
}

// TestAdminTokenFileRotation: the admin token is rotated through each of its three forms, and a
// token file that cannot be read keeps the old token and config.
//
//   - PROVANT_ADMIN_TOKEN_FILE by POST /v1/admin/reload and by SIGHUP: once the file is
//     rewritten and reloaded, the old token gets 401 and the new one 200 at once;
//   - the same file missing, a directory (unreadable) or empty: the reload fails (reloaded false;
//     a SIGHUP logs the refusal), never with the token in it, and the old token keeps working;
//   - PROVANT_ADMIN_TOKENS_FILE with a token_file, by reload;
//   - PROVANT_ADMIN_TOKEN by restart.
func TestAdminTokenFileRotation(t *testing.T) {
	bin := testproc.Build(t)
	dir := t.TempDir()
	cfg := testproc.Config(t, dir, "http://127.0.0.1:9", "")
	db := "sqlite:" + filepath.Join(dir, "tokens.db")

	// PROVANT_ADMIN_TOKEN_FILE: reload, SIGHUP, unreadable, missing, empty.
	tf := filepath.Join(dir, "admin.token")
	a, b, c := secret(), secret(), secret()
	os.WriteFile(tf, []byte(a+"\n"), 0o600)
	p := testproc.Start(t, bin, cfg, testproc.Addr(t, 40), "PROVANT_DB="+db, "PROVANT_ADMIN_TOKEN_FILE="+tf)
	if st := adminStatus(t, p, a); st != 200 {
		t.Fatalf("token A at start: %d", st)
	}
	os.WriteFile(tf, []byte(b+"\n"), 0o600)
	if st, body := call(t, p, "POST", "/v1/admin/reload", a, nil); st != 200 || !strings.Contains(string(body), `"reloaded":true`) {
		t.Fatalf("reload after rewriting the file: %d %s", st, body)
	}
	if adminStatus(t, p, a) != 401 || adminStatus(t, p, b) != 200 {
		t.Fatalf("after reload: old token %d (want 401), new token %d (want 200)", adminStatus(t, p, a), adminStatus(t, p, b))
	}
	t.Log("PASS PROVANT_ADMIN_TOKEN_FILE by POST /v1/admin/reload: old token 401, new token 200 at once")

	os.WriteFile(tf, []byte(c+"\n"), 0o600)
	p.Signal(syscall.SIGHUP)
	waitStatus(t, p, c, 200, "SIGHUP after rewriting the file: new token")
	if st := adminStatus(t, p, b); st != 401 {
		t.Fatalf("after SIGHUP: old token %d (want 401)", st)
	}
	t.Log("PASS PROVANT_ADMIN_TOKEN_FILE by SIGHUP: old token 401, new token 200")

	for _, bad := range []struct {
		name string
		make func()
	}{
		{"empty", func() { os.WriteFile(tf, []byte("\n"), 0o600) }},
		{"missing", func() { os.Remove(tf) }},
		{"unreadable (a directory)", func() { os.Mkdir(tf, 0o700) }},
	} {
		bad.make()
		st, body := call(t, p, "POST", "/v1/admin/reload", c, nil)
		if st == 200 || !strings.Contains(string(body), `"reloaded":false`) || strings.Contains(string(body), c) {
			t.Fatalf("reload with the token file %s: %d %s (want reloaded false, no token in it)", bad.name, st, body)
		}
		if adminStatus(t, p, c) != 200 {
			t.Fatalf("token file %s: the old token no longer works", bad.name)
		}
		p.Signal(syscall.SIGHUP)
		time.Sleep(300 * time.Millisecond)
		if adminStatus(t, p, c) != 200 {
			t.Fatalf("token file %s, SIGHUP: the old token no longer works", bad.name)
		}
		if strings.Contains(p.Log(), c) {
			t.Fatal("the token is in the log")
		}
		os.RemoveAll(tf)
		t.Logf("PASS token file %s: reload refused (%d, reloaded false), SIGHUP refused, old token still 200, no token logged", bad.name, st)
	}
	if !strings.Contains(p.Log(), "reload refused, old config kept") {
		t.Fatalf("no refusal logged for the SIGHUP reloads:\n%s", p.Log())
	}
	os.WriteFile(tf, []byte(a+"\n"), 0o600)
	p.Signal(syscall.SIGHUP)
	waitStatus(t, p, a, 200, "SIGHUP once the file is readable again")
	p.Signal(syscall.SIGTERM)
	p.Wait(30 * time.Second)

	// PROVANT_ADMIN_TOKENS_FILE with a token_file, by reload.
	of := filepath.Join(dir, "ops.token")
	list := filepath.Join(dir, "tokens.json")
	d, e := secret(), secret()
	os.WriteFile(of, []byte(d), 0o600)
	os.WriteFile(list, []byte(`[{"id":"ops","scopes":["read","write"],"token_file":"`+of+`"}]`), 0o600)
	p = testproc.Start(t, bin, cfg, testproc.Addr(t, 41), "PROVANT_DB="+db, "PROVANT_ADMIN_TOKENS_FILE="+list)
	if st := adminStatus(t, p, d); st != 200 {
		t.Fatalf("tokens file, token D at start: %d", st)
	}
	os.WriteFile(of, []byte(e), 0o600)
	if st, body := call(t, p, "POST", "/v1/admin/reload", d, nil); st != 200 {
		t.Fatalf("tokens file reload: %d %s", st, body)
	}
	if adminStatus(t, p, d) != 401 || adminStatus(t, p, e) != 200 {
		t.Fatal("PROVANT_ADMIN_TOKENS_FILE token_file: the rotation did not take")
	}
	t.Log("PASS PROVANT_ADMIN_TOKENS_FILE with token_file by reload: old token 401, new token 200")
	p.Signal(syscall.SIGTERM)
	p.Wait(30 * time.Second)

	// PROVANT_ADMIN_TOKEN by restart.
	f, g := secret(), secret()
	p = testproc.Start(t, bin, cfg, testproc.Addr(t, 42), "PROVANT_DB="+db, "PROVANT_ADMIN_TOKEN="+f)
	if st := adminStatus(t, p, f); st != 200 {
		t.Fatalf("PROVANT_ADMIN_TOKEN at start: %d", st)
	}
	p.Signal(syscall.SIGTERM)
	p.Wait(30 * time.Second)
	p = testproc.Start(t, bin, cfg, testproc.Addr(t, 42), "PROVANT_DB="+db, "PROVANT_ADMIN_TOKEN="+g)
	if adminStatus(t, p, f) != 401 || adminStatus(t, p, g) != 200 {
		t.Fatal("PROVANT_ADMIN_TOKEN: the restart did not rotate the token")
	}
	t.Log("PASS PROVANT_ADMIN_TOKEN by restart: old token 401, new token 200")
}
