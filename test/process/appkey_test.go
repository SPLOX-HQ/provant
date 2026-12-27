package process

import (
	"net/http/httptest"
	"os"
	"strings"
	"testing"
	"time"

	"github.com/SPLOX-HQ/provant/internal/mock"
	"github.com/SPLOX-HQ/provant/internal/testproc"
)

// TestExampleKeyStart: provant started with a published example app key (sk-app-change-me) on a
// network address exits non-zero at start, with an error that names the config file and shows no
// key, also with PROVANT_ALLOW_EXAMPLE_KEYS=1 on :PORT or 0.0.0.0:PORT; with the opt-in on
// 127.0.0.1 it starts and warns.
func TestExampleKeyStart(t *testing.T) {
	bin := testproc.Build(t)
	us := httptest.NewServer(&mock.Upstream{})
	defer us.Close()
	dir := t.TempDir()
	// Both places: virtual_key_route_key and config.keys (each pair replaces one occurrence).
	cfg := testproc.Config(t, dir, us.URL, "", `"sk-app-e2e"`, `"sk-app-change-me"`, `"sk-app-e2e"`, `"sk-app-change-me"`)
	if raw, _ := os.ReadFile(cfg); strings.Contains(string(raw), "sk-app-e2e") {
		t.Fatal("the config still holds sk-app-e2e")
	}
	db := dbFor(t, dir)
	addr := testproc.Addr(t, 65)
	port := addr[strings.LastIndex(addr, ":"):]
	for _, c := range []struct {
		name, listen, allow string
	}{
		{"no opt-in, all interfaces", port, ""},
		{"no opt-in, loopback", addr, ""},
		{"opt-in, all interfaces", port, "1"},
		{"opt-in, 0.0.0.0", "0.0.0.0" + port, "1"},
	} {
		p := testproc.StartNoWait(t, bin, cfg, addr, "PROVANT_DB="+db, "PROVANT_ADMIN_TOKEN="+adminTok,
			"PROVANT_LISTEN="+c.listen, "PROVANT_ALLOW_EXAMPLE_KEYS="+c.allow)
		code, exited := p.Wait(20 * time.Second)
		log := p.Log()
		if !exited || code == 0 {
			p.Kill()
			t.Fatalf("%s: provant did not exit non-zero at start (exited %v, code %d)\n%s", c.name, exited, code, log)
		}
		if !strings.Contains(log, cfg) || !strings.Contains(log, "published") {
			t.Fatalf("%s: the error does not name the config file:\n%s", c.name, log)
		}
		if strings.Contains(log, "sk-app-change-me") {
			t.Fatalf("%s: the key is in the output:\n%s", c.name, log)
		}
	}
	p := testproc.Start(t, bin, cfg, addr, "PROVANT_DB="+db, "PROVANT_ADMIN_TOKEN="+adminTok, "PROVANT_ALLOW_EXAMPLE_KEYS=1")
	if st := chatCode(t, p, "sk-app-change-me", "anyone"); st != 200 && st != 403 {
		t.Fatalf("the opt-in on loopback: %d", st)
	}
	if log := p.Log(); !strings.Contains(log, "PROVANT_ALLOW_EXAMPLE_KEYS=1") || strings.Contains(log, "sk-app-change-me") {
		t.Fatalf("no warning (or the key shown) with the opt-in on loopback:\n%s", log)
	}
	t.Log("PASS sk-app-change-me: start refused (exit 1, the config path named, no key shown) on :PORT and loopback without the opt-in, and on :PORT and 0.0.0.0 with it; with the opt-in on 127.0.0.1 it starts and warns")
}
