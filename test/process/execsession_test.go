package process

import (
	"bytes"
	"encoding/json"
	"io"
	"net/http"
	"net/http/httptest"
	"os"
	"path/filepath"
	"strconv"
	"strings"
	"syscall"
	"testing"
	"time"

	"github.com/SPLOX-HQ/provant/internal/mock"
	"github.com/SPLOX-HQ/provant/internal/testproc"
)

// TestExecSessionRestartE2E: provant in exec mode (PROVANT_CORE=exec, the core's handles in one
// `app session` child); the child is killed (SIGKILL, as an OOM kill ends it); then chats and
// reloads, and a reload to another price. Each chat must answer 200 and be charged at its own
// config's price.
func TestExecSessionRestartE2E(t *testing.T) {
	bin := testproc.Build(t)
	us := httptest.NewServer(&mock.Upstream{})
	defer us.Close()
	dir := t.TempDir()
	cfg := testproc.Config(t, dir, us.URL, "")
	db := dbFor(t, dir)
	p := testproc.Start(t, bin, cfg, testproc.Addr(t, 75), "PROVANT_DB="+db, "PROVANT_ADMIN_TOKEN="+adminTok,
		"PROVANT_CORE=exec", "PROVANT_CORE_BIN="+filepath.Join(testproc.Root(t), "core/app"))
	defer p.Kill()
	if st, b := call(t, p, "POST", "/v1/admin/users", adminTok, map[string]any{"id": "bob", "plan": "pro"}); st != 201 {
		t.Fatalf("user: %d %s", st, b)
	}
	chat := func(step string) string {
		t.Helper()
		b, _ := json.Marshal(map[string]any{"model": "default", "max_tokens": 20, "user": "bob",
			"messages": []any{map[string]any{"role": "user", "content": "hello"}}})
		req, _ := http.NewRequest("POST", p.URL("/v1/chat/completions"), bytes.NewReader(b))
		req.Header.Set("Authorization", "Bearer "+appKey)
		req.Header.Set("content-type", "application/json")
		r, err := http.DefaultClient.Do(req)
		if err != nil {
			t.Fatalf("%s: %v", step, err)
		}
		defer r.Body.Close()
		body, _ := io.ReadAll(r.Body)
		if r.StatusCode != 200 {
			t.Fatalf("%s: %d %s", step, r.StatusCode, body)
		}
		charge := r.Header.Get("X-Provant-Charge")
		t.Logf("%s: 200, X-Provant-Charge %s", step, charge)
		return charge
	}
	reload := func(step string) {
		t.Helper()
		if st, b := call(t, p, "POST", "/v1/admin/reload", adminTok, nil); st != 200 {
			t.Fatalf("%s: %d %s", step, st, b)
		}
		t.Logf("%s: 200", step)
	}
	first := chat("1. chat")
	pid := sessionChild(t, p.Pid())
	syscall.Kill(pid, syscall.SIGKILL)
	time.Sleep(300 * time.Millisecond)
	t.Logf("2. the session process %d is killed (SIGKILL)", pid)
	for _, step := range []string{"3. chat", "4. chat"} {
		if c := chat(step); c != first {
			t.Fatalf("%s: charged %s, want the config's %s", step, c, first)
		}
	}
	reload("5. POST /v1/admin/reload")
	for _, step := range []string{"6. chat", "7. chat"} {
		if c := chat(step); c != first {
			t.Fatalf("%s: charged %s, want the config's %s", step, c, first)
		}
	}
	reload("8. POST /v1/admin/reload")
	if c := chat("9. chat"); c != first {
		t.Fatalf("9. chat: charged %s, want the config's %s", c, first)
	}
	// Another price: after a kill and the reload to it, chats are charged at the new price, never
	// at the old one.
	raw, _ := os.ReadFile(cfg)
	edited := strings.Replace(string(raw), `"price": {"in": 3,`, `"price": {"in": 6,`, 1)
	if edited == string(raw) {
		t.Fatal("no big model price in the config")
	}
	os.WriteFile(cfg, []byte(edited), 0o600)
	syscall.Kill(sessionChild(t, p.Pid()), syscall.SIGKILL)
	time.Sleep(300 * time.Millisecond)
	reload("10. kill, then POST /v1/admin/reload to the big model's input price 6")
	second := chat("11. chat")
	if second == first {
		t.Fatalf("11. chat: charged %s, the old config's price", second)
	}
	if c := chat("12. chat"); c != second {
		t.Fatalf("12. chat: charged %s, want %s", c, second)
	}
	if log := p.Log(); strings.Contains(log, "unknown_handle") {
		t.Fatalf("unknown_handle in the log:\n%s", log)
	}
	t.Log("PASS every chat after the kills answered 200 at its own config's price")
}

// sessionChild is the pid of the `app session` child of pid.
func sessionChild(t *testing.T, pid int) int {
	t.Helper()
	ents, _ := os.ReadDir("/proc")
	for _, e := range ents {
		c, err := strconv.Atoi(e.Name())
		if err != nil {
			continue
		}
		st, err := os.ReadFile("/proc/" + e.Name() + "/stat")
		if err != nil {
			continue
		}
		// pid (comm) state ppid ...
		f := strings.Fields(string(st[bytes.LastIndexByte(st, ')')+1:]))
		if len(f) < 2 || f[1] != strconv.Itoa(pid) {
			continue
		}
		cmdline, _ := os.ReadFile("/proc/" + e.Name() + "/cmdline")
		if strings.Contains(string(cmdline), "session") {
			return c
		}
	}
	t.Fatalf("no `app session` child of %d", pid)
	return 0
}
