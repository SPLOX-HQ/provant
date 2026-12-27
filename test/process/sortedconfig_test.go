package process

import (
	"encoding/json"
	"net/http/httptest"
	"os"
	"path/filepath"
	"strings"
	"testing"
	"time"

	"github.com/SPLOX-HQ/provant/internal/mock"
	"github.com/SPLOX-HQ/provant/internal/testproc"
)

// TestSortedConfigStarts: the config file written with every object's members sorted (as Go's
// json.Marshal of a map, jq -S, Python's sort_keys, Terraform's jsonencode and Helm's toJson write
// them), so that the decision_model strategy's choices come before decision_model, and with the
// guard's then before guard. The gateway must start and route through both strategies. And a config
// member written twice (config.keys) is refused at start, by the core's load, naming it.
func TestSortedConfigStarts(t *testing.T) {
	bin := testproc.Build(t)
	us := httptest.NewServer(&mock.Upstream{})
	defer us.Close()
	dir := t.TempDir()
	cfg := testproc.Config(t, dir, us.URL, "")
	raw, err := os.ReadFile(cfg)
	if err != nil {
		t.Fatal(err)
	}
	var doc map[string]any
	if err := json.Unmarshal(raw, &doc); err != nil {
		t.Fatal(err)
	}
	sorted, _ := json.MarshalIndent(doc, "", " ") // a map's members are written sorted
	text := string(sorted)
	smart := strings.Index(text, `"smart"`)
	if smart < 0 || !(strings.Index(text[smart:], `"choices"`) < strings.Index(text[smart:], `"decision_model"`)) {
		t.Fatalf("the sorted config does not put choices before decision_model:\n%s", text)
	}
	// The guard's members in the other order too: then, guard.
	g := doc["config"].(map[string]any)["routes"].(map[string]any)["default"].(map[string]any)["strategy"].(map[string]any)["first"].([]any)[0].(map[string]any)
	then, _ := json.Marshal(g["then"])
	guard, _ := json.Marshal(g["guard"])
	gs, _ := json.MarshalIndent(g, "    ", " ")
	compact := func(b []byte) string {
		var v any
		json.Unmarshal(b, &v)
		o, _ := json.Marshal(v)
		return string(o)
	}
	sortedCompact := compact(sorted)
	guardText := compact(gs)
	reversed := `{"then":` + string(then) + `,"guard":` + string(guard) + `}`
	if !strings.Contains(sortedCompact, guardText) {
		t.Fatalf("guard %s not found in the sorted config", guardText)
	}
	final := strings.Replace(sortedCompact, guardText, reversed, 1)
	p := filepath.Join(dir, "sorted.json")
	if err := os.WriteFile(p, []byte(final), 0o600); err != nil {
		t.Fatal(err)
	}
	db := dbFor(t, dir)
	proc := testproc.Start(t, bin, p, testproc.Addr(t, 77), "PROVANT_DB="+db, "PROVANT_ADMIN_TOKEN="+adminTok)
	if st, b := call(t, proc, "POST", "/v1/admin/users", adminTok, map[string]any{"id": "bob", "plan": "pro"}); st != 201 {
		t.Fatalf("user: %d %s", st, b)
	}
	for _, route := range []string{"smart", "default"} {
		st, b := call(t, proc, "POST", "/v1/chat/completions", appKey, map[string]any{"model": route, "max_tokens": 20,
			"user": "bob", "messages": []any{map[string]any{"role": "user", "content": "hello"}}})
		if st != 200 {
			t.Fatalf("route %s: %d %s", route, st, b)
		}
		t.Logf("route %s (members sorted; the guard's then before guard): 200", route)
	}
	t.Logf("PASS the gateway starts with every strategy's members sorted and routes through decision_model and guard")
	proc.Kill()
	proc.Wait(10 * time.Second)

	// config.keys written twice. Go's reader keeps the last copy; the core refuses the file.
	keys, _ := json.Marshal(doc["config"].(map[string]any)["keys"])
	dup := strings.Replace(final, `"keys":`+string(keys), `"keys":`+string(keys)+`,"keys":{"sk-second-copy":{"routes":["default"]}}`, 1)
	if dup == final {
		t.Fatal("config.keys not found")
	}
	pd := filepath.Join(dir, "dupkeys.json")
	os.WriteFile(pd, []byte(dup), 0o600)
	q := testproc.StartNoWait(t, bin, pd, testproc.Addr(t, 77), "PROVANT_DB="+db, "PROVANT_ADMIN_TOKEN="+adminTok)
	code, done := q.Wait(30 * time.Second)
	if !done || code == 0 {
		t.Fatalf("a config with config.keys twice: exit %d (ended %v), want a refused start:\n%s", code, done, q.Log())
	}
	if !strings.Contains(q.Log(), "duplicate") || !strings.Contains(q.Log(), "keys") {
		t.Fatalf("the refusal does not name the duplicate member:\n%s", q.Log())
	}
	t.Logf("PASS config.keys written twice: start refused (exit %d), the log names the duplicate member", code)
}
