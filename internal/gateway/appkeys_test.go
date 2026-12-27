package gateway_test

import (
	"encoding/json"
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"sort"
	"strings"
	"testing"

	"github.com/SPLOX-HQ/provant/internal/gateway"
)

// The test configs (testdata/*.json) use sk-app-e2e, a published example key, on a loopback listen
// address: allowed with PROVANT_ALLOW_EXAMPLE_KEYS=1. The refusal tests below unset it.
func init() { os.Setenv("PROVANT_ALLOW_EXAMPLE_KEYS", "1") }

// TestExampleKeysCoverRepo reads the published keys from the repository's files: every literal
// app key (config.keys and virtual_key_route_key) of provant.example.json, provant.mock.json and
// test/load/provant.load.json, and every sk-app- literal in README.md and docs/. Each must be in
// gateway.ExampleKeys, so the list cannot drift from the files.
func TestExampleKeysCoverRepo(t *testing.T) {
	root := "../.."
	found := map[string]string{}
	for _, f := range []string{"provant.example.json", "provant.mock.json", "test/load/provant.load.json"} {
		b, err := os.ReadFile(filepath.Join(root, f))
		if err != nil {
			t.Fatal(err)
		}
		var c struct {
			RouteKey string `json:"virtual_key_route_key"`
			Config   struct {
				Keys map[string]any `json:"keys"`
			} `json:"config"`
		}
		if err := json.Unmarshal(b, &c); err != nil {
			t.Fatalf("%s: %v", f, err)
		}
		for _, k := range append([]string{c.RouteKey}, keysOf(c.Config.Keys)...) {
			if k != "" && !strings.HasPrefix(k, "env:") && !strings.HasPrefix(k, "file:") {
				found[k] = f
			}
		}
	}
	lit := regexp.MustCompile(`sk-app-[A-Za-z0-9_-]*[A-Za-z0-9]`)
	docs := []string{filepath.Join(root, "README.md")}
	filepath.WalkDir(filepath.Join(root, "docs"), func(p string, d os.DirEntry, err error) error {
		if err == nil && !d.IsDir() && strings.HasSuffix(p, ".md") {
			docs = append(docs, p)
		}
		return nil
	})
	for _, p := range docs {
		b, err := os.ReadFile(p)
		if err != nil {
			t.Fatal(err)
		}
		for _, k := range lit.FindAllString(string(b), -1) {
			found[k] = p
		}
	}
	var missing []string
	for k, f := range found {
		if !slices.Contains(gateway.ExampleKeys, k) {
			missing = append(missing, k+" ("+f+")")
		}
	}
	sort.Strings(missing)
	if len(missing) > 0 {
		t.Fatalf("published keys missing from gateway.ExampleKeys: %v", missing)
	}
	t.Logf("PASS %d published keys found in the example, mock and load configs, README.md and docs/, all refused: %v", len(found), gateway.ExampleKeys)
}

func keysOf(m map[string]any) []string {
	out := make([]string, 0, len(m))
	for k := range m {
		out = append(out, k)
	}
	return out
}

// TestExampleKeysRefused: a config whose app key or virtual_key_route_key is a published example
// value is refused at load (New, as at start) and at reload (the old config keeps serving);
// PROVANT_ALLOW_EXAMPLE_KEYS=1 lifts the refusal only on a loopback listen address. Keys named
// "env:NAME" and "file:PATH" are read from the environment and from the file; the error names the
// config file and never the key.
func TestExampleKeysRefused(t *testing.T) {
	e := setup(t)
	raw, err := os.ReadFile(e.cfg)
	if err != nil {
		t.Fatal(err)
	}
	write := func(listen, key, routeKey string) {
		s := strings.Replace(string(raw), `"listen": "127.0.0.1:0"`, `"listen": "`+listen+`"`, 1)
		s = strings.Replace(s, `"virtual_key_route_key": "sk-app-e2e"`, `"virtual_key_route_key": "`+routeKey+`"`, 1)
		s = strings.Replace(s, `"keys": {"sk-app-e2e":`, `"keys": {"`+key+`":`, 1)
		if err := os.WriteFile(e.cfg, []byte(s), 0o600); err != nil {
			t.Fatal(err)
		}
	}
	e.mustAdmin("POST", "/v1/admin/users", map[string]any{"id": "ek", "plan": "pro"}, 201)
	generated := "sk-app-" + strings.Repeat("7f", 24)
	keyFile := filepath.Join(t.TempDir(), "app.key")
	os.WriteFile(keyFile, []byte(generated+"\n"), 0o600)
	t.Setenv("PROVANT_APP_KEY", generated)

	for _, c := range []struct {
		name, allow, listen, key, routeKey string
		ok                                 bool
	}{
		{"published key, no opt-in", "", "127.0.0.1:0", "sk-app-change-me", "env:PROVANT_APP_KEY", false},
		{"published route key", "", "127.0.0.1:0", "env:PROVANT_APP_KEY", "sk-app-mock", false},
		{"key from env equal to a published one", "", "127.0.0.1:0", "env:PROVANT_BAD_KEY", "env:PROVANT_BAD_KEY", false},
		{"opt-in on all interfaces (:8096)", "1", ":8096", "sk-app-change-me", "sk-app-change-me", false},
		{"opt-in on 0.0.0.0", "1", "0.0.0.0:8096", "sk-app-change-me", "sk-app-change-me", false},
		{"opt-in on loopback", "1", "127.0.0.1:8096", "sk-app-change-me", "sk-app-change-me", true},
		{"opt-in on ::1", "1", "[::1]:8096", "sk-app-load", "sk-app-load", true},
		{"opt-in on localhost", "1", "localhost:8096", "sk-app-mock", "sk-app-mock", true},
		{"generated key from env", "", ":8096", "env:PROVANT_APP_KEY", "env:PROVANT_APP_KEY", true},
		{"generated key from a file", "", "0.0.0.0:8096", "file:" + keyFile, "file:" + keyFile, true},
		{"unset variable", "", "127.0.0.1:0", "env:PROVANT_NO_SUCH_KEY", "env:PROVANT_NO_SUCH_KEY", false},
	} {
		t.Setenv("PROVANT_ALLOW_EXAMPLE_KEYS", c.allow)
		t.Setenv("PROVANT_BAD_KEY", "sk-app-e2e")
		write(c.listen, c.key, c.routeKey)
		err := e.srv.Reload()
		if (err == nil) != c.ok {
			t.Fatalf("%s: reload error %v (want ok=%v)", c.name, err, c.ok)
		}
		if err != nil {
			msg := err.Error()
			for _, k := range append(slices.Clone(gateway.ExampleKeys), generated) {
				if strings.Contains(msg, k) {
					t.Fatalf("%s: the error shows a key: %s", c.name, msg)
				}
			}
			if !strings.Contains(msg, e.cfg) && !strings.Contains(msg, "PROVANT_NO_SUCH_KEY") {
				t.Fatalf("%s: the error does not name the config file: %s", c.name, msg)
			}
		}
		// The old config keeps serving after a refused reload; an accepted one serves its key.
		bearer := "sk-app-e2e"
		switch {
		case c.ok && (strings.HasPrefix(c.key, "env:") || strings.HasPrefix(c.key, "file:")):
			bearer = generated
		case c.ok:
			bearer = c.key
		}
		body := map[string]any{"model": "default", "user": "ek", "max_tokens": 20, "messages": []any{map[string]any{"role": "user", "content": "hi"}}}
		if r := e.do("POST", "/v1/chat/completions", body, map[string]string{"Authorization": "Bearer " + bearer}); r.Status != 200 {
			t.Fatalf("%s: a request with the serving key: %d %s", c.name, r.Status, r.Raw)
		}
		// Back to the test config.
		os.WriteFile(e.cfg, raw, 0o600)
		t.Setenv("PROVANT_ALLOW_EXAMPLE_KEYS", "1")
		if err := e.srv.Reload(); err != nil {
			t.Fatalf("%s: reload back: %v", c.name, err)
		}
	}
	// New (the start path) refuses as well.
	t.Setenv("PROVANT_ALLOW_EXAMPLE_KEYS", "")
	if _, err := gateway.New(e.cfg, e.st, adminToken, nil); err == nil || !strings.Contains(err.Error(), "published") {
		t.Fatalf("New with sk-app-e2e and no opt-in: %v", err)
	}
	t.Log("PASS published keys refused at start and reload (also through env), opt-in only on 127.0.0.1, ::1 and localhost (not :8096 or 0.0.0.0), env: and file: keys read, errors name the file and no key")
}
