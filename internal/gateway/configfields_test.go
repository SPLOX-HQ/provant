package gateway

import (
	"encoding/json"
	"os"
	"path/filepath"
	"reflect"
	"strings"
	"testing"

	"github.com/SPLOX-HQ/provant/internal/store"
)

// TestConfigUnknownFields: a member of the config file that provant does not read is reported by its
// path; the core's sections, and every file the repo ships, have none.
func TestConfigUnknownFields(t *testing.T) {
	got := unknownFields([]byte(`{"lisen": ":1", "listen": ":2", "limits": {"read_timeout_secs": 5, "read_timeout_seconds": 5},
		"webhooks": {"url": "x", "retries": 3}, "admin_tokens": [{"id": "a", "scope": ["read"]}],
		"cloud": {"p": {"region": "r", "regoin": "r"}}, "config": {"anything": 1}, "billing": {"else": 2}, "Default_User": "u"}`))
	want := []string{"admin_tokens[0].scope", "cloud.p.regoin", "limits.read_timeout_secs", "lisen", "webhooks.retries"}
	if !reflect.DeepEqual(got, want) {
		t.Fatalf("unknown fields %v, want %v", got, want)
	}
	for _, f := range []string{"../../provant.example.json", "../../provant.mock.json", "testdata/e2e.json", "testdata/features.json", "testdata/errors.json"} {
		b, err := os.ReadFile(f)
		if err != nil {
			t.Fatal(err)
		}
		if u := unknownFields(b); len(u) != 0 {
			t.Errorf("%s: unknown fields %v", f, u)
		}
		var file File
		if err := json.Unmarshal(b, &file); err != nil {
			t.Fatal(err)
		}
		if wrong, unknown := checkSections(file.Config, file.Billing); len(wrong)+len(unknown) != 0 {
			t.Errorf("%s: wrong %v, unknown %v", f, wrong, unknown)
		}
	}
}

// testConfig is testdata/features.json with set applied to it.
func testConfig(t *testing.T, set func(config, billing map[string]any)) string {
	t.Helper()
	raw, err := os.ReadFile("testdata/features.json")
	if err != nil {
		t.Fatal(err)
	}
	var f map[string]any
	if err := json.Unmarshal(raw, &f); err != nil {
		t.Fatal(err)
	}
	set(f["config"].(map[string]any), f["billing"].(map[string]any))
	raw, _ = json.Marshal(f)
	path := filepath.Join(t.TempDir(), "c.json")
	if err := os.WriteFile(path, raw, 0o600); err != nil {
		t.Fatal(err)
	}
	return path
}

// at follows names and array indexes into v.
func at(v any, path ...any) map[string]any {
	for _, p := range path {
		switch p := p.(type) {
		case int:
			v = v.([]any)[p]
		case string:
			v = v.(map[string]any)[p]
		}
	}
	return v.(map[string]any)
}

// TestConfigRefusals: a config the gateway cannot use is refused with the place and the reason, and
// no message holds an app key.
func TestConfigRefusals(t *testing.T) {
	st, err := store.Open("sqlite:" + filepath.Join(t.TempDir(), "x.db"))
	if err != nil {
		t.Fatal(err)
	}
	defer st.Close()
	const key = "sk-app-literal-0123456789abcdef"
	load := func(set func(c, b map[string]any)) string {
		ns, err := (&Server{Store: st}).load(testConfig(t, func(c, b map[string]any) {
			c["keys"].(map[string]any)[key] = map[string]any{"routes": []any{}}
			set(c, b)
		}))
		if err == nil {
			ns.h.Retire()
			return ""
		}
		if strings.Contains(err.Error(), key) {
			t.Errorf("the message holds the app key: %v", err)
		}
		return err.Error()
	}
	model := func(c map[string]any) map[string]any {
		return at(c, "models", c["deployments"].([]any)[0].(map[string]any)["model"].(string))
	}
	plan := func(b map[string]any) (string, map[string]any) {
		for n, p := range b["plans"].(map[string]any) {
			return n, p.(map[string]any)
		}
		panic("no plan")
	}
	label := keyLabel(key)
	for _, x := range []struct {
		set  func(c, b map[string]any)
		want string
	}{
		{func(c, b map[string]any) {}, ""},
		{func(c, b map[string]any) { delete(model(c), "price") }, "price is missing"},
		{func(c, b map[string]any) { at(model(c), "capabilities")["context"] = "200k" }, "capabilities.context must be a whole number of at least 0"},
		{func(c, b map[string]any) { model(c)["efforts"] = map[string]any{"maximum": "max"} }, "efforts must be an object of native names by effort"},
		{func(c, b map[string]any) { delete(at(c, "deployments", 0), "issuer") }, "config.deployments[0].issuer is missing"},
		{func(c, b map[string]any) { at(c, "deployments", 0)["timeout"] = 5 }, "config.deployments[0].timeout is not supported: limits.upstream_timeout_seconds"},
		{func(c, b map[string]any) { at(c, "deployments", 0)["rpm"] = 5 }, "config.deployments[0].rpm is not supported"},
		{func(c, b map[string]any) { at(c, "keys", key)["budget"] = map[string]any{"usd": 1, "period": "day"} }, "config.keys." + label + ".budget is not supported: limits belong to"},
		{func(c, b map[string]any) { at(c, "keys", key)["routes"] = []any{"nope"} }, "invalid_config: keys." + label + `.routes: unknown route "nope"`},
		{func(c, b map[string]any) { at(c, "deployments", 0)["model"] = "nope" }, `invalid_config: deployments[0].model: unknown model "nope"`},
		{func(c, b map[string]any) {
			at(c, "routes")["x"] = map[string]any{"strategy": map[string]any{"guard": "always"}}
		}, "invalid_config: route x: a guard without then"},
		{func(c, b map[string]any) {
			d := map[string]any{"deployment": "none/none"}
			at(c, "routes")["f"] = map[string]any{"strategy": map[string]any{"fallback": []any{d, d}}}
			at(c, "routes")["g"] = map[string]any{"strategy": map[string]any{"conditional": []any{}, "otherwise": []any{map[string]any{"ref": "f"}}}}
			at(c, "routes")["h"] = map[string]any{"strategy": map[string]any{"fallback": []any{d}}}
			at(c, "routes")["i"] = map[string]any{"strategy": map[string]any{"fallback": []any{d, d}}, "on": []any{}}
		}, `file: config.routes.f.on is missing: it lists the errors after which the fallback is tried, such as ["rate_limited", "overloaded", "server_error", "timeout"]; [] means none; config.routes.g.on is missing`},
		{func(c, b map[string]any) { delete(c, "health"); delete(b, "unit") }, "file: config.health is missing; billing.unit is missing"},
		{func(c, b map[string]any) { _, p := plan(b); p["limits"] = map[string]any{"name": "d"} }, "limits must be an array"},
		{func(c, b map[string]any) { b["costs"] = map[string]any{"m": map[string]any{"per_audio_second": 1}} }, "billing.costs.m.per_audio_second is not supported"},
		{func(c, b map[string]any) { b["prices"] = map[string]any{"markup_percent": "20"} }, "billing.prices.markup_percent must be a number"},
		{func(c, b map[string]any) { b["prices"] = map[string]any{"markup_percent": 1.5} }, ""},
	} {
		if got := load(x.set); x.want == "" && got != "" || !strings.Contains(got, x.want) {
			t.Errorf("got %q, want %q", got, x.want)
		}
	}
	// A misspelled member of a section is reported by its path, as one of the file is.
	raw, _ := os.ReadFile(testConfig(t, func(c, b map[string]any) {
		at(c, "deployments", 0)["isuer"] = "x"
		b["prices"] = map[string]any{"markup_percnt": 20}
	}))
	var f File
	if err := json.Unmarshal(raw, &f); err != nil {
		t.Fatal(err)
	}
	wrong, unknown := checkSections(f.Config, f.Billing)
	if want := []string{"config.deployments[0].isuer", "billing.prices.markup_percnt"}; len(wrong) != 0 || !reflect.DeepEqual(unknown, want) {
		t.Errorf("wrong %v, unknown %v; want none and %v", wrong, unknown, want)
	}
}
