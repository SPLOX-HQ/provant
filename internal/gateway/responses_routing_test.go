package gateway_test

import (
	"encoding/json"
	"maps"
	"os"
	"strings"
	"testing"
)

// edit changes the gateway's config file and reloads it.
func (e *env) edit(change func(file, config map[string]any)) {
	e.t.Helper()
	b, err := os.ReadFile(e.cfg)
	if err != nil {
		e.t.Fatal(err)
	}
	var f map[string]any
	if err := json.Unmarshal(b, &f); err != nil {
		e.t.Fatal(err)
	}
	change(f, f["config"].(map[string]any))
	if b, err = json.Marshal(f); err != nil {
		e.t.Fatal(err)
	}
	if err := os.WriteFile(e.cfg, b, 0o600); err != nil {
		e.t.Fatal(err)
	}
	if err := e.srv.Reload(); err != nil {
		e.t.Fatal(err)
	}
}

func dep(name string) map[string]any { return map[string]any{"deployment": name} }

// TestResponsesRouting: a request of /v1/responses goes where the same request of
// /v1/chat/completions goes: by the decision model, by what the models can do, by the size of the
// input and by the client's overrides. So does one without a chat form (previous_response_id).
func TestResponsesRouting(t *testing.T) {
	e := setupWith(t, "testdata/features.json")
	e.mustAdmin("PUT", "/v1/admin/users/alice", map[string]any{"plan": "pro"}, 201)
	e.edit(func(_, c map[string]any) {
		models, routes := c["models"].(map[string]any), c["routes"].(map[string]any)
		add := func(name string, caps map[string]any) {
			b, _ := json.Marshal(models["small"])
			var m map[string]any
			json.Unmarshal(b, &m)
			maps.Copy(m["capabilities"].(map[string]any), caps)
			models[name] = m
			c["deployments"] = append(c["deployments"].([]any),
				map[string]any{"provider": "mockresp", "name": name, "model": name, "issuer": "openai"})
			routes[name] = map[string]any{"on": []any{"overloaded"}, "strategy": map[string]any{
				"fallback": []any{dep("mockresp/" + name), dep("mockresp/resp-small")}}}
		}
		add("blind", map[string]any{"vision": false})
		add("toolless", map[string]any{"tools": false})
		add("short", map[string]any{"context": 200, "max_output": 50})
		routes["smart-resp"] = map[string]any{"on": []any{"overloaded"}, "strategy": map[string]any{
			"decision_model": "router", "otherwise": []any{dep("mockoai/gpt-small")},
			"choices": map[string]any{"code": dep("mockresp/resp-small"), "chat": dep("mockoai/gpt-small")}}}
		routes["any"] = map[string]any{"on": []any{"overloaded"}, "strategy": map[string]any{
			"fallback": []any{dep("mockoai/gpt-small"), dep("mockresp/resp-small")}}}
		c["request_overrides"] = map[string]any{"order": true}
		k := c["keys"].(map[string]any)[appKey].(map[string]any)
		k["routes"] = append(k["routes"].([]any), "blind", "toolless", "short", "smart-resp", "any")
	})
	const png = "data:image/png;base64,iVBORw0KGgoAAAANSUhEUgAAAAEAAAABCAYAAAAfFcSJAAAADUlEQVR42mNk+M9QDwADhgGAWjR9awAAAABJRU5ErkJggg=="
	long := strings.Repeat("word ", 2000)
	schema := map[string]any{"type": "object", "properties": map[string]any{}}
	msgs := func(content any) map[string]any {
		return map[string]any{"messages": []any{map[string]any{"role": "user", "content": content}}}
	}
	input := func(content any) map[string]any {
		return map[string]any{"input": []any{map[string]any{"type": "message", "role": "user", "content": content}}}
	}
	app := map[string]string{"Authorization": "Bearer " + appKey}
	for _, c := range []struct {
		name, route string
		chat, resp  map[string]any
		want        string
	}{
		{"decision model", "smart", msgs("write a function"), input("write a function"), "mockanth/claude-big"},
		{"decision model, input as a string", "smart", msgs("write a function"), map[string]any{"input": "write a function"}, "mockanth/claude-big"},
		{"decision model, the other choice", "smart", msgs("good morning"), input("good morning"), "mockoai/gpt-small"},
		{"an image and a model without vision", "blind",
			msgs([]any{map[string]any{"type": "image_url", "image_url": map[string]any{"url": png}}}),
			input([]any{map[string]any{"type": "input_image", "image_url": png}}), "mockresp/resp-small"},
		{"a tool and a model without tools", "toolless",
			map[string]any{"messages": msgs("hi")["messages"], "tools": []any{map[string]any{"type": "function", "function": map[string]any{"name": "f", "parameters": schema}}}},
			map[string]any{"input": "hi", "tools": []any{map[string]any{"type": "function", "name": "f", "parameters": schema}}}, "mockresp/resp-small"},
		{"a long input and a small context", "short", msgs(long), map[string]any{"input": long}, "mockresp/resp-small"},
		{"a short input and a small context", "short", msgs("hi"), map[string]any{"input": "hi"}, "mockresp/short"},
		{"the client's order", "any",
			map[string]any{"messages": msgs("hi")["messages"], "provider": map[string]any{"order": []any{"mockresp"}}},
			map[string]any{"input": "hi", "provider": map[string]any{"order": []any{"mockresp"}}}, "mockresp/resp-small"},
	} {
		c.chat["model"], c.chat["user"], c.chat["max_tokens"] = c.route, "alice", 20
		c.resp["model"], c.resp["user"], c.resp["max_output_tokens"] = c.route, "alice", 20
		for path, body := range map[string]map[string]any{"/v1/chat/completions": c.chat, "/v1/responses": c.resp} {
			r := e.do("POST", path, body, app)
			if d := r.Header.Get("X-Provant-Deployment"); r.Status != 200 || d != c.want {
				t.Errorf("%s: %s went to %q (%d), want %s: %s", c.name, path, d, r.Status, c.want, r.Raw)
			}
			if up, _ := e.up.Last.Load().(string); strings.Contains(up, `"provider"`) {
				t.Errorf("%s: %s: the provider got the client's overrides: %s", c.name, path, up)
			}
		}
	}

	// No chat form: the members that have one decide, and a Responses target gets the request as it is.
	for _, c := range []struct {
		name, route string
		extra       map[string]any
	}{
		{"decision model", "smart-resp", map[string]any{"input": "write a function"}},
		{"an image and a model without vision", "blind", input([]any{map[string]any{"type": "input_image", "image_url": png}})},
		{"a tool and a model without tools", "toolless", map[string]any{"input": "hi", "tools": []any{map[string]any{"type": "web_search"}}}},
		{"a long input and a small context", "short", map[string]any{"input": long}},
		{"the client's order", "any", map[string]any{"input": "hi", "provider": map[string]any{"order": []any{"mockresp"}}}},
	} {
		c.extra["model"], c.extra["user"], c.extra["max_output_tokens"], c.extra["previous_response_id"] = c.route, "alice", 20, "resp_0"
		r := e.do("POST", "/v1/responses", c.extra, app)
		var up map[string]any
		json.Unmarshal([]byte(e.up.Last.Load().(string)), &up)
		if d := r.Header.Get("X-Provant-Deployment"); r.Status != 200 || d != "mockresp/resp-small" {
			t.Errorf("previous_response_id, %s: went to %q (%d): %s", c.name, d, r.Status, r.Raw)
		} else if up["previous_response_id"] != "resp_0" || up["provider"] != nil {
			t.Errorf("previous_response_id, %s: the provider got %v", c.name, up)
		}
	}
}

// TestKeyConditionReference: the {"key": ...} condition of a route takes the same references as
// config.keys, so a key is written nowhere in the file.
func TestKeyConditionReference(t *testing.T) {
	first, second := "sk-app-"+strings.Repeat("1a", 24), "sk-app-"+strings.Repeat("2b", 24)
	t.Setenv("PROVANT_APP_KEY", first)
	t.Setenv("PROVANT_SECOND_KEY", second)
	e := setupWith(t, "testdata/features.json")
	e.mustAdmin("PUT", "/v1/admin/users/alice", map[string]any{"plan": "pro"}, 201)
	e.edit(func(f, c map[string]any) {
		f["virtual_key_route_key"] = "env:PROVANT_APP_KEY"
		c["routes"].(map[string]any)["by-key"] = map[string]any{"on": []any{"overloaded"}, "strategy": map[string]any{
			"first": []any{
				map[string]any{"guard": map[string]any{"not": map[string]any{"key": "env:PROVANT_SECOND_KEY"}}, "then": dep("mockanth/claude-big")},
				dep("mockoai/gpt-small")}}}
		all := map[string]any{"routes": []any{"by-key"}}
		c["keys"] = map[string]any{"env:PROVANT_APP_KEY": all, "env:PROVANT_SECOND_KEY": all}
	})
	for key, want := range map[string]string{first: "mockanth/claude-big", second: "mockoai/gpt-small"} {
		r := e.do("POST", "/v1/chat/completions", map[string]any{"model": "by-key", "user": "alice", "max_tokens": 20,
			"messages": []any{map[string]any{"role": "user", "content": "hi"}}}, map[string]string{"Authorization": "Bearer " + key})
		if d := r.Header.Get("X-Provant-Deployment"); r.Status != 200 || d != want {
			t.Errorf("went to %q (%d), want %s: %s", d, r.Status, want, r.Raw)
		}
	}
	b, _ := os.ReadFile(e.cfg)
	if err := os.WriteFile(e.cfg, []byte(strings.Replace(string(b), `"key":"env:PROVANT_SECOND_KEY"`, `"key":"env:PROVANT_NO_SUCH_KEY"`, 1)), 0o600); err != nil {
		t.Fatal(err)
	}
	if err := e.srv.Reload(); err == nil || !strings.Contains(err.Error(), "PROVANT_NO_SUCH_KEY") {
		t.Errorf("a condition with an unset variable: %v", err)
	}
}
