package gateway_test

import (
	"encoding/json"
	"fmt"
	"io"
	"maps"
	"net/http"
	"os"
	"path/filepath"
	"reflect"
	"slices"
	"strings"
	"sync"
	"testing"
)

// strictProviders are three providers: /a speaks Chat Completions with reasoning_content, /r1 and
// /r2 speak Responses and, as OpenAI does, refuse encrypted reasoning they did not write. Each
// answers a tool result with a text and anything else with two tool calls.
type strictProviders struct {
	mu   sync.Mutex
	n    int
	last map[string]any // the body of the last request
}

func (p *strictProviders) ServeHTTP(w http.ResponseWriter, r *http.Request) {
	p.mu.Lock()
	defer p.mu.Unlock()
	raw, _ := io.ReadAll(r.Body)
	var b map[string]any
	json.Unmarshal(raw, &b)
	p.n++
	p.last = b
	who, _, _ := strings.Cut(strings.TrimPrefix(r.URL.Path, "/"), "/")
	stream := b["stream"] == true
	send := func(typ string, v any) {
		j, _ := json.Marshal(v)
		if !stream {
			w.Header().Set("content-type", "application/json")
			w.Write(j)
			return
		}
		w.Header().Set("content-type", "text/event-stream")
		if typ != "" {
			fmt.Fprintf(w, "event: %s\n", typ)
		}
		fmt.Fprintf(w, "data: %s\n\n", j)
	}
	if who == "a" {
		msgs := b["messages"].([]any)
		m := map[string]any{"role": "assistant", "content": nil, "reasoning_content": fmt.Sprintf("thought a%d", p.n)}
		finish := "tool_calls"
		if msgs[len(msgs)-1].(map[string]any)["role"] == "tool" {
			m["content"], finish = "done", "stop"
		} else {
			var calls []any
			for i := range 2 {
				calls = append(calls, map[string]any{"index": i, "id": fmt.Sprintf("call_a%d_%d", p.n, i), "type": "function",
					"function": map[string]any{"name": "f", "arguments": "{}"}})
			}
			m["tool_calls"] = calls
		}
		usage := map[string]any{"prompt_tokens": 5, "completion_tokens": 3, "total_tokens": 8}
		if !stream {
			send("", map[string]any{"id": "c", "object": "chat.completion", "created": 1, "model": "m", "usage": usage,
				"choices": []any{map[string]any{"index": 0, "message": m, "finish_reason": finish}}})
			return
		}
		chunk := func(delta map[string]any, finish any, usage any) {
			send("", map[string]any{"id": "c", "object": "chat.completion.chunk", "created": 1, "model": "m", "usage": usage,
				"choices": []any{map[string]any{"index": 0, "delta": delta, "finish_reason": finish}}})
		}
		chunk(m, nil, nil)
		chunk(map[string]any{}, finish, usage)
		io.WriteString(w, "data: [DONE]\n\n")
		return
	}
	input, _ := b["input"].([]any)
	for i, v := range input {
		it := v.(map[string]any)
		if e, ok := it["encrypted_content"].(string); ok && !strings.HasPrefix(e, "enc-"+who+"-") {
			w.WriteHeader(400)
			fmt.Fprintf(w, `{"error":{"message":"The encrypted content of input[%d] could not be verified.","type":"invalid_request_error","code":"invalid_encrypted_content"}}`, i)
			return
		}
	}
	out := []any{map[string]any{"id": fmt.Sprintf("rs_%d", p.n), "type": "reasoning", "summary": []any{}, "encrypted_content": fmt.Sprintf("enc-%s-%d", who, p.n)}}
	if len(input) > 0 && input[len(input)-1].(map[string]any)["type"] == "function_call_output" {
		out = append(out, map[string]any{"id": fmt.Sprintf("msg_%d", p.n), "type": "message", "role": "assistant", "status": "completed",
			"content": []any{map[string]any{"type": "output_text", "text": "done", "annotations": []any{}}}})
	} else {
		for i := range 2 {
			out = append(out, map[string]any{"id": fmt.Sprintf("fc_%d_%d", p.n, i), "type": "function_call", "status": "completed",
				"call_id": fmt.Sprintf("call_%s%d_%d", who, p.n, i), "name": "f", "arguments": "{}"})
		}
	}
	resp := map[string]any{"id": fmt.Sprintf("resp_%d", p.n), "object": "response", "created_at": 1, "status": "completed", "model": "m", "output": out,
		"usage": map[string]any{"input_tokens": 5, "output_tokens": 3, "total_tokens": 8,
			"input_tokens_details": map[string]any{"cached_tokens": 0}, "output_tokens_details": map[string]any{"reasoning_tokens": 1}}}
	if !stream {
		send("", resp)
		return
	}
	seq := 0
	event := func(typ string, v map[string]any) {
		v["type"], v["sequence_number"] = typ, seq
		seq++
		send(typ, v)
	}
	event("response.created", map[string]any{"response": map[string]any{"id": resp["id"], "object": "response", "status": "in_progress", "output": []any{}}})
	for i, v := range out {
		it := v.(map[string]any)
		started := maps.Clone(it)
		if it["type"] == "function_call" {
			started["arguments"] = ""
		} else if it["type"] == "message" {
			started["content"] = []any{}
		}
		event("response.output_item.added", map[string]any{"output_index": i, "item": started})
		switch it["type"] {
		case "function_call":
			event("response.function_call_arguments.delta", map[string]any{"output_index": i, "item_id": it["id"], "delta": "{}"})
			event("response.function_call_arguments.done", map[string]any{"output_index": i, "item_id": it["id"], "arguments": "{}"})
		case "message":
			event("response.output_text.delta", map[string]any{"output_index": i, "item_id": it["id"], "content_index": 0, "delta": "done"})
			event("response.output_text.done", map[string]any{"output_index": i, "item_id": it["id"], "content_index": 0, "text": "done"})
		}
		event("response.output_item.done", map[string]any{"output_index": i, "item": it})
	}
	event("response.completed", map[string]any{"response": resp})
	io.WriteString(w, "data: [DONE]\n\n") // as providers do, though the format does not ask for it
}

func portableSetup(t *testing.T) (*env, *strictProviders) {
	t.Helper()
	raw, err := os.ReadFile("testdata/errors.json")
	if err != nil {
		t.Fatal(err)
	}
	var f map[string]any
	if err := json.Unmarshal(raw, &f); err != nil {
		t.Fatal(err)
	}
	c := f["config"].(map[string]any)
	routes := []any{}
	for name, module := range map[string]string{"a": "chat/reasoning_content/in_tool_loops", "r1": "responses/openai", "r2": "responses/openai"} {
		c["providers"].(map[string]any)["strict-"+name] = map[string]any{"module": module, "url": "MOCK_URL/" + name, "key": "mock"}
		c["deployments"] = append(c["deployments"].([]any), map[string]any{"model": "small", "provider": "strict-" + name, "name": name, "issuer": "strict-" + name})
		c["routes"].(map[string]any)["to-"+name] = map[string]any{"strategy": map[string]any{"deployment": "strict-" + name + "/" + name}}
		routes = append(routes, "to-"+name)
	}
	c["keys"].(map[string]any)[appKey].(map[string]any)["routes"] = routes
	f["virtual_key_route_key"] = appKey
	raw, _ = json.Marshal(f)
	path := filepath.Join(t.TempDir(), "c.json")
	if err := os.WriteFile(path, raw, 0o600); err != nil {
		t.Fatal(err)
	}
	e := setupWith(t, path)
	p := &strictProviders{}
	h := http.HandlerFunc(p.ServeHTTP)
	e.override.Store(&h)
	t.Cleanup(func() { e.override.Store(nil) })
	e.mustAdmin("POST", "/v1/admin/users", map[string]any{"id": "po", "plan": "pro"}, 201)
	return e, p
}

// output is the output of a Responses answer, or the items of its stream as they were finished.
func output(t *testing.T, a answer, stream bool) []any {
	t.Helper()
	if !stream {
		var r struct{ Output []any }
		if err := json.Unmarshal([]byte(a.body), &r); err != nil {
			t.Fatal(err)
		}
		return r.Output
	}
	var out []any
	for _, line := range strings.Split(a.body, "\n") {
		var ev struct {
			Type string
			Item any
		}
		if d, ok := strings.CutPrefix(line, "data: "); ok && json.Unmarshal([]byte(d), &ev) == nil && ev.Type == "response.output_item.done" {
			out = append(out, ev.Item)
		}
	}
	return out
}

// TestPortableResponses: a client that keeps a Responses conversation itself ("store": false) can go
// on with it at any provider, whatever the order it moves in. Each provider gets back its own
// encrypted reasoning, never another's and never a block of the gateway, whether the client sends the
// outputs of the tools after the answer or each one right after its call.
func TestPortableResponses(t *testing.T) {
	e, p := portableSetup(t)
	for _, path := range []string{"a a a", "a r1 r1 a", "r1 r1 r2 r1", "r1 a r1 a", "a r2 r1 a r2"} {
		for _, stream := range []bool{false, true} {
			for _, inline := range []bool{false, true} {
				what := fmt.Sprintf("%s, stream %v, outputs inline %v", path, stream, inline)
				items := []any{map[string]any{"role": "user", "content": "q"}}
				own := map[string][]string{} // the encrypted reasoning each provider wrote
				for _, who := range strings.Fields(path) {
					a := e.send("/v1/responses", map[string]any{"model": "to-" + who, "user": "po", "input": items, "stream": stream, "store": false,
						"include": []any{"reasoning.encrypted_content"}, "prompt_cache_key": "chat-1",
						"tools": []any{map[string]any{"type": "function", "name": "f", "parameters": map[string]any{"type": "object"}}}})
					if a.status != 200 {
						t.Fatalf("%s: %s: %d %s", what, who, a.status, a.body)
					}
					sent, _ := json.Marshal(p.last)
					if strings.Contains(string(sent), "provant") {
						t.Fatalf("%s: %s got something of the gateway's: %s", what, who, sent)
					}
					if who != "a" {
						var got []string
						for _, v := range p.last["input"].([]any) {
							if c, ok := v.(map[string]any)["encrypted_content"].(string); ok {
								got = append(got, c)
							}
						}
						if !reflect.DeepEqual(got, own[who]) {
							t.Fatalf("%s: %s got the reasoning %v, want its own %v", what, who, got, own[who])
						}
						own[who] = append(own[who], fmt.Sprintf("enc-%s-%d", who, p.n))
						if p.last["prompt_cache_key"] != "chat-1" || p.last["store"] != false {
							t.Fatalf("%s: %s got prompt_cache_key %v, store %v", what, who, p.last["prompt_cache_key"], p.last["store"])
						}
					}
					var late []any
					calls := 0
					for _, v := range output(t, a, stream) {
						items = append(items, v)
						if it := v.(map[string]any); it["type"] == "function_call" {
							calls++
							res := map[string]any{"type": "function_call_output", "call_id": it["call_id"], "output": "ok"}
							if inline {
								items = append(items, res)
							} else {
								late = append(late, res)
							}
						}
					}
					items = append(items, late...)
					if calls == 0 {
						items = append(items, map[string]any{"role": "user", "content": "more"})
					}
				}
			}
		}
	}
}

// TestPortableAsWritten: a Responses provider gets a request of such a conversation as the client
// wrote it, also what no other provider could take, but for the blocks, and the item ids of the
// answers another provider wrote.
func TestPortableAsWritten(t *testing.T) {
	e, p := portableSetup(t)
	q := map[string]any{"role": "user", "content": "q"}
	body := func(who string, input any) map[string]any {
		return map[string]any{"model": "to-" + who, "user": "po", "input": input, "store": false, "instructions": "be brief",
			"text": map[string]any{"verbosity": "low"}, "reasoning": map[string]any{"effort": "high", "summary": "detailed"}, "service_tier": "flex",
			"tools": []any{map[string]any{"type": "web_search"}, map[string]any{"type": "function", "name": "f", "strict": true,
				"parameters": map[string]any{"type": "object", "properties": map[string]any{}, "additionalProperties": false}}}}
	}
	check := func(what string, want map[string]any) {
		t.Helper()
		raw, _ := json.Marshal(want)
		var w map[string]any
		json.Unmarshal(raw, &w)
		if !reflect.DeepEqual(p.last, w) {
			got, _ := json.Marshal(p.last)
			t.Fatalf("%s: the provider got %s\nwant %s", what, got, raw)
		}
	}
	answers := func(who string, input any) (items, calls, outputs []any) {
		t.Helper()
		b := map[string]any{"model": "to-" + who, "user": "po", "input": input, "store": false}
		if who != "a" {
			b = body(who, input)
		}
		a := e.send("/v1/responses", b)
		if a.status != 200 {
			t.Fatalf("%s: %d %s", who, a.status, a.body)
		}
		items = output(t, a, false)
		for _, v := range items {
			if it := v.(map[string]any); it["type"] == "function_call" {
				calls = append(calls, v)
				outputs = append(outputs, map[string]any{"type": "function_call_output", "call_id": it["call_id"], "output": "ok"})
			}
		}
		return items, calls, outputs
	}

	// Its own answer: every item of it, with its id and its reasoning; the block, the last item, not.
	items, _, outputs := answers("r1", []any{q})
	last := items[len(items)-1].(map[string]any)
	if s, _ := last["encrypted_content"].(string); !strings.HasPrefix(s, "provant:") || len(items) != 4 {
		t.Fatalf("want the provider's three items and a block, got %v", items)
	}
	answers("r1", slices.Concat([]any{q}, items, outputs))
	want := body("r1", slices.Concat([]any{q}, items[:3], outputs))
	want["model"] = "r1"
	check("its own answer", want)

	// Another provider's answer: the calls without their ids.
	items, calls, outputs := answers("a", []any{q})
	answers("r1", slices.Concat([]any{q}, items, outputs))
	for i, v := range calls {
		c := maps.Clone(v.(map[string]any))
		delete(c, "id")
		calls[i] = c
	}
	want = body("r1", slices.Concat([]any{q}, calls, outputs))
	want["model"] = "r1"
	check("another provider's answer", want)

	// A conversation the client leaves with the provider has no block.
	a := e.send("/v1/responses", map[string]any{"model": "to-r1", "user": "po", "input": "q"})
	if a.status != 200 || strings.Contains(a.body, "provant:") {
		t.Fatalf("%d %s", a.status, a.body)
	}
}
