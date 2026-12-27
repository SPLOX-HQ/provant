package gateway_test

import (
	"context"
	"encoding/json"
	"fmt"
	"io"
	"net/http"
	"os"
	"strings"
	"testing"
	"time"
)

// TestDeepInputs: answers and requests for which the core needs more stack than a cgo thread has
// (lib mode runs them on a slot's stack). Each gets a complete 200 answer and its ledger row, and
// the gateway stays up: /healthz answers and a plain request is served. It takes minutes, so it
// runs only with PROVANT_DEEP_TEST=1 (scripts/acceptance.sh sets it).
func TestDeepInputs(t *testing.T) {
	if os.Getenv("PROVANT_DEEP_TEST") == "" {
		t.Skip("slow (minutes): set PROVANT_DEEP_TEST=1 (acceptance.sh does)")
	}
	e := setup(t)
	e.mustAdmin("POST", "/v1/admin/users", map[string]any{"id": "deep", "plan": "pro"}, 201)
	app := map[string]string{"Authorization": "Bearer " + appKey}
	// route cheap: a chat-dialect target (mockoai/gpt-small); default: an anthropic one
	// (mockanth/claude-big) for a user below 80 % of its 5h limit.
	routes := []string{"cheap", "default"}

	charged := func(name, id string) {
		t.Helper()
		deadline := time.Now().Add(30 * time.Second)
		for {
			if _, err := e.st.RecordOf(context.Background(), id); err == nil {
				return
			}
			if time.Now().After(deadline) {
				t.Fatalf("%s: no ledger row for request %q", name, id)
			}
			time.Sleep(50 * time.Millisecond)
		}
	}
	alive := func(after string) {
		t.Helper()
		r, err := http.Get(e.gw.URL + "/healthz")
		if err != nil || r.StatusCode != 200 {
			t.Fatalf("after %s: /healthz %v %v", after, r, err)
		}
		r.Body.Close()
		if c := e.chat("deep", "cheap", "still there?", nil); c.Status != 200 {
			t.Fatalf("after %s: a plain request answers %d %s", after, c.Status, c.Raw)
		}
	}
	// One request: the whole answer read, 200 with its end (the stream's terminal event, or a
	// JSON body), and its ledger row.
	one := func(name, path string, body map[string]any, end string) {
		t.Helper()
		t0 := time.Now()
		hr := e.post(path, body, app)
		raw, err := io.ReadAll(hr.Body)
		hr.Body.Close()
		if err != nil || hr.StatusCode != 200 || !strings.Contains(string(raw), end) {
			t.Fatalf("%s: %d %v, %d bytes, end %q missing: %.300s", name, hr.StatusCode, err, len(raw), end, raw)
		}
		charged(name, hr.Header.Get("X-Request-Id"))
		t.Logf("PASS %s: 200, %d bytes, %s, ledger row, %.2f s", name, len(raw), end, time.Since(t0).Seconds())
	}

	// Streamed answers of 700 .. 20,000 chunks, both dialects, both endpoints.
	for _, n := range []int{700, 1000, 4000, 20000} {
		e.up.Chunks = n
		for _, route := range routes {
			one(fmt.Sprintf("stream of %d chunks, route %s, /v1/chat/completions", n, route), "/v1/chat/completions",
				chatBody(route, "Write a long story.", map[string]any{"user": "deep", "stream": true, "max_tokens": 5000,
					"stream_options": map[string]any{"include_usage": true}}), "data: [DONE]")
			one(fmt.Sprintf("stream of %d chunks, route %s, /v1/responses", n, route), "/v1/responses",
				respBody(route, "Write a long story.", map[string]any{"user": "deep", "stream": true, "max_output_tokens": 5000}),
				"response.completed")
		}
	}
	e.up.Chunks = 0
	alive("the long streams")

	// JSON inside a tool call's arguments string, from the client.
	shapes := []struct{ name, args string }{
		{"arguments: arrays nested 50,000 deep", `{"a":` + strings.Repeat("[", 50_000) + strings.Repeat("]", 50_000) + "}"},
		{"arguments: objects nested 50,000 deep", strings.Repeat(`{"a":`, 50_000) + "1" + strings.Repeat("}", 50_000)},
		{"arguments: one string of 90 KB", `{"a":"` + strings.Repeat("x", 90_000) + `"}`},
		{"arguments: an array of 200,000 elements", `{"a":[` + strings.Repeat("0,", 199_999) + "0]}"},
	}
	for i, sh := range shapes {
		// An anthropic target gets the arguments as a JSON object in the upstream body: the mock
		// (Go's encoding/json, 10,000 levels at most) refuses the nested ones, as a provider may.
		rs := routes
		if i < 2 {
			rs = routes[:1]
		}
		for _, route := range rs {
			msgs := []any{
				map[string]any{"role": "user", "content": "hi"},
				map[string]any{"role": "assistant", "content": nil, "tool_calls": []any{map[string]any{"id": "call_1", "type": "function",
					"function": map[string]any{"name": "f", "arguments": sh.args}}}},
				map[string]any{"role": "tool", "tool_call_id": "call_1", "content": "ok"},
				map[string]any{"role": "user", "content": "go on"},
			}
			one(fmt.Sprintf("tool_calls[].function.%s, route %s, /v1/chat/completions", sh.name, route), "/v1/chat/completions",
				map[string]any{"model": route, "user": "deep", "max_tokens": 20, "messages": msgs}, `"choices"`)
		}
		one(fmt.Sprintf("function_call.%s, route cheap, /v1/responses", sh.name), "/v1/responses",
			map[string]any{"model": "cheap", "user": "deep", "max_output_tokens": 20, "input": []any{
				map[string]any{"type": "message", "role": "user", "content": "hi"},
				map[string]any{"type": "function_call", "call_id": "c1", "name": "f", "arguments": sh.args},
				map[string]any{"type": "function_call_output", "call_id": "c1", "output": "ok"}}}, `"output"`)
	}
	alive("the deep arguments")

	// 131,000 and 400,000 messages.
	for _, n := range []int{131_000, 400_000} {
		ms := make([]any, n)
		for i := range ms {
			ms[i] = map[string]any{"role": "user", "content": "hi"}
		}
		one(fmt.Sprintf("%d messages, route cheap", n), "/v1/chat/completions",
			map[string]any{"model": "cheap", "user": "deep", "max_tokens": 20, "messages": ms}, `"choices"`)
	}
	alive("the wide requests")

	// The upstream's tool call carries 100,000 characters of arguments (chat non-stream and stream,
	// anthropic stream).
	args := `{"a":"` + strings.Repeat("y", 100_000) + `"}`
	h := http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		var req map[string]any
		json.NewDecoder(r.Body).Decode(&req)
		stream := req["stream"] == true
		aj, _ := json.Marshal(args)
		switch {
		case strings.HasSuffix(r.URL.Path, "/messages") && stream:
			w.Header().Set("content-type", "text/event-stream")
			fmt.Fprint(w, "event: message_start\ndata: {\"type\":\"message_start\",\"message\":{\"id\":\"msg_1\",\"type\":\"message\",\"role\":\"assistant\",\"model\":\"claude-big\",\"content\":[],\"stop_reason\":null,\"usage\":{\"input_tokens\":10,\"output_tokens\":1}}}\n\n")
			fmt.Fprint(w, "event: content_block_start\ndata: {\"type\":\"content_block_start\",\"index\":0,\"content_block\":{\"type\":\"tool_use\",\"id\":\"toolu_1\",\"name\":\"f\",\"input\":{}}}\n\n")
			pj, _ := json.Marshal(map[string]any{"type": "content_block_delta", "index": 0, "delta": map[string]any{"type": "input_json_delta", "partial_json": args}})
			fmt.Fprintf(w, "event: content_block_delta\ndata: %s\n\n", pj)
			fmt.Fprint(w, "event: content_block_stop\ndata: {\"type\":\"content_block_stop\",\"index\":0}\n\n")
			fmt.Fprint(w, "event: message_delta\ndata: {\"type\":\"message_delta\",\"delta\":{\"stop_reason\":\"tool_use\",\"stop_sequence\":null},\"usage\":{\"output_tokens\":20}}\n\n")
			fmt.Fprint(w, "event: message_stop\ndata: {\"type\":\"message_stop\"}\n\n")
		case strings.HasSuffix(r.URL.Path, "/messages"):
			w.Header().Set("content-type", "application/json")
			fmt.Fprintf(w, `{"id":"msg_1","type":"message","role":"assistant","model":"claude-big","content":[{"type":"tool_use","id":"toolu_1","name":"f","input":%s}],"stop_reason":"tool_use","usage":{"input_tokens":10,"output_tokens":20}}`, args)
		case stream:
			w.Header().Set("content-type", "text/event-stream")
			head := `{"id":"c1","object":"chat.completion.chunk","created":1,"model":"gpt-small","choices":[{"index":0,"delta":`
			fmt.Fprintf(w, "data: %s{\"role\":\"assistant\",\"content\":null,\"tool_calls\":[{\"index\":0,\"id\":\"call_1\",\"type\":\"function\",\"function\":{\"name\":\"f\",\"arguments\":\"\"}}]},\"finish_reason\":null}]}\n\n", head)
			fmt.Fprintf(w, "data: %s{\"tool_calls\":[{\"index\":0,\"function\":{\"arguments\":%s}}]},\"finish_reason\":null}]}\n\n", head, aj)
			fmt.Fprintf(w, "data: %s{},\"finish_reason\":\"tool_calls\"}]}\n\n", head)
			fmt.Fprint(w, "data: {\"id\":\"c1\",\"object\":\"chat.completion.chunk\",\"created\":1,\"model\":\"gpt-small\",\"choices\":[],\"usage\":{\"prompt_tokens\":10,\"completion_tokens\":20,\"total_tokens\":30}}\n\n")
			fmt.Fprint(w, "data: [DONE]\n\n")
		default:
			w.Header().Set("content-type", "application/json")
			fmt.Fprintf(w, `{"id":"c1","object":"chat.completion","created":1,"model":"gpt-small","choices":[{"index":0,"message":{"role":"assistant","content":null,"tool_calls":[{"id":"call_1","type":"function","function":{"name":"f","arguments":%s}}]},"finish_reason":"tool_calls"}],"usage":{"prompt_tokens":10,"completion_tokens":20,"total_tokens":30}}`, aj)
		}
	})
	e.override.Store(&h)
	ask := map[string]any{"user": "deep", "max_tokens": 50}
	one("upstream tool call of 100,000 characters, route cheap, non-stream", "/v1/chat/completions",
		chatBody("cheap", "write it", ask), `"tool_calls"`)
	one("upstream tool call of 100,000 characters, route cheap, stream", "/v1/chat/completions",
		chatBody("cheap", "write it", map[string]any{"user": "deep", "max_tokens": 50, "stream": true}), "data: [DONE]")
	one("upstream tool call of 100,000 characters, route default (anthropic), stream", "/v1/chat/completions",
		chatBody("default", "write it", map[string]any{"user": "deep", "max_tokens": 50, "stream": true}), "data: [DONE]")
	one("upstream tool call of 100,000 characters, route cheap, /v1/responses", "/v1/responses",
		respBody("cheap", "write it", map[string]any{"user": "deep", "max_output_tokens": 50}), `"function_call"`)
	e.override.Store(nil)
	alive("the upstream's long tool calls")
	t.Log("PASS every deep input answered 200 with its ledger row; the gateway stayed up")
}
