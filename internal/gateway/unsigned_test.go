package gateway_test

import (
	"encoding/json"
	"fmt"
	"io"
	"net/http"
	"strings"
	"testing"
)

// TestGeminiUnsignedCall: a Gemini model that signs nothing can call tools, in an answer and in a
// stream, and gets its call back in the next request with the signature Google documents for a call
// it did not sign.
func TestGeminiUnsignedCall(t *testing.T) {
	e := setupWith(t, "testdata/streams.json")
	e.mustAdmin("POST", "/v1/admin/users", map[string]any{"id": "gu", "plan": "pro"}, 201)
	var last map[string]any
	h := http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		raw, _ := io.ReadAll(r.Body)
		last = nil
		json.Unmarshal(raw, &last)
		part := `{"functionCall":{"name":"f","args":{"a":"x\"y"}}}`
		if strings.Contains(string(raw), "functionResponse") {
			part = `{"text":"done"}`
		}
		body := `{"candidates":[{"index":0,"finishReason":"STOP","content":{"role":"model","parts":[` + part + `]}}],` +
			`"usageMetadata":{"promptTokenCount":5,"candidatesTokenCount":3,"totalTokenCount":8}}`
		if strings.Contains(r.URL.Path, "stream") {
			w.Header().Set("content-type", "text/event-stream")
			fmt.Fprintf(w, "data: %s\r\n\r\n", body)
			return
		}
		w.Header().Set("content-type", "application/json")
		io.WriteString(w, body)
	})
	e.override.Store(&h)
	t.Cleanup(func() { e.override.Store(nil) })
	tools := []any{map[string]any{"type": "function", "function": map[string]any{"name": "f", "parameters": map[string]any{"type": "object"}}}}
	for _, stream := range []bool{false, true} {
		msgs := []any{map[string]any{"role": "user", "content": "q"}}
		a := e.send("/v1/chat/completions", map[string]any{"model": "gem", "user": "gu", "messages": msgs, "tools": tools, "stream": stream})
		if a.status != 200 || strings.Contains(a.body, `"error"`) {
			t.Fatalf("stream %v: %d %s", stream, a.status, a.body)
		}
		m := message(t, a.body, stream)
		calls, _ := m["tool_calls"].([]any)
		if len(calls) != 1 {
			t.Fatalf("stream %v: want one tool call: %v", stream, m)
		}
		call := calls[0].(map[string]any)
		if got := call["function"].(map[string]any)["arguments"]; got != `{"a":"x\"y"}` {
			t.Fatalf("stream %v: arguments %v", stream, got)
		}
		msgs = append(msgs, m, map[string]any{"role": "tool", "tool_call_id": call["id"], "content": "ok"})
		a = e.send("/v1/chat/completions", map[string]any{"model": "gem", "user": "gu", "messages": msgs, "tools": tools, "stream": stream})
		if a.status != 200 || !strings.Contains(a.body, "done") {
			t.Fatalf("stream %v, second request: %d %s", stream, a.status, a.body)
		}
		p := last["contents"].([]any)[1].(map[string]any)["parts"].([]any)[0].(map[string]any)
		if p["thoughtSignature"] != "skip_thought_signature_validator" {
			t.Fatalf("stream %v: the call went back as %v", stream, p)
		}
	}
}

// message is the assistant message of a chat answer, or the one its stream adds up to.
func message(t *testing.T, body string, stream bool) map[string]any {
	t.Helper()
	type choice struct {
		Message map[string]any
		Delta   map[string]any
	}
	if !stream {
		var r struct{ Choices []choice }
		if err := json.Unmarshal([]byte(body), &r); err != nil {
			t.Fatal(err)
		}
		return r.Choices[0].Message
	}
	m := map[string]any{"role": "assistant", "content": nil}
	var calls []any
	for _, line := range strings.Split(body, "\n") {
		var r struct{ Choices []choice }
		d, ok := strings.CutPrefix(line, "data: ")
		if !ok || json.Unmarshal([]byte(d), &r) != nil || len(r.Choices) == 0 {
			continue
		}
		for k, v := range r.Choices[0].Delta {
			switch k {
			case "role":
			case "content":
				if s, ok := v.(string); ok {
					old, _ := m[k].(string)
					m[k] = old + s
				}
			case "tool_calls":
				for _, x := range v.([]any) {
					c := x.(map[string]any)
					i := int(c["index"].(float64))
					if i == len(calls) {
						calls = append(calls, map[string]any{"id": c["id"], "type": "function", "function": map[string]any{"name": c["function"].(map[string]any)["name"], "arguments": ""}})
					}
					f := calls[i].(map[string]any)["function"].(map[string]any)
					if s, ok := c["function"].(map[string]any)["arguments"].(string); ok {
						f["arguments"] = f["arguments"].(string) + s
					}
				}
			default:
				m[k] = v
			}
		}
	}
	if calls != nil {
		m["tool_calls"] = calls
	}
	return m
}
