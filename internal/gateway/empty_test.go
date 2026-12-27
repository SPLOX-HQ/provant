package gateway_test

import (
	"encoding/json"
	"fmt"
	"io"
	"net/http"
	"strings"
	"testing"
)

// TestEmptyAnswer: an answer with nothing in it is an answer when the provider says why it ended (the
// output limit came first), and is charged. Without a reason that explains it, it is the model's
// failure: 502 upstream_empty, retryable, and the deployment stays in service for everybody else.
func TestEmptyAnswer(t *testing.T) {
	e := setupWith(t, "testdata/streams.json")
	e.mustAdmin("POST", "/v1/admin/users", map[string]any{"id": "ea", "plan": "pro"}, 201)
	var reason, text string
	h := http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		content := ""
		if text != "" {
			content = `"content":{"role":"model","parts":[{"text":"` + text + `"}]},`
		}
		body := `{"candidates":[{"index":0,` + content + `"finishReason":"` + reason + `"}],` +
			`"usageMetadata":{"promptTokenCount":5,"thoughtsTokenCount":3,"totalTokenCount":8}}`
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
	ask := func(stream bool) answer {
		return e.send("/v1/chat/completions", map[string]any{"model": "gem", "user": "ea", "stream": stream,
			"messages": []any{map[string]any{"role": "user", "content": "q"}}})
	}
	for _, stream := range []bool{false, true} {
		reason, text = "MAX_TOKENS", ""
		if a := ask(stream); a.status != 200 || !strings.Contains(a.body, `"length"`) || strings.Contains(a.body, `"error"`) {
			t.Fatalf("stream %v, the limit came first: %d %s", stream, a.status, a.body)
		}
		reason = "MALFORMED_FUNCTION_CALL"
		for range 20 { // far more than any allowed_fails of the test's config
			a := ask(stream)
			var b struct {
				Error struct{ Code, Message string }
			}
			json.Unmarshal([]byte(a.body), &b)
			if a.status != 502 || b.Error.Code != "upstream_empty" || strings.Contains(a.body, "gemini") {
				t.Fatalf("stream %v, no answer: %d %s", stream, a.status, a.body)
			}
		}
		reason, text = "STOP", "hi"
		if a := ask(stream); a.status != 200 || !strings.Contains(a.body, "hi") {
			t.Fatalf("stream %v, after the empty answers: %d %s", stream, a.status, a.body)
		}
	}
}
