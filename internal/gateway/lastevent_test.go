package gateway_test

import (
	"bytes"
	"context"
	"encoding/json"
	"io"
	"net/http"
	"strings"
	"sync"
	"testing"
	"time"
)

// TestProviderKeepsConnection: the provider's last event ends the answer. A provider that keeps its
// connection open after it, and then writes an error, keeps no client waiting: the answer is given
// whole and debited while the connection is still open, and nothing written later is read. The
// connection, read to its end after that, serves another request. It is the same when the error comes
// in the same bytes as the last event and the connection breaks there.
func TestProviderKeepsConnection(t *testing.T) {
	const chat, responses = "/v1/chat/completions", "/v1/responses"
	sse := map[string]string{
		"chat/none/never": `data: {"choices":[{"index":0,"delta":{"content":"whole"}}]}

data: {"choices":[{"index":0,"delta":{},"finish_reason":"stop"}]}

data: {"choices":[],"usage":{"prompt_tokens":7,"completion_tokens":3,"total_tokens":10}}

data: [DONE]

`,
		"responses/openai": `event: response.created
data: {"type":"response.created","response":{"id":"r","object":"response","status":"in_progress","output":[]}}

event: response.output_text.delta
data: {"type":"response.output_text.delta","item_id":"m","output_index":0,"content_index":0,"delta":"whole"}

event: response.completed
data: {"type":"response.completed","response":{"id":"r","object":"response","status":"completed","output":[{"id":"m","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"whole","annotations":[]}]}],"usage":{"input_tokens":7,"output_tokens":3,"total_tokens":10}}}

`}
	for module, answer := range sse {
		for _, path := range []string{chat, responses} {
			t.Run(module+" to "+path, func(t *testing.T) {
				e := pricedPolicy(t, "postpaid")
				at(e.config, "config", "providers", "mockoai")["module"] = module
				if err := e.reload(t); err != nil {
					t.Fatal(err)
				}
				const late = `data: {"type":"error","error":{"message":"late","type":"server_error"}}` + "\n\n"
				var mu sync.Mutex
				from, hold := map[string]int{}, make(chan struct{})
				up := http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
					mu.Lock()
					from[r.RemoteAddr]++
					mu.Unlock()
					io.Copy(io.Discard, r.Body)
					w.Header().Set("Content-Type", "text/event-stream")
					io.WriteString(w, answer)
					w.(http.Flusher).Flush()
					select {
					case <-hold:
					case <-r.Context().Done():
					}
					io.WriteString(w, late)
				})
				e.override.Store(&up)
				ask := func() {
					t.Helper()
					var body any = chatBody("cheap", "text", map[string]any{"stream": true})
					if path == responses {
						body = map[string]any{"model": "cheap", "input": "text", "stream": true}
					}
					raw, _ := json.Marshal(body)
					ctx, leave := context.WithTimeout(context.Background(), 10*time.Second)
					defer leave()
					req, _ := http.NewRequestWithContext(ctx, "POST", e.gw.URL+path, bytes.NewReader(raw))
					req.Header.Set("Authorization", "Bearer "+e.token)
					req.Header.Set("Content-Type", "application/json")
					res, err := http.DefaultClient.Do(req)
					if err != nil {
						t.Fatal(err)
					}
					defer res.Body.Close()
					got, err := io.ReadAll(res.Body)
					last := "data: [DONE]"
					if path == responses {
						last = `"response.completed"`
					}
					events := strings.Split(strings.TrimSpace(string(got)), "\n\n")
					if err != nil || res.StatusCode != 200 || !strings.Contains(string(got), "whole") || !strings.Contains(events[len(events)-1], last) || strings.Contains(string(got), "late") {
						t.Fatalf("status %d, %v: %s", res.StatusCode, err, got)
					}
				}
				settled := func(want int) {
					t.Helper()
					for end := time.Now().Add(10 * time.Second); ; time.Sleep(5 * time.Millisecond) {
						var n, all int
						if err := e.st.DB.QueryRow(`select count(*), sum(case when state = 'committed' then 1 else 0 end) from settlements`).Scan(&all, &n); err != nil || time.Now().After(end) {
							t.Fatalf("%d of %d debited: %v", n, all, err)
						}
						if n == want && all == want {
							return
						}
					}
				}
				ask()
				settled(1)
				row := at(e.mustAdmin("GET", "/v1/admin/usage/export", nil, 200).Body, "data", 0)
				if row["stream_end"] != "clean" {
					t.Errorf("it ended %v", row["stream_end"])
				}
				close(hold)
				again, n := false, 2
				for ; n < 12 && !again; n++ {
					time.Sleep(20 * time.Millisecond) // what is left of the answer before is read
					ask()
					settled(n)
					mu.Lock()
					for _, calls := range from {
						again = again || calls > 1
					}
					mu.Unlock()
				}
				if !again {
					t.Errorf("no connection served two calls: %v", from)
				}
				broken := http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
					io.Copy(io.Discard, r.Body)
					w.Header().Set("Content-Type", "text/event-stream")
					io.WriteString(w, answer+late)
					w.(http.Flusher).Flush()
					panic(http.ErrAbortHandler)
				})
				e.override.Store(&broken)
				ask()
				settled(n)
			})
		}
	}
}
