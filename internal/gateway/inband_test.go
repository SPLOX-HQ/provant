package gateway_test

import (
	"fmt"
	"io"
	"net/http"
	"strings"
	"sync/atomic"
	"testing"
)

// A server can commit a 200, send a keep-alive and then report the failure in the
// first chunk. Only the error class, not the transport's 200, should reach routing.
func TestInBandHTTPError(t *testing.T) {
	e := setupWith(t, "testdata/errors.json")
	e.edit(func(_, cfg map[string]any) {
		// In particular, server_error must NOT permit a fallback in this test.
		for _, name := range []string{"c2", "r2"} {
			route := cfg["routes"].(map[string]any)[name].(map[string]any)
			route["on"] = []string{"rate_limited", "timeout"}
		}
	})
	e.mustAdmin("POST", "/v1/admin/users", map[string]any{"id": "inband", "plan": "pro"}, 201)
	for _, tc := range []struct {
		endpoint, code, message string
		status                  int
		class, typ              string
		retry                   bool
	}{
		{"chat", "429", "Provider returned error", 429, "rate_limited", "rate_limit_error", true},
		{"chat", "504", "Upstream request timed out", 504, "timeout", "server_error", true},
		{"chat", "400", "Invalid model parameters", 400, "invalid_request", "invalid_request_error", false},
		{"chat", "402", "Insufficient credits", 429, "quota_exceeded", "rate_limit_error", false},
		{"chat", "429.0", "Quota exhausted", 429, "quota_exceeded", "rate_limit_error", false},
		{"chat", "4e2", "Context length exceeded", 400, "context_length_exceeded", "invalid_request_error", false},
		{"chat", "429.0000000000000001", "Provider returned error", 500, "", "server_error", true},
		{"responses", "429", "Too many requests", 429, "rate_limited", "rate_limit_error", true},
		{"responses", "504", "Upstream request timed out", 504, "timeout", "server_error", true},
		{"responses", "400", "Invalid model parameters", 400, "invalid_request", "invalid_request_error", false},
	} {
		t.Run(tc.endpoint+"/"+tc.code, func(t *testing.T) {
			var attempts, backups atomic.Int32
			h := http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
				if !strings.HasPrefix(r.URL.Path, vxPath) {
					backups.Add(1)
					e.up.ServeHTTP(w, r)
					return
				}
				attempts.Add(1)
				w.Header().Set("Content-Type", "text/event-stream")
				if tc.code == "429" {
					w.Header().Set("Retry-After", "7")
				}
				if tc.endpoint == "responses" {
					if tc.code == "504" {
						fmt.Fprintf(w, `event: response.failed
data: {"type":"response.failed","response":{"id":"resp_test","status":"failed","error":{"code":%s,"message":%q}}}

`, tc.code, tc.message)
					} else {
						fmt.Fprintf(w, `event: error
data: {"type":"error","code":%s,"message":%q,"param":null}

`, tc.code, tc.message)
					}
					return
				}
				io.WriteString(w, ": OPENROUTER PROCESSING\n\n")
				w.(http.Flusher).Flush()
				fmt.Fprintf(w, `data: {"id":"gen-test","object":"chat.completion.chunk",`+
					`"error":{"code":%s,"message":%q,"metadata":{"provider_name":"mock","raw":"internal detail"}},`+
					`"choices":[{"index":0,"delta":{},"finish_reason":"error"}]}`+"\n\ndata: [DONE]\n\n", tc.code, tc.message)
			})
			e.override.Store(&h)
			defer e.override.Store(nil)
			for _, route := range []string{"1", "2"} {
				e.clock.Add(10) // past the preceding attempt's Retry-After
				before := e.ledgerRows()
				a := e.send(bodyFor(tc.endpoint, routeOf(tc.endpoint, route), "inband", true))
				if attempts.Swap(0) != 1 || strings.Contains(a.body, "internal detail") {
					t.Fatal("expected exactly one attempt on the first target and no metadata in the answer")
				}
				if route == "2" && (tc.class == "rate_limited" || tc.class == "timeout") {
					if backups.Load() != 1 || a.status != 200 || !a.terminal || a.errEvent != nil || strings.Contains(a.body, tc.message) {
						t.Fatalf("expected only the backup's successful stream, got status %d, backups %d", a.status, backups.Load())
					}
					continue
				}
				if backups.Load() != 0 || a.status != tc.status || a.terminal {
					t.Fatalf("want status %d, no backup; got %d, backups %d", tc.status, a.status, backups.Load())
				}
				if before != e.ledgerRows() {
					t.Fatal("an error before the first content was charged")
				}
				if tc.code == "429" && a.hdr.Get("Retry-After") != "7" {
					t.Fatal("missing provider Retry-After")
				}
				er := shaped(t, tc.code, []byte(a.body))
				p, _ := er["provant"].(map[string]any)
				class, _ := p["class"].(string)
				if class != tc.class || er["type"] != tc.typ || er["code"] != nil || er["message"] != tc.message ||
					p["origin"] != "provider" || p["retryable"] != tc.retry {
					t.Fatalf("wrong error: class=%q type=%v origin=%v retryable=%v", class, er["type"], p["origin"], p["retryable"])
				}
			}
		})
	}

	t.Run("after content", func(t *testing.T) {
		var attempts atomic.Int32
		h := http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
			attempts.Add(1)
			w.Header().Set("Content-Type", "text/event-stream")
			io.WriteString(w, `data: {"choices":[{"index":0,"delta":{"content":"Hello"}}]}`+"\n\n"+
				`data: {"error":{"code":429,"message":"Rate limit exceeded"}}`+"\n\ndata: [DONE]\n\n")
		})
		e.override.Store(&h)
		defer e.override.Store(nil)
		a := e.send(bodyFor("chat", "c2", "inband", true))
		if a.status != 200 || !strings.Contains(a.body, "Hello") || a.terminal || a.errEvent == nil || attempts.Load() != 1 {
			t.Fatalf("expected one interrupted stream, got status %d and %d attempts", a.status, attempts.Load())
		}
		er := shaped(t, "after content", a.errEvent)
		p, _ := er["provant"].(map[string]any)
		if er["code"] != "stream_interrupted" || p["status"] != float64(429) || p["origin"] != "provider" {
			t.Fatal("an interrupted stream lost the provider status")
		}
	})

	// Whole chat answers use the same error reader. The newly recognized 4xx
	// must not fall through to charging a successful response.
	t.Run("whole", func(t *testing.T) {
		h := http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
			w.Header().Set("Content-Type", "application/json")
			io.WriteString(w, `{"error":{"code":429,"message":"Rate limit exceeded"}}`)
		})
		e.override.Store(&h)
		defer e.override.Store(nil)
		before := e.ledgerRows()
		a := e.send(bodyFor("chat", "c1", "inband", false))
		if a.status != 429 || a.hdr.Get("X-Provant-Charge-Error") != "" || before != e.ledgerRows() {
			t.Fatalf("expected an uncharged 429, got %d", a.status)
		}
	})
}
