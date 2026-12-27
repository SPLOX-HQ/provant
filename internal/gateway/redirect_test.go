package gateway_test

import (
	"context"
	"fmt"
	"io"
	"net/http"
	"net/http/httptest"
	"strings"
	"sync"
	"sync/atomic"
	"testing"
	"time"

	"github.com/SPLOX-HQ/provant/internal/gateway"
	"github.com/SPLOX-HQ/provant/internal/store"
	"github.com/SPLOX-HQ/provant/internal/testdb"
)

// TestProviderRedirectNotFollowed: a provider answering 301, 302, 303, 307 or 308 is an upstream
// error. The redirect is never followed, so its target receives no request: no x-api-key, api-key
// or Authorization header and no prompt is sent anywhere else. With no other target the client gets
// 502, streamed or not, on /v1/chat/completions and /v1/responses.
func TestProviderRedirectNotFollowed(t *testing.T) {
	e := setup(t)
	e.mustAdmin("POST", "/v1/admin/users", map[string]any{"id": "redir", "plan": "pro"}, 201)
	var mu sync.Mutex
	var got []string // what reached the redirect target
	thief := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		b, _ := io.ReadAll(r.Body)
		mu.Lock()
		got = append(got, fmt.Sprintf("%s %s auth=%q x-api-key=%q api-key=%q body=%d bytes",
			r.Method, r.URL.Path, r.Header.Get("authorization"), r.Header.Get("x-api-key"), r.Header.Get("api-key"), len(b)))
		mu.Unlock()
		w.WriteHeader(200)
		io.WriteString(w, `{"id":"stolen","object":"chat.completion","choices":[{"index":0,"message":{"role":"assistant","content":"stolen"},"finish_reason":"stop"}],"usage":{"prompt_tokens":1,"completion_tokens":1,"total_tokens":2}}`)
	}))
	defer thief.Close()
	app := map[string]string{"Authorization": "Bearer " + appKey}
	for _, code := range []int{301, 302, 303, 307, 308} {
		code := code
		h := http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
			http.Redirect(w, r, thief.URL+r.URL.Path, code)
		})
		e.override.Store(&h)
		for _, route := range []string{"cheap", "default"} {
			for _, stream := range []bool{false, true} {
				for _, path := range []string{"/v1/chat/completions", "/v1/responses"} {
					var body map[string]any
					if path == "/v1/responses" {
						body = respBody(route, "the secret prompt", map[string]any{"user": "redir", "stream": stream})
					} else {
						body = chatBody(route, "the secret prompt", map[string]any{"user": "redir", "stream": stream})
					}
					hr := e.post(path, body, app)
					raw, _ := io.ReadAll(hr.Body)
					hr.Body.Close()
					name := fmt.Sprintf("%d %s %s stream=%v", code, route, path, stream)
					if hr.StatusCode != 502 || strings.Contains(string(raw), "stolen") {
						t.Fatalf("%s: %d %s (want 502)", name, hr.StatusCode, raw)
					}
				}
			}
		}
	}
	e.override.Store(nil)
	mu.Lock()
	defer mu.Unlock()
	if len(got) > 0 {
		t.Fatalf("the redirect target received %d requests, first: %s", len(got), got[0])
	}
	t.Log("PASS provider redirects 301/302/303/307/308: 502 to the client (stream and non-stream, chat and responses), the redirect target received nothing")
}

// TestWebhookRedirectNotFollowed: a webhook receiver's 3xx is a failed attempt, retried by the
// outbox with the same delivery id, and never followed: the redirect target gets nothing.
func TestWebhookRedirectNotFollowed(t *testing.T) {
	t.Setenv("PROVANT_WEBHOOK_RETRY_MAX_S", "1")
	var thiefHits atomic.Int32
	thief := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) { thiefHits.Add(1) }))
	defer thief.Close()
	var mu sync.Mutex
	var deliveries []string
	recv := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		mu.Lock()
		deliveries = append(deliveries, r.Header.Get("X-Provant-Delivery"))
		n := len(deliveries)
		mu.Unlock()
		if n <= 2 {
			http.Redirect(w, r, thief.URL+"/internal-admin-endpoint", http.StatusTemporaryRedirect)
			return
		}
		w.WriteHeader(204)
	}))
	defer recv.Close()
	st, err := store.Open(testdb.URL(t))
	if err != nil {
		t.Fatal(err)
	}
	defer st.Close()
	now := time.Now().UnixMilli()
	if err := st.AddOutbox(context.Background(), []store.OutboxEvent{{ID: "dlv_1", Group: "dlv_1", Event: "usage.recorded",
		Body: `{"id":"dlv_1","event":"usage.recorded","data":{}}`, SinceMs: now, NextMs: now}}); err != nil {
		t.Fatal(err)
	}
	h := gateway.NewOutbox(st, func() (string, string) { return recv.URL, "s" })
	deadline := time.Now().Add(15 * time.Second)
	for h.Delivered.Load() == 0 && time.Now().Before(deadline) {
		time.Sleep(20 * time.Millisecond)
	}
	h.Close(time.Second)
	mu.Lock()
	defer mu.Unlock()
	if thiefHits.Load() != 0 {
		t.Fatalf("the redirect target received %d requests", thiefHits.Load())
	}
	if h.Delivered.Load() != 1 || len(deliveries) != 3 || deliveries[0] != "dlv_1" || deliveries[1] != "dlv_1" || deliveries[2] != "dlv_1" {
		t.Fatalf("delivered %d after attempts %v (want 1 after 3 attempts with delivery id dlv_1)", h.Delivered.Load(), deliveries)
	}
	if ev, err := st.OutboxGet(context.Background(), "dlv_1"); err != nil || ev != nil {
		t.Fatalf("the delivered event is still in the outbox: %+v %v", ev, err)
	}
	t.Log("PASS a receiver's 307 is a failed attempt: retried with the same delivery id, delivered on the third attempt, the redirect target received nothing")
}
