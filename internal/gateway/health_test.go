package gateway_test

import (
	"bytes"
	"context"
	"encoding/json"
	"fmt"
	"io"
	"net/http"
	"strings"
	"sync/atomic"
	"testing"
	"time"
)

// TestHealthClientErrors, with the example configs' rule (allowed_fails 3, cooldown_seconds 60): a
// provider's 400s, caused by one user's bad requests, do not take the deployment out of service. 10
// of them in a row, on the non-stream, stream and /v1/responses paths, leave route cheap (one
// deployment) available: another user's next request answers 200 from the upstream. 4 provider 500s
// do pause the deployment.
func TestHealthClientErrors(t *testing.T) {
	e := setup(t)
	for _, u := range []string{"alice", "mallory"} {
		e.mustAdmin("POST", "/v1/admin/users", map[string]any{"id": u, "plan": "pro"}, 201)
	}
	var calls atomic.Int32
	h := http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		calls.Add(1)
		b, _ := io.ReadAll(r.Body)
		switch {
		case bytes.Contains(b, []byte("SCN=err-400")):
			w.Header().Set("content-type", "application/json")
			w.WriteHeader(400)
			io.WriteString(w, `{"error":{"message":"Invalid value for 'messages'","type":"invalid_request_error","param":"messages","code":null}}`)
		case bytes.Contains(b, []byte("SCN=err-500")):
			w.Header().Set("content-type", "application/json")
			w.WriteHeader(500)
			io.WriteString(w, `{"error":{"message":"internal error","type":"server_error","param":null,"code":null}}`)
		default:
			r.Body = io.NopCloser(bytes.NewReader(b))
			e.up.ServeHTTP(w, r)
		}
	})
	e.override.Store(&h)
	defer e.override.Store(nil)
	app := map[string]string{"Authorization": "Bearer " + appKey}
	send := func(path, user, text string, stream bool) (int, string) {
		var body map[string]any
		if path == "/v1/responses" {
			body = respBody("cheap", text, map[string]any{"user": user, "stream": stream})
		} else {
			body = chatBody("cheap", text, map[string]any{"user": user, "stream": stream})
		}
		hr := e.post(path, body, app)
		raw, _ := io.ReadAll(hr.Body)
		hr.Body.Close()
		return hr.StatusCode, string(raw)
	}
	if st, raw := send("/v1/chat/completions", "alice", "hello", false); st != 200 {
		t.Fatalf("alice before: %d %s", st, raw)
	}
	for _, p := range []struct {
		path   string
		stream bool
	}{{"/v1/chat/completions", false}, {"/v1/chat/completions", true}, {"/v1/responses", false}, {"/v1/responses", true}} {
		for i := 1; i <= 10; i++ {
			if st, raw := send(p.path, "mallory", "a request the provider rejects SCN=err-400", p.stream); st != 400 {
				t.Fatalf("%s stream=%v: mallory's bad request %d answered %d %s (want the provider's 400)", p.path, p.stream, i, st, raw)
			}
		}
		before := calls.Load()
		st, raw := send(p.path, "alice", "hello", p.stream)
		if st != 200 || calls.Load() != before+1 {
			t.Fatalf("%s stream=%v: after 10 provider 400s alice got %d (upstream calls +%d): %.200s (want 200 from the upstream)",
				p.path, p.stream, st, calls.Load()-before, raw)
		}
		t.Logf("PASS %s stream=%v: 10 provider 400s in a row, then another user's request answers 200 from the upstream", p.path, p.stream)
	}
	var sts []string
	for i := 1; i <= 4; i++ {
		st, _ := send("/v1/chat/completions", "mallory", "SCN=err-500", false)
		sts = append(sts, fmt.Sprint(st))
	}
	before := calls.Load()
	st, raw := send("/v1/chat/completions", "alice", "hello", false)
	if st != 503 || calls.Load() != before || !strings.Contains(raw, "no_target") {
		t.Fatalf("after 4 provider 500s (%s) alice got %d with %d upstream calls: %.200s (want 503 no_target, the deployment paused)",
			strings.Join(sts, " "), st, calls.Load()-before, raw)
	}
	t.Logf("PASS 4 provider 500s (%s) still pause the deployment: the next request answers 503 no_target without an upstream call", strings.Join(sts, " "))
}

// TestHealthClientLeaves, with the same rule: clients that leave before the answer begins, whether the
// provider has answered nothing yet or only the head of its answer, take no deployment out of service.
func TestHealthClientLeaves(t *testing.T) {
	e := setup(t)
	e.mustAdmin("POST", "/v1/admin/users", map[string]any{"id": "alice", "plan": "pro"}, 201)
	reached := make(chan struct{})
	var head atomic.Bool
	h := http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		b, _ := io.ReadAll(r.Body)
		if !bytes.Contains(b, []byte("SCN=silent")) {
			r.Body = io.NopCloser(bytes.NewReader(b))
			e.up.ServeHTTP(w, r)
			return
		}
		if head.Load() {
			w.Header().Set("content-type", "text/event-stream")
			w.WriteHeader(200)
			w.(http.Flusher).Flush()
		}
		reached <- struct{}{}
		<-r.Context().Done()
	})
	e.override.Store(&h)
	defer e.override.Store(nil)
	body := func(path, text string, stream bool) map[string]any {
		if path == "/v1/responses" {
			return respBody("cheap", text, map[string]any{"user": "alice", "stream": stream})
		}
		return chatBody("cheap", text, map[string]any{"user": "alice", "stream": stream})
	}
	events := func() (n int) {
		if err := e.st.DB.QueryRow(`SELECT count(*) FROM health_events WHERE failed`).Scan(&n); err != nil {
			t.Fatal(err)
		}
		return n
	}
	for _, p := range []struct {
		path         string
		stream, head bool
	}{{"/v1/chat/completions", false, false}, {"/v1/chat/completions", true, false}, {"/v1/chat/completions", true, true},
		{"/v1/responses", false, false}, {"/v1/responses", true, false}, {"/v1/responses", true, true}} {
		head.Store(p.head)
		for i := 0; i < 5; i++ {
			ctx, leave := context.WithCancel(context.Background())
			b, _ := json.Marshal(body(p.path, "SCN=silent", p.stream))
			req, _ := http.NewRequestWithContext(ctx, "POST", e.gw.URL+p.path, bytes.NewReader(b))
			req.Header.Set("Authorization", "Bearer "+appKey)
			req.Header.Set("content-type", "application/json")
			left := make(chan struct{})
			go func() {
				defer close(left)
				if r, err := http.DefaultClient.Do(req); err == nil {
					r.Body.Close()
				}
			}()
			select {
			case <-reached:
			case <-left:
				t.Fatalf("%s stream=%v head=%v: client %d was refused, %d failures counted", p.path, p.stream, p.head, i+1, events())
			}
			leave()
			<-left
		}
		time.Sleep(200 * time.Millisecond) // the gateway ends the attempts
		hr := e.post(p.path, body(p.path, "hello", p.stream), map[string]string{"Authorization": "Bearer " + appKey})
		raw, _ := io.ReadAll(hr.Body)
		hr.Body.Close()
		if n := events(); hr.StatusCode != 200 || n != 0 {
			t.Fatalf("%s stream=%v head=%v: after 5 clients left the next got %d, %d failures counted: %.200s", p.path, p.stream, p.head, hr.StatusCode, n, raw)
		}
	}
}
