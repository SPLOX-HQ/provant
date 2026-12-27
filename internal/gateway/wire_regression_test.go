package gateway_test

import (
	"encoding/json"
	"io"
	"net/http"
	"strings"
	"sync/atomic"
	"testing"
)

func TestWireHooksEmbeddingsAndStreamScope(t *testing.T) {
	e, _ := wireHookSetup(t)
	e.reconfigure(turnJSON{"hooks": turnJSON{"on_request": turnJSON{"set": turnJSON{"parallel_tool_calls": true, "temperature": 0.2, "reasoning_effort": "low"}}, "on_stream_event": turnJSON{"id": "request"}}})
	e.override.Store(nil)
	a := e.send(bodyFor("embeddings", "e1", "wire", false))
	if a.status != 200 {
		t.Fatal(a.status)
	}
	up := e.up.Last.Load().(string)
	turnAbsent(t, up, "temperature", "parallel_tool_calls", "reasoning_effort")
	path, b := bodyFor("responses", "r1", "wire", false)
	b["store"] = true
	a = e.send(path, b)
	if a.status != 200 {
		t.Fatal("nonstream response rejected by stream hook", a.status)
	}
	var got turnJSON
	if json.Unmarshal([]byte(e.up.Last.Load().(string)), &got) != nil || at(got, "reasoning")["effort"] != "low" || got["reasoning_effort"] != nil {
		t.Fatal("wrong request protocol")
	}
	b["stream"] = true
	if a = e.send(path, b); a.status != 400 {
		t.Error("stateful stream unexpectedly supports aliases")
	}
}

func wireEventGate(names ...string) turnJSON {
	h := wireHookDefaults()
	h["on_stream_event"] = turnJSON{"allow_events": names, "strip_framing": true}
	return h
}

func TestWireHooksDeniedFirstEvent(t *testing.T) {
	for _, route := range []string{"r1", "c1"} {
		t.Run(route, func(t *testing.T) {
			e, _ := wireHookSetup(t)
			e.override.Store(nil)
			e.reconfigure(turnJSON{"hooks": wireEventGate("response.output_text.done")})
			a := e.send(bodyFor("responses", route, "wire", true))
			checkWireHookJSON(t, a, 529, "custom retry", "overloaded_error")
			if e.exportEvent(a.hdr.Get("X-Request-Id")) != nil {
				t.Fatal("charged for first event rejection")
			}
		})
	}
}

func TestWireHooksDeniedAfterContent(t *testing.T) {
	e, _ := wireHookSetup(t)
	e.reconfigure(turnJSON{"hooks": wireEventGate("response.created", "response.output_item.added", "response.content_part.added", "response.output_text.delta")})
	var calls atomic.Int32
	up := http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		calls.Add(1)
		midStream(w, true, "eof", "")
		io.WriteString(w, sseEvent("response.function_call_arguments.delta", turnJSON{"type": "response.function_call_arguments.delta", "item_id": "fc_not_forwarded", "output_index": 1, "delta": "not_forwarded"}))
	})
	e.override.Store(&up)
	a := e.send(bodyFor("responses", "r2", "wire", true))
	checkWireHookCut(t, a)
	turnAbsent(t, a.body, "not_forwarded", "response.completed", "[DONE]")
	if calls.Load() != 1 || e.exportEvent(a.hdr.Get("X-Request-Id")) != nil {
		t.Fatal("replayed or charged for blocked content")
	}
}

func TestWireHooksProjectionReview(t *testing.T) {
	for _, mode := range []string{"postpaid", "reserved"} {
		t.Run(mode, func(t *testing.T) {
			e := pricedPolicy(t, mode)
			e.override.Store(nil)
			e.config["hooks"] = wireEventGate("response.created", "response.in_progress", "response.output_item.added", "response.content_part.added", "response.output_text.delta")
			if err := e.reload(t); err != nil {
				t.Fatal(err)
			}
			b := turnJSON{"model": "cheap", "input": "Calculate", "stream": true}
			r := e.do("POST", "/v1/responses", b, map[string]string{"Authorization": "Bearer " + e.token})
			if r.Status != 200 || !strings.Contains(r.Raw, "Hello") || strings.Count(r.Raw, "custom retry") != 1 || strings.Contains(r.Raw, "response.completed") {
				t.Fatalf("expected incomplete response: %d %s", r.Status, r.Raw)
			}
			var state, snapshot string
			if err := e.st.DB.QueryRow(`select s.state,l.pricing from settlements s join ledger l using(request_id) where request_id=$1`, r.Header.Get("X-Request-Id")).Scan(&state, &snapshot); err != nil || state != "review" || !strings.Contains(snapshot, "projection_rejected") {
				t.Fatalf("expected review, got %s: %v", state, err)
			}
			e.wallet.mu.Lock()
			defer e.wallet.mu.Unlock()
			if len(e.wallet.commits) != 0 {
				t.Fatal("billed incomplete delivery")
			}
		})
	}
}
