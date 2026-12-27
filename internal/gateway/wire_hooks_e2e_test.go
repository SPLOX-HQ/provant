package gateway_test

import (
	"encoding/json"
	"fmt"
	"io"
	"net/http"
	"strings"
	"sync/atomic"
	"testing"
)

func wireHookRule(status int, message, typ string, match ...int) map[string]any {
	when := map[string]any{"origin": "provider"}
	if len(match) != 0 {
		when["status"] = match
	}
	return map[string]any{"when": when, "respond": map[string]any{
		"status": status,
		"body":   map[string]any{"error": map[string]any{"message": message, "type": typ, "code": status}},
	}}
}

func wireHookDefaults() map[string]any {
	return map[string]any{"on_error": []any{
		wireHookRule(400, "custom reject", "invalid_request_error", 400, 413, 422),
		wireHookRule(529, "custom retry", "overloaded_error"),
	}}
}

func wireHookSetup(t *testing.T) (*env, *failer) {
	t.Helper()
	e, f := errorsSetup(t)
	e.mustAdmin("POST", "/v1/admin/users", map[string]any{"id": "wire", "plan": "pro"}, 201)
	return e, f
}

// The body is the configured JSON, including the numeric code, not a second
// pass through the gateway's usual error envelope.
func checkWireHookJSON(t *testing.T, a answer, status int, message, typ string) {
	t.Helper()
	var got map[string]any
	want := map[string]any{"error": map[string]any{"message": message, "type": typ, "code": status}}
	if a.status != status || !strings.HasPrefix(a.hdr.Get("Content-Type"), "application/json") ||
		json.Unmarshal([]byte(a.body), &got) != nil || !jsonEqual(got, want) {
		t.Fatalf("want HTTP %d JSON %v, got %d %q: %s", status, want, a.status, a.hdr.Get("Content-Type"), a.body)
	}
}

func TestWireHooksProviderHTTP(t *testing.T) {
	e, f := wireHookSetup(t)
	e.reconfigure(map[string]any{"hooks": wireHookDefaults()})
	for _, ep := range []string{"chat", "responses"} {
		for _, stream := range []bool{false, true} {
			for _, status := range []int{400, 413, 422, 429, 503} {
				t.Run(fmt.Sprintf("%s/stream=%t/%d", ep, stream, status), func(t *testing.T) {
					e.clock.Add(61) // clear any preceding Retry-After
					f.mode.Store(fmt.Sprintf("status:%d", status))
					a := e.send(bodyFor(ep, routeOf(ep, "1"), "wire", stream))
					if n := f.calls.Swap(0); n != 1 {
						t.Fatalf("expected one upstream attempt, got %d", n)
					}
					f.clean(t, ep, a.status, a.hdr, a.body)
					switch status {
					case 400, 413, 422:
						checkWireHookJSON(t, a, 400, "custom reject", "invalid_request_error")
					default:
						checkWireHookJSON(t, a, 529, "custom retry", "overloaded_error")
					}
				})
			}
		}
	}
}

func TestWireHooksRouteOverride(t *testing.T) {
	e, f := wireHookSetup(t)
	// Match only the actual upstream 413, not a 400 or 5xx the core may
	// have selected for the client. Both global rules also match this error.
	hooks := wireHookDefaults()
	hooks["routes"] = map[string]any{"c1": map[string]any{"on_error": []any{
		wireHookRule(451, "custom route", "invalid_request_error", 413),
	}}}
	e.reconfigure(map[string]any{"hooks": hooks})
	f.mode.Store("status:413")
	checkWireHookJSON(t, e.send(bodyFor("chat", "c1", "wire", false)), 451, "custom route", "invalid_request_error")
	checkWireHookJSON(t, e.send(bodyFor("responses", "r1", "wire", false)), 400, "custom reject", "invalid_request_error")
}

func TestWireHooksInBand(t *testing.T) {
	e, f := wireHookSetup(t)
	// No catch-all: the hook must see the embedded 429, not the HTTP 200.
	e.reconfigure(map[string]any{"hooks": map[string]any{"on_error": []any{
		wireHookRule(529, "custom retry", "overloaded_error", 429),
	}}})
	for _, ep := range []string{"chat", "responses"} {
		for _, phase := range []string{"whole", "before", "after"} {
			t.Run(ep+"/"+phase, func(t *testing.T) {
				var attempts atomic.Int32
				h := http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
					attempts.Add(1)
					bad := map[string]any{"code": 429, "message": "private upstream message", "metadata": map[string]any{"raw": "private detail"}}
					if phase == "whole" {
						w.Header().Set("Content-Type", "application/json")
						body := map[string]any{"error": bad}
						if ep == "responses" {
							body["id"], body["object"], body["status"] = "r", "response", "failed"
						}
						json.NewEncoder(w).Encode(body)
						return
					}
					if phase == "after" {
						midStream(w, ep == "responses", "eof", "") // only the prefix through Hello
					} else {
						w.Header().Set("Content-Type", "text/event-stream")
						io.WriteString(w, ": processing\n\n")
						w.(http.Flusher).Flush()
					}
					if ep == "responses" {
						bad["type"] = "error"
						io.WriteString(w, sseEvent("error", bad))
					} else {
						io.WriteString(w, sseData(map[string]any{"error": bad})+"data: [DONE]\n\n")
					}
				})
				e.override.Store(&h)
				// After visible content a second target is available, but must never run.
				route := routeOf(ep, "1")
				if phase == "after" {
					route = routeOf(ep, "2")
				}
				a := e.send(bodyFor(ep, route, "wire", phase != "whole"))
				if n := attempts.Load(); n != 1 {
					t.Fatalf("got %d upstream attempts, want one", n)
				}
				f.clean(t, ep, a.status, a.hdr, a.body)
				turnAbsent(t, a.body, "private upstream message", "private detail", "stream_interrupted")
				row := e.exportEvent(a.hdr.Get("X-Request-Id"))
				if phase != "after" {
					checkWireHookJSON(t, a, 529, "custom retry", "overloaded_error")
					if row != nil {
						t.Fatal("charged for an error before content")
					}
					return
				}
				checkWireHookCut(t, a)
				if row["stream_end"] != "cut" {
					t.Fatalf("interrupted stream not recorded as cut: %v", row)
				}
			})
		}
	}
}

// What stands where an answer has its items may be the provider's error. An answer of another shape
// than the protocol's is a failure, and the parts of an item of any type are the view's.
func TestWireHooksShape(t *testing.T) {
	e, _ := wireHookSetup(t)
	hooks := wireHookDefaults()
	hooks["on_response"] = turnJSON{"allow_items": []string{"type"}, "allow_parts": []string{"text"}}
	e.reconfigure(turnJSON{"hooks": hooks})
	bad := turnJSON{"code": "InvalidParameter", "message": "private upstream message"}
	part := turnJSON{"type": "output_text", "text": "Hello", "error": bad}
	said := turnJSON{"type": "message", "error": bad, "content": []any{part}}
	for name, c := range map[string]struct {
		output any
		shown  bool
	}{
		"object":          {bad, false},
		"text":            {"private upstream message", false},
		"text for item":   {[]any{"private upstream message"}, false},
		"list for item":   {[]any{[]any{bad}}, false},
		"object for part": {[]any{turnJSON{"type": "message", "content": bad}}, false},
		"text for part":   {[]any{turnJSON{"type": "message", "content": []any{"private upstream message"}}}, false},
		"message":         {[]any{said}, true},
		"unknown type":    {[]any{said, turnJSON{"type": "new", "error": bad, "content": []any{part}}}, true},
		"no type":         {[]any{said, turnJSON{"content": []any{part}}}, true},
	} {
		t.Run(name, func(t *testing.T) {
			done := turnJSON{"id": "r", "object": "response", "status": "completed", "output": c.output,
				"usage": turnJSON{"input_tokens": 1, "output_tokens": 1, "total_tokens": 2}}
			stream := false
			h := http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
				if stream {
					midStream(w, true, "eof", "") // only the prefix through Hello
					io.WriteString(w, sseEvent("response.completed", turnJSON{"type": "response.completed", "response": done}))
					return
				}
				w.Header().Set("Content-Type", "application/json")
				json.NewEncoder(w).Encode(done)
			})
			e.override.Store(&h)
			whole := e.send(bodyFor("responses", "r1", "wire", false))
			stream = true
			cut := e.send(bodyFor("responses", "r1", "wire", true))
			turnAbsent(t, whole.body+cut.body, "private upstream message", "InvalidParameter")
			if c.shown {
				if whole.status != 200 || !strings.Contains(whole.body, "Hello") || !cut.terminal {
					t.Fatalf("an answer was not shown: %d %s\n%s", whole.status, whole.body, cut.body)
				}
				return
			}
			checkWireHookJSON(t, whole, 529, "custom retry", "overloaded_error")
			checkWireHookCut(t, cut)
		})
	}
}

// Beside the content a client reads numbers, truth values, words of the protocol and its own request.
func TestWireHooksValues(t *testing.T) {
	e, _ := wireHookSetup(t)
	e.reconfigure(turnJSON{"hooks": wireHookDefaults()})
	bad := turnJSON{"code": "x", "message": "private upstream message"}
	part := turnJSON{"type": "private upstream message", "text": "Hello", "annotations": []any{}}
	done := turnJSON{"id": "r", "object": "private upstream message", "status": "private upstream message", "created_at": 7, "store": bad,
		"tools": []any{bad}, "tool_choice": bad, "text": bad, "truncation": "disabled", "parallel_tool_calls": true, "temperature": 0.5,
		"incomplete_details": turnJSON{"reason": "max_output_tokens", "error": bad},
		"output":             []any{turnJSON{"id": "m", "type": "message", "role": bad, "status": "completed", "phase": "final_answer", "content": []any{part}}},
		"usage": turnJSON{"input_tokens": 1, "output_tokens": 1, "total_tokens": 2, "private upstream message": 1,
			"input_tokens_details": turnJSON{"cached_tokens": 1, "error": bad}, "output_tokens_details": "private upstream message"}}
	stream := false
	h := http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		if stream {
			midStream(w, true, "eof", "") // only the prefix through Hello
			io.WriteString(w, sseEvent("response.completed", turnJSON{"type": "response.completed", "response": done}))
			return
		}
		w.Header().Set("Content-Type", "application/json")
		json.NewEncoder(w).Encode(done)
	})
	e.override.Store(&h)
	tools := []any{turnJSON{"type": "function", "name": "add", "description": "Adds.", "parameters": turnJSON{"type": "object"}}}
	want := turnJSON{"object": nil, "status": nil, "created_at": 7, "store": nil, "truncation": "disabled", "parallel_tool_calls": true,
		"temperature": 0.5, "tools": tools, "tool_choice": "required", "text": turnJSON{"format": turnJSON{"type": "text"}},
		"incomplete_details": turnJSON{"reason": "max_output_tokens", "error": nil},
		"output": []any{turnJSON{"id": "m", "type": "message", "role": nil, "status": "completed", "phase": "final_answer",
			"content": []any{turnJSON{"type": nil, "text": "Hello", "annotations": []any{}}}}},
		"usage": turnJSON{"input_tokens": 1, "output_tokens": 1, "total_tokens": 2,
			"input_tokens_details": turnJSON{"cached_tokens": 1, "error": nil}, "output_tokens_details": nil}}
	for _, stream = range []bool{false, true} {
		path, body := bodyFor("responses", "r1", "wire", stream)
		body["tools"], body["tool_choice"] = tools, "required"
		a := e.send(path, body)
		turnAbsent(t, a.body, "private upstream message")
		got := turnJSON{}
		text := a.body
		if stream {
			_, text, _ = strings.Cut(a.body, "event: response.completed\ndata: ")
			var ev struct{ Response json.RawMessage }
			if err := json.Unmarshal([]byte(strings.TrimSpace(text)), &ev); err != nil {
				t.Fatalf("no closing event: %v: %s", err, a.body)
			}
			text = string(ev.Response)
		}
		if err := json.Unmarshal([]byte(text), &got); err != nil {
			t.Fatal(err, a.body)
		}
		for k, v := range want {
			if !jsonEqual(got[k], v) {
				t.Errorf("stream=%t %s: got %v, want %v", stream, k, got[k], v)
			}
		}
	}
}

func checkWireHookCut(t *testing.T, a answer) {
	t.Helper()
	if a.status != 200 || !strings.HasPrefix(a.hdr.Get("Content-Type"), "text/event-stream") || a.terminal {
		t.Fatalf("expected interrupted HTTP 200 stream, got %d: %s", a.status, a.body)
	}
	// send retains only the last error. Check every data frame so a second
	// error, a terminal marker or any other data after the error cannot hide.
	visible, failed := false, false
	for line := range strings.SplitSeq(a.body, "\n") {
		data, ok := strings.CutPrefix(line, "data:")
		if !ok {
			continue
		}
		var ev map[string]any
		if failed || json.Unmarshal([]byte(data), &ev) != nil || ev["type"] == "response.completed" {
			t.Fatalf("unexpected stream data: %s", a.body)
		}
		er, _ := ev["error"].(map[string]any)
		if er == nil && ev["type"] == "error" {
			er = ev // Responses can carry the error fields directly.
		}
		if er != nil {
			var wantCode any = float64(529)
			if ev["type"] == "error" {
				wantCode = "529" // typed Responses error, not the HTTP envelope
				if _, ok := ev["sequence_number"].(float64); !ok {
					t.Fatal("missing error sequence")
				}
			}
			if !visible || er["message"] != "custom retry" || er["code"] != wantCode {
				t.Fatalf("expected content followed by the configured error: %s", a.body)
			}
			failed = true
		} else if strings.Contains(data, "Hello") {
			visible = true
		}
	}
	if !failed {
		t.Fatalf("missing error event: %s", a.body)
	}
}

func TestWireHooksFallbackAndHealth(t *testing.T) {
	e, _ := wireHookSetup(t)
	e.edit(func(file, cfg map[string]any) {
		file["hooks"] = wireHookDefaults()
		// Only the upstream 429 permits fallback, not the hook's 529.
		at(cfg, "routes", "c2")["on"] = []string{"rate_limited"}
	})
	var primary, backup atomic.Int64
	h := http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		if !strings.HasPrefix(r.URL.Path, vxPath) {
			backup.Add(1)
			e.up.ServeHTTP(w, r)
			return
		}
		primary.Add(1)
		w.Header().Set("Content-Type", "application/json")
		w.Header().Set("Retry-After", "7")
		w.WriteHeader(429)
		io.WriteString(w, `{"error":{"message":"private rate limit"}}`)
	})
	e.override.Store(&h)
	// The first failure still puts the primary at rest for the next request.
	for _, step := range []struct {
		advance, wantPrimary int64
		stream               bool
	}{{0, 1, false}, {1, 0, true}, {7, 1, true}} {
		e.clock.Add(step.advance)
		a := e.send(bodyFor("chat", "c2", "wire", step.stream))
		p, b := primary.Swap(0), backup.Swap(0)
		if p != step.wantPrimary || b != 1 || a.status != 200 || a.terminal != step.stream || a.errEvent != nil || !strings.Contains(a.body, "Hello") {
			t.Fatalf("clock +%d: primary=%d backup=%d, HTTP %d: %s", step.advance, p, b, a.status, a.body)
		}
		turnAbsent(t, a.body, "private rate limit", "custom retry")
	}
}

func TestWireHooksLocalErrors(t *testing.T) {
	e, f := wireHookSetup(t)
	f.mode.Store("status:503")
	path, body := bodyFor("chat", "c1", "wire", false)
	invalid := map[string]any{"model": "c1", "user": "wire", "messages": "not a list"}
	unauth := e.do("POST", path, body, nil)
	bad := e.send(path, invalid)
	e.reconfigure(map[string]any{"hooks": wireHookDefaults()})
	if r := e.do("POST", path, body, nil); r.Status != 401 || errCode(r) != "invalid_api_key" || r.Raw != unauth.Raw {
		t.Fatalf("authentication changed: %d %s", r.Status, r.Raw)
	}
	a := e.send(path, invalid)
	if a.status != 400 || a.body != bad.body || shaped(t, "invalid request", []byte(a.body))["type"] != "invalid_request_error" {
		t.Fatalf("invalid request changed: %d %s", a.status, a.body)
	}
	if f.calls.Load() != 0 {
		t.Fatal("local refusal reached the provider")
	}
}

func TestWireHooksUnmatched(t *testing.T) {
	e, f := wireHookSetup(t)
	f.mode.Store("status:429")
	path, body := bodyFor("chat", "c1", "wire", true)
	before := e.send(path, body)
	e.clock.Add(10)
	e.reconfigure(map[string]any{"hooks": map[string]any{"on_error": []any{
		wireHookRule(400, "custom reject", "invalid_request_error", 400, 413, 422),
	}}})
	a := e.send(path, body)
	f.clean(t, "unmatched", a.status, a.hdr, a.body)
	if before.status != 429 || a.status != before.status || a.body != before.body || a.hdr.Get("Retry-After") != "7" || f.calls.Load() != 2 {
		t.Fatalf("unmatched rule changed provider error: before %d %s, after %d %s", before.status, before.body, a.status, a.body)
	}
}

func TestWireHooksPostpaidRefusal(t *testing.T) {
	e := pricedPolicy(t, "postpaid")
	e.config["hooks"] = wireHookDefaults()
	if err := e.reload(t); err != nil {
		t.Fatal(err)
	}
	e.wallet.mu.Lock()
	e.wallet.authStatus = 402
	e.wallet.mu.Unlock()
	r := e.request("denied")
	if r.Status != 402 || errCode(r) != "insufficient_quota" {
		t.Fatalf("authorization refusal changed: %d %s", r.Status, r.Raw)
	}
	e.wallet.mu.Lock()
	defer e.wallet.mu.Unlock()
	if e.wallet.calls != 1 || e.providerCalls.Load() != 0 || e.wallet.attempts != 0 {
		t.Fatalf("authorize=%d provider=%d commit=%d", e.wallet.calls, e.providerCalls.Load(), e.wallet.attempts)
	}
}
