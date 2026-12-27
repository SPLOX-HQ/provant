package gateway_test

import (
	"bufio"
	"bytes"
	"encoding/json"
	"fmt"
	"io"
	"log"
	"log/slog"
	"net/http"
	"net/http/httptest"
	"regexp"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"
	"testing"
	"time"
)

// What a client sees when a provider, the network or the database fails.

// vxPath is the path prefix of the failing providers of testdata/errors.json (vxoai, vxresp): their
// URL carries a Vertex-style project id, which no answer may name.
const vxPath = "/v1/projects/proj-e2e-4711"

// failer is what the failing targets (x-small, resp-x, embed-x) answer; the y targets (y-small,
// resp-y, embed-y) and the mock* providers answer as the mock does.
type failer struct {
	e     *env
	mode  atomic.Value // string
	leak  string       // a provider error message naming secrets, URLs, an address and a project
	calls atomic.Int64
}

func errorsSetup(t *testing.T) (*env, *failer) {
	t.Helper()
	e := setupWith(t, "testdata/errors.json")
	f := &failer{e: e}
	f.mode.Store("ok")
	upHost := strings.TrimPrefix(e.upURL, "http://")
	f.leak = "quota exceeded for key mock-provider-key (app sk-app-e2e, admin " + adminToken + ", hook e2e-hook-secret) at " +
		e.upURL + vxPath + "/chat; status https://status.provider.example/incident from 10.20.30.40:8443 via " + upHost +
		" project proj-e2e-4711"
	h := http.HandlerFunc(f.serve)
	e.override.Store(&h)
	t.Cleanup(func() { e.override.Store(nil) })
	return e, f
}

func (f *failer) serve(w http.ResponseWriter, r *http.Request) {
	e := f.e
	if !strings.HasPrefix(r.URL.Path, vxPath) {
		e.up.ServeHTTP(w, r)
		return
	}
	body, _ := io.ReadAll(r.Body)
	var req map[string]any
	json.Unmarshal(body, &req)
	model, _ := req["model"].(string)
	stream := req["stream"] == true
	r.URL.Path = "/v1" + strings.TrimPrefix(r.URL.Path, vxPath)
	r.Body = io.NopCloser(bytes.NewReader(body))
	mode := f.mode.Load().(string)
	isY := strings.HasSuffix(model, "-y") || strings.HasPrefix(model, "y-")
	if mode == "both429" {
		// every target 429: the x targets with Retry-After 7, the y targets 4
		mode = "status:429"
		if isY {
			mode = "status:429four"
		}
	} else if isY || mode == "ok" {
		e.up.ServeHTTP(w, r)
		return
	}
	f.calls.Add(1)
	errJSON := func(st int, msg string) {
		ty := "invalid_request_error"
		if st >= 500 {
			ty = "server_error"
		}
		b, _ := json.Marshal(map[string]any{"error": map[string]any{"message": msg, "type": ty, "code": "provider_code"}})
		w.Header().Set("content-type", "application/json")
		w.WriteHeader(st)
		w.Write(b)
	}
	switch {
	case strings.HasPrefix(mode, "status:"):
		m := statusRe.FindStringSubmatch(mode)
		st, _ := strconv.Atoi(m[1])
		if st == 429 {
			ra := map[string]string{"": "7", "four": "4", "frac": "2.5", "bad": "soon", "zero": "0", "huge": "3600",
				"date": time.Unix(e.clock.Load()+9, 0).UTC().Format(http.TimeFormat),
				"past": time.Unix(e.clock.Load()-100, 0).UTC().Format(http.TimeFormat)}[m[2]]
			if m[2] != "none" {
				w.Header().Set("Retry-After", ra)
			}
		}
		msg := f.leak
		if st == 429 {
			msg = strings.Replace(msg, "quota exceeded", "too many requests", 1) // a rate limit, not a quota
		}
		errJSON(st, msg)
	case strings.HasPrefix(mode, "says:"):
		errJSON(400, strings.TrimPrefix(mode, "says:"))
	case strings.HasPrefix(mode, "event:"): // the same error as the one event of a stream
		b, _ := json.Marshal(map[string]any{"error": map[string]any{
			"message": strings.TrimPrefix(mode, "event:"), "type": "invalid_request_error", "code": "provider_code"}})
		w.Header().Set("content-type", "text/event-stream;charset=utf-8")
		w.WriteHeader(400)
		fmt.Fprintf(w, "data: %s\n\n", b)
	case mode == "dump":
		errJSON(500, `pq: relation "balances" does not exist (SQLSTATE 42P01) map[a:1] dial tcp 10.0.0.1:5432: connection refused`)
	case mode == "html":
		w.Header().Set("content-type", "text/html")
		w.WriteHeader(502)
		io.WriteString(w, "<html>bad gateway at https://lb.provider.example/x 10.9.8.7:443 mock-provider-key</html>")
	case mode == "reset":
		// A 200 whose body is cut off: the connection closes before Content-Length bytes.
		hj, _ := w.(http.Hijacker)
		conn, buf, err := hj.Hijack()
		if err != nil {
			return
		}
		ct, part := "application/json", `{"id":"chatcmpl-1","object":"chat.co`
		if stream {
			ct, part = "text/event-stream", `data: {"id":"chatcmpl-1","object":"chat.co`
		}
		fmt.Fprintf(buf, "HTTP/1.1 200 OK\r\nContent-Type: %s\r\nContent-Length: 5000\r\n\r\n%s", ct, part)
		buf.Flush()
		conn.Close()
	case mode == "malformed":
		w.WriteHeader(200)
		if stream {
			w.Header().Set("content-type", "text/event-stream")
			io.WriteString(w, "data: {not json at all 10.20.30.40:8443\n\ndata: [DONE]\n\n")
			return
		}
		io.WriteString(w, "<html>oops at 10.20.30.40:8443 mock-provider-key</html>")
	case mode == "errorobj":
		// A Responses 200 that carries the provider's error.
		if stream {
			w.Header().Set("content-type", "text/event-stream")
			b, _ := json.Marshal(map[string]any{"type": "error", "code": "server_error", "message": f.leak})
			fmt.Fprintf(w, "event: error\ndata: %s\n\n", b)
			return
		}
		b, _ := json.Marshal(map[string]any{"id": "resp_1", "object": "response", "status": "failed",
			"error": map[string]any{"code": "server_error", "message": f.leak}})
		w.Header().Set("content-type", "application/json")
		w.Write(b)
	case mode == "slow":
		select {
		case <-r.Context().Done():
		case <-time.After(5 * time.Second):
		}
	case strings.HasPrefix(mode, "exp:"):
		expAnswer(e, w, r, strings.TrimPrefix(mode, "exp:"), false)
	case strings.HasPrefix(mode, "expusage:"):
		expAnswer(e, w, r, strings.TrimPrefix(mode, "expusage:"), true)
	case mode == "nousage":
		// The mock's answer without its usage member.
		rec := httptest.NewRecorder()
		e.up.ServeHTTP(rec, r)
		var a map[string]any
		if json.Unmarshal(rec.Body.Bytes(), &a) != nil {
			panic("nousage: the mock's answer is not JSON")
		}
		delete(a, "usage")
		w.Header().Set("content-type", "application/json")
		w.WriteHeader(rec.Code)
		json.NewEncoder(w).Encode(a)
	case strings.HasPrefix(mode, "usage:"):
		// The mock's answer with its usage counts replaced by the text after "usage:".
		v := strings.TrimPrefix(mode, "usage:")
		rec := httptest.NewRecorder()
		e.up.ServeHTTP(rec, r)
		out := usageRe.ReplaceAllString(rec.Body.String(), `"${1}":`+v)
		for k, vs := range rec.Header() {
			if k != "Content-Length" {
				w.Header()[k] = vs
			}
		}
		w.WriteHeader(rec.Code)
		io.WriteString(w, out)
	case strings.HasPrefix(mode, "big:"):
		// A 200 of n MiB (a JSON answer padded in a string member).
		var n int
		fmt.Sscan(strings.TrimPrefix(mode, "big:"), &n)
		w.Header().Set("content-type", "application/json")
		io.WriteString(w, `{"id":"chatcmpl-big","object":"chat.completion","pad":"`)
		chunk := bytes.Repeat([]byte("x"), 1<<20)
		for i := 0; i < n; i++ {
			if _, err := w.Write(chunk); err != nil {
				return
			}
		}
		io.WriteString(w, `"}`)
	case strings.HasPrefix(mode, "mid:"):
		midStream(w, strings.HasSuffix(r.URL.Path, "/responses"), strings.TrimPrefix(mode, "mid:"), f.leak)
	default:
		panic("failer mode " + mode)
	}
}

// midStream is a provider's stream that sends the text "Hello" and then ends as how says, without
// its closing event: "eof" (the answer just ends), "reset" (the connection breaks), "error" (an error
// event with the message msg), "failed" (response.failed; an error event on Chat Completions).
func midStream(w http.ResponseWriter, responses bool, how, msg string) {
	w.Header().Set("content-type", "text/event-stream")
	event := func(v map[string]any) {
		b, _ := json.Marshal(v)
		if responses {
			fmt.Fprintf(w, "event: %s\n", v["type"])
		}
		fmt.Fprintf(w, "data: %s\n\n", b)
		w.(http.Flusher).Flush()
	}
	bad := map[string]any{"code": "server_error", "message": msg}
	if responses {
		item := map[string]any{"id": "m", "type": "message", "role": "assistant", "status": "in_progress", "content": []any{}}
		event(map[string]any{"type": "response.created", "response": map[string]any{"id": "r", "object": "response", "status": "in_progress", "output": []any{}}})
		event(map[string]any{"type": "response.output_item.added", "output_index": 0, "item": item})
		event(map[string]any{"type": "response.content_part.added", "item_id": "m", "output_index": 0, "content_index": 0,
			"part": map[string]any{"type": "output_text", "text": "", "annotations": []any{}}})
		event(map[string]any{"type": "response.output_text.delta", "item_id": "m", "output_index": 0, "content_index": 0, "delta": "Hello"})
	} else {
		event(map[string]any{"id": "c", "object": "chat.completion.chunk", "choices": []any{map[string]any{"index": 0,
			"delta": map[string]any{"role": "assistant", "content": "Hello"}}}})
	}
	switch {
	case how == "reset":
		conn, _, err := w.(http.Hijacker).Hijack()
		if err == nil {
			conn.Close()
		}
	case how == "failed" && responses:
		event(map[string]any{"type": "response.failed", "response": map[string]any{"id": "r", "status": "failed", "error": bad}})
	case how == "error" && responses:
		event(map[string]any{"type": "error", "code": "server_error", "message": msg, "param": nil})
	case how != "eof":
		event(map[string]any{"error": bad})
	}
}

var statusRe = regexp.MustCompile(`^status:(\d+)(\w*)$`)

var usageRe = regexp.MustCompile(`"(prompt_tokens|completion_tokens|input_tokens|output_tokens|total_tokens)":\s*\d+`)

// leaks are the texts no client-visible answer may carry: every configured secret, the provider
// URLs and addresses, the project id, database and Go internals.
func (f *failer) leaks() []string {
	upHost := strings.TrimPrefix(f.e.upURL, "http://")
	return []string{"mock-provider-key", "sk-app-e2e", adminToken, "e2e-state-secret", "e2e-hook-secret",
		f.e.upURL, upHost, "proj-e2e-4711", "status.provider.example", "lb.provider.example", "10.20.30.40", "10.9.8.7", "10.0.0.1",
		"127.0.0.1", "map[", "pq:", "SQLSTATE", "sql:", "dial tcp", "connection refused", "unexpected EOF", "context deadline",
		"sqlite", "SQLITE", "goroutine "}
}

// clean fails t when the answer (status line, headers, body) names a leak.
func (f *failer) clean(t *testing.T, what string, status int, hdr http.Header, body string) {
	t.Helper()
	var all strings.Builder
	all.WriteString(body)
	for k, vs := range hdr {
		all.WriteString("\n" + k + ": " + strings.Join(vs, ","))
	}
	for _, l := range f.leaks() {
		if strings.Contains(all.String(), l) {
			t.Fatalf("%s: the answer (%d) names %q:\n%s", what, status, l, all.String())
		}
	}
}

var errorTypes = map[string]bool{"invalid_request_error": true, "authentication_error": true, "permission_error": true,
	"not_found_error": true, "rate_limit_error": true, "server_error": true}

// shaped fails t unless b is OpenAI's error shape: {error:{message,type,param,code}}, every key
// present, type one of the six, param null or a string, provant (when present) an object. It answers
// the error object.
func shaped(t *testing.T, what string, b []byte) map[string]any {
	t.Helper()
	var m map[string]any
	if err := json.Unmarshal(b, &m); err != nil {
		t.Fatalf("%s: error body is not JSON: %s", what, b)
	}
	er, ok := m["error"].(map[string]any)
	if !ok {
		t.Fatalf("%s: no error object: %s", what, b)
	}
	for _, k := range []string{"message", "type", "param", "code"} {
		if _, ok := er[k]; !ok {
			t.Fatalf("%s: error without %q: %s", what, k, b)
		}
	}
	if msg, _ := er["message"].(string); msg == "" {
		t.Fatalf("%s: empty message: %s", what, b)
	}
	if ty, _ := er["type"].(string); !errorTypes[ty] {
		t.Fatalf("%s: type %v is not one of OpenAI's: %s", what, er["type"], b)
	}
	switch er["param"].(type) {
	case nil, string:
	default:
		t.Fatalf("%s: param %v: %s", what, er["param"], b)
	}
	if sp, ok := er["provant"]; ok {
		if _, ok := sp.(map[string]any); !ok {
			t.Fatalf("%s: provant is not an object: %s", what, b)
		}
	}
	return er
}

// answer is one client answer: status, headers, body, and for a stream its error event (the data of
// an event carrying "error") and whether it ended with its terminal event.
type answer struct {
	status   int
	hdr      http.Header
	body     string
	errEvent []byte
	terminal bool
}

// send posts body to path as the app key (a stream when body says so) and reads the whole answer.
func (e *env) send(path string, body map[string]any) answer {
	e.t.Helper()
	b, _ := json.Marshal(body)
	req, _ := http.NewRequest("POST", e.gw.URL+path, bytes.NewReader(b))
	req.Header.Set("Authorization", "Bearer "+appKey)
	req.Header.Set("content-type", "application/json")
	r, err := http.DefaultClient.Do(req)
	if err != nil {
		e.t.Fatalf("%s: %v", path, err)
	}
	defer r.Body.Close()
	raw, _ := io.ReadAll(r.Body)
	a := answer{status: r.StatusCode, hdr: r.Header, body: string(raw)}
	if strings.HasPrefix(r.Header.Get("content-type"), "text/event-stream") {
		sc := bufio.NewScanner(bytes.NewReader(raw))
		sc.Buffer(make([]byte, 1<<20), 1<<20)
		for sc.Scan() {
			l := sc.Text()
			switch {
			case l == "data: [DONE]" || l == "event: response.completed":
				a.terminal = true
			case strings.HasPrefix(l, "data: ") && strings.Contains(l, `"error"`):
				a.errEvent = []byte(strings.TrimPrefix(l, "data: "))
			}
		}
	}
	return a
}

// bodyFor is a request body for an endpoint and route.
func bodyFor(endpoint, route, user string, stream bool) (string, map[string]any) {
	switch endpoint {
	case "responses":
		b := respBody(route, "hello", map[string]any{"user": user})
		if stream {
			b["stream"] = true
		}
		return "/v1/responses", b
	case "embeddings":
		return "/v1/embeddings", map[string]any{"model": route, "input": "hello", "user": user}
	}
	b := chatBody(route, "hello", map[string]any{"user": user})
	if stream {
		b["stream"] = true
		b["stream_options"] = map[string]any{"include_usage": true}
	}
	return "/v1/chat/completions", b
}

// routeOf is the test route of an endpoint: n = 1 the failing target alone, 2 the failing target
// then a mock one, 3 the failing target then a y target (same provider), d the unreachable one.
func routeOf(endpoint string, n string) string {
	p := map[string]string{"chat": "c", "responses": "r", "embeddings": "e"}[endpoint]
	if n == "d" {
		return map[string]string{"chat": "d1", "responses": "d2", "embeddings": "d3"}[endpoint]
	}
	return p + n
}

// TestStreamBrokenAfterContent: a stream whose provider fails or breaks off after some content ends
// with one error event and no terminal event, whichever pair of formats is in play. The event is
// cleaned as an error answer is, and what was sent is charged as a cut stream.
func TestStreamBrokenAfterContent(t *testing.T) {
	e, f := errorsSetup(t)
	e.mustAdmin("POST", "/v1/admin/users", map[string]any{"id": "br", "plan": "pro"}, 201)
	for _, how := range []string{"eof", "reset", "error", "failed"} {
		f.mode.Store("mid:" + how)
		for _, ep := range []string{"chat", "responses"} {
			for _, route := range []string{"c1", "r1"} {
				what := how + " " + ep + " to " + route
				path, body := bodyFor(ep, route, "br", true)
				a := e.send(path, body)
				f.clean(t, what, a.status, a.hdr, a.body)
				if a.status != 200 || !strings.Contains(a.body, "Hello") || a.errEvent == nil || a.terminal || strings.Contains(a.body, "[DONE]") {
					t.Fatalf("%s: want the text, then an error event as the last: %d %s", what, a.status, a.body)
				}
				msg := ""
				if ep == "chat" {
					msg = shaped(t, what, a.errEvent)["message"].(string)
				} else {
					var ev struct {
						Message  string
						Response struct{ Error struct{ Message string } }
					}
					json.Unmarshal(a.errEvent, &ev)
					msg = ev.Message + ev.Response.Error.Message
				}
				if told := how == "error" || how == "failed"; msg == "" || told != strings.Contains(msg, "quota exceeded for key [redacted]") {
					t.Fatalf("%s: message %q", what, msg)
				}
				if row := e.capRowOf(a.hdr.Get("X-Request-Id")); row.end != "cut" || row.out < 1 {
					t.Fatalf("%s: ledger row %+v; want stream_end cut and at least 1 output token", what, row)
				}
			}
		}
	}
}

func TestErrorHygiene(t *testing.T) {
	e, f := errorsSetup(t)
	e.mustAdmin("POST", "/v1/admin/users", map[string]any{"id": "hy", "plan": "pro"}, 201)
	// Short upstream deadlines, for the timeout class.
	e.reconfigure(map[string]any{"limits": map[string]any{"upstream_timeout_seconds": 1, "upstream_header_timeout_seconds": 1}})
	type want struct {
		status int    // 0: any 4xx/5xx
		code   string // "": any
	}
	modes := []struct {
		mode string
		// the failing target alone, non-stream and stream
		alone, aloneStream want
		fallback           bool // the route with a second target answers 200 from it
		endpoints          []string
	}{
		{"status:400", want{400, ""}, want{400, ""}, false, nil},
		{"status:401", want{0, ""}, want{0, ""}, false, nil},
		{"status:500", want{0, ""}, want{0, ""}, true, nil},
		{"status:503", want{0, ""}, want{0, ""}, true, nil},
		{"dump", want{0, ""}, want{0, ""}, true, nil},
		{"html", want{0, ""}, want{0, ""}, false, nil},
		{"reset", want{502, "upstream_reset"}, want{502, "upstream_reset"}, true, nil},
		{"malformed", want{502, "upstream_malformed"}, want{0, ""}, true, nil},
		{"errorobj", want{0, ""}, want{0, ""}, true, []string{"responses"}},
		{"slow", want{504, ""}, want{504, ""}, true, nil},
	}
	n := 0
	for _, m := range modes {
		f.mode.Store(m.mode)
		eps := m.endpoints
		if eps == nil {
			eps = []string{"chat", "responses", "embeddings"}
		}
		for _, ep := range eps {
			for _, stream := range []bool{false, true} {
				if stream && ep == "embeddings" {
					continue
				}
				what := fmt.Sprintf("%s %s stream=%v", m.mode, ep, stream)
				path, body := bodyFor(ep, routeOf(ep, "1"), "hy", stream)
				a := e.send(path, body)
				n++
				f.clean(t, what, a.status, a.hdr, a.body)
				w := m.alone
				if stream {
					w = m.aloneStream
				}
				if a.status < 400 {
					t.Fatalf("%s: %d %s", what, a.status, a.body)
				}
				er := shaped(t, what, []byte(a.body))
				if w.status != 0 && a.status != w.status {
					t.Fatalf("%s: status %d, want %d: %s", what, a.status, w.status, a.body)
				}
				if w.code != "" && er["code"] != w.code {
					t.Fatalf("%s: code %v, want %s: %s", what, er["code"], w.code, a.body)
				}
				if (m.mode == "status:400" || m.mode == "status:500") && !strings.Contains(er["message"].(string), "quota exceeded for key [redacted]") {
					t.Fatalf("%s: the provider's message is not error.message (scrubbed): %s", what, a.body)
				}
				if m.mode == "status:400" && er["type"] != "invalid_request_error" {
					t.Fatalf("%s: type %v", what, er["type"])
				}
				if a.status >= 500 && er["type"] != "server_error" {
					t.Fatalf("%s: type %v for %d", what, er["type"], a.status)
				}
				if !m.fallback {
					continue
				}
				// With a second target: the request falls back and is answered by it.
				calls := f.calls.Load()
				path, body = bodyFor(ep, routeOf(ep, "2"), "hy", stream)
				a = e.send(path, body)
				n++
				f.clean(t, what+" fallback", a.status, a.hdr, a.body)
				if a.status != 200 || f.calls.Load() != calls+1 || (stream && !a.terminal) || a.errEvent != nil {
					t.Fatalf("%s: with a second target %d (failing target called %d times) terminal=%v: %s",
						what, a.status, f.calls.Load()-calls, a.terminal, a.body)
				}
				if got := a.hdr.Get("X-Provant-Deployment"); strings.Contains(got, "-x") || strings.Contains(got, "x-") {
					t.Fatalf("%s: answered by %s", what, got)
				}
			}
		}
	}
	// An unreachable provider: 502 upstream_unreachable, a generic message.
	f.mode.Store("ok")
	for _, ep := range []string{"chat", "responses", "embeddings"} {
		for _, stream := range []bool{false, true} {
			if stream && ep == "embeddings" {
				continue
			}
			what := fmt.Sprintf("unreachable %s stream=%v", ep, stream)
			path, body := bodyFor(ep, routeOf(ep, "d"), "hy", stream)
			a := e.send(path, body)
			n++
			f.clean(t, what, a.status, a.hdr, a.body)
			er := shaped(t, what, []byte(a.body))
			if a.status != 502 || er["code"] != "upstream_unreachable" {
				t.Fatalf("%s: %d %s", what, a.status, a.body)
			}
		}
	}
	// Invalid input: the client's 400, in the same shape.
	for _, c := range []struct {
		path string
		body any
	}{
		{"/v1/chat/completions", map[string]any{"model": "c1", "messages": "not a list"}},
		{"/v1/chat/completions", map[string]any{"model": "no-such-route", "messages": []any{map[string]any{"role": "user", "content": "x"}}}},
		{"/v1/responses", map[string]any{"model": "r1", "input": 12}},
		{"/v1/embeddings", map[string]any{"model": "e1"}},
	} {
		b, _ := json.Marshal(c.body)
		req, _ := http.NewRequest("POST", e.gw.URL+c.path, bytes.NewReader(b))
		req.Header.Set("Authorization", "Bearer "+appKey)
		r, err := http.DefaultClient.Do(req)
		if err != nil {
			t.Fatal(err)
		}
		raw, _ := io.ReadAll(r.Body)
		r.Body.Close()
		n++
		what := "invalid input " + string(b)
		f.clean(t, what, r.StatusCode, r.Header, string(raw))
		shaped(t, what, raw)
		if r.StatusCode < 400 || r.StatusCode >= 500 {
			t.Fatalf("%s: %d %s", what, r.StatusCode, raw)
		}
	}
	// A database failure (the balances table renamed under a running gateway): 503
	// store_unavailable on every client endpoint, nothing of the database's text; the admin API
	// answers without it too.
	if _, err := e.st.DB.Exec(`ALTER TABLE balances RENAME TO balances_gone`); err != nil {
		t.Fatal(err)
	}
	for _, ep := range []string{"chat", "responses", "embeddings"} {
		for _, stream := range []bool{false, true} {
			if stream && ep == "embeddings" {
				continue
			}
			what := fmt.Sprintf("database failure %s stream=%v", ep, stream)
			path, body := bodyFor(ep, routeOf(ep, "2"), "hy", stream)
			a := e.send(path, body)
			n++
			f.clean(t, what, a.status, a.hdr, a.body)
			er := shaped(t, what, []byte(a.body))
			if a.status != 503 || er["code"] != "store_unavailable" {
				t.Fatalf("%s: %d %s", what, a.status, a.body)
			}
			if strings.Contains(a.body, "balances") {
				t.Fatalf("%s: names the table: %s", what, a.body)
			}
		}
	}
	for _, c := range []struct{ method, path string }{{"GET", "/v1/admin/balances/hy"}, {"POST", "/v1/admin/balances/hy/credit"}} {
		r := e.admin(c.method, c.path, map[string]any{"amount": "5"})
		n++
		f.clean(t, "admin "+c.path, r.Status, r.Header, r.Raw)
		if r.Status < 400 || strings.Contains(r.Raw, "balances") {
			t.Fatalf("admin %s during the failure: %d %s", c.path, r.Status, r.Raw)
		}
	}
	if _, err := e.st.DB.Exec(`ALTER TABLE balances_gone RENAME TO balances`); err != nil {
		t.Fatal(err)
	}
	// A NUL in an admin id: refused without the database's text.
	r := e.admin("POST", "/v1/admin/users", map[string]any{"id": "a\x00b", "plan": "pro"})
	n++
	f.clean(t, "admin NUL id", r.Status, r.Header, r.Raw)
	if r.Status != 400 || strings.Contains(r.Raw, "UTF8") || strings.Contains(r.Raw, "0x00") {
		t.Fatalf("admin NUL id: %d %s", r.Status, r.Raw)
	}
	t.Logf("PASS %d answers: every failure class through chat completions, responses and embeddings, non-stream and stream, in OpenAI's error shape; none names a secret, a provider URL or host:port, the project id, database text, a socket address or a Go map", n)
}

// metric is the value of one sample of /metrics (0 when absent).
func (e *env) metric(sample string) float64 {
	e.t.Helper()
	var v float64
	fmt.Sscan(e.metricValue(sample), &v)
	return v
}

// TestProviderMessage: the client reads why the provider refused the request, in the provider's words.
func TestProviderMessage(t *testing.T) {
	e, f := errorsSetup(t)
	e.mustAdmin("POST", "/v1/admin/users", map[string]any{"id": "pm", "plan": "pro"}, 201)
	for _, msg := range []string{
		"messages.1.content.0: Invalid `signature` in `thinking` block",
		"The `content[].thinking` in the thinking mode must be passed back to the API.",
		"Duplicate function_call_output for call_id 'functions.lookup:0'.",
		"messages.3: `tool_use` ids were found without `tool_result` blocks immediately after: call_1.",
		"Invalid schema for function 'lookup': schema must be a JSON Schema of 'type: \"object\"', got 'type: \"None\"'.",
	} {
		f.mode.Store("says:" + msg)
		for _, ep := range []string{"chat", "responses", "embeddings"} {
			for _, stream := range []bool{false, true} {
				if stream && ep == "embeddings" {
					continue
				}
				what := fmt.Sprintf("%s stream=%v", ep, stream)
				path, body := bodyFor(ep, routeOf(ep, "1"), "pm", stream)
				a := e.send(path, body)
				if er := shaped(t, what, []byte(a.body)); a.status != 400 || er["message"] != msg {
					t.Errorf("%s: %d %q, want 400 %q", what, a.status, er["message"], msg)
				}
			}
		}
	}
}

// TestUsageInvalid: usage that cannot be a token count (-1, 1.5, 1e30, 2^53) is neither trusted nor
// a reason to refuse the answer, and a whole answer with no usage member is charged the same way:
// the answer is served (200) and charged by the core's estimate, both parts named (the record's
// estimated_parts input,output, X-Provant-Charge-Estimated on a non-stream answer). It is not a
// target failure, and provant_unbilled_total does not count it. A stream with such final usage ends
// with its terminal event and is charged by estimate the same way. 2^53-1 is the provider's count
// (no estimate).
func TestUsageInvalid(t *testing.T) {
	e, f := errorsSetup(t)
	e.mustAdmin("POST", "/v1/admin/users", map[string]any{"id": "ui", "plan": "pro"}, 201)
	refused := []string{"-1", "1.5", "1e30", "9007199254740992", "none"}
	unbilled := `provant_unbilled_total{reason="charge_refused"}`
	estIn, estOut := `provant_estimated_charges_total{part="input"}`, `provant_estimated_charges_total{part="output"}`
	dep := map[string]string{"chat": "vxoai/x-small", "responses": "vxresp/resp-x", "embeddings": "vxoai/embed-x"}
	parts := func(id string) string {
		var p string
		q := `SELECT estimated_parts FROM ledger WHERE request_id = ?`
		if e.st.Dialect == "postgres" {
			q = `SELECT estimated_parts FROM ledger WHERE request_id = $1`
		}
		if err := e.st.DB.QueryRow(q, id).Scan(&p); err != nil {
			t.Fatalf("ledger row %s: %v", id, err)
		}
		return p
	}
	for _, ep := range []string{"chat", "responses", "embeddings"} {
		for _, v := range refused {
			if v == "none" {
				f.mode.Store("nousage")
			} else {
				f.mode.Store("usage:" + v)
			}
			what := fmt.Sprintf("%s usage %s", ep, v)
			rows := e.ledgerRows()
			fails := e.metric(`provant_upstream_errors_total{class="server_error",deployment="` + dep[ep] + `"}`)
			ub, in0, out0 := e.metric(unbilled), e.metric(estIn), e.metric(estOut)
			path, body := bodyFor(ep, routeOf(ep, "1"), "ui", false)
			a := e.send(path, body)
			f.clean(t, what, a.status, a.hdr, a.body)
			if a.status != 200 || a.hdr.Get("X-Provant-Charge") == "" || a.hdr.Get("X-Provant-Charge-Estimated") != "input,output" {
				t.Fatalf("%s: want 200 charged by estimate (input,output), got %d %v %s", what, a.status, a.hdr, a.body)
			}
			if got := e.ledgerRows(); got != rows+1 {
				t.Fatalf("%s: %d ledger rows written, want 1", what, got-rows)
			}
			if p := parts(a.hdr.Get("X-Request-Id")); p != "input,output" {
				t.Fatalf("%s: ledger row estimated_parts %q, want input,output", what, p)
			}
			if got := e.metric(`provant_upstream_errors_total{class="server_error",deployment="` + dep[ep] + `"}`); got != fails {
				t.Fatalf("%s: counted as a target failure (%v -> %v)", what, fails, got)
			}
			if e.metric(unbilled) != ub || e.metric(estIn) != in0+1 || e.metric(estOut) != out0+1 {
				t.Fatalf("%s: metrics: unbilled %v -> %v, estimated input %v -> %v, output %v -> %v", what, ub, e.metric(unbilled),
					in0, e.metric(estIn), out0, e.metric(estOut))
			}
		}
	}
	// Streams: the refused final usage comes after the content; the stream ends with its terminal
	// event and is charged by estimate.
	for _, ep := range []string{"chat", "responses"} {
		f.mode.Store("usage:1e30")
		before := e.metric(`provant_unbilled_total{reason="charge_failed"}`) + e.metric(unbilled)
		rows := e.ledgerRows()
		path, body := bodyFor(ep, routeOf(ep, "1"), "ui", true)
		a := e.send(path, body)
		what := ep + " stream usage 1e30"
		f.clean(t, what, a.status, a.hdr, a.body)
		if a.status != 200 || !a.terminal || a.errEvent != nil {
			t.Fatalf("%s: want the terminal event and no error event, got %d terminal=%v: %s", what, a.status, a.terminal, a.body)
		}
		if got := e.ledgerRows(); got != rows+1 {
			t.Fatalf("%s: %d ledger rows written, want 1", what, got-rows)
		}
		if p := parts(a.hdr.Get("X-Request-Id")); p != "input,output" {
			t.Fatalf("%s: ledger row estimated_parts %q, want input,output", what, p)
		}
		if got := e.metric(`provant_unbilled_total{reason="charge_failed"}`) + e.metric(unbilled); got != before {
			t.Fatalf("%s: provant_unbilled_total %v -> %v", what, before, got)
		}
	}
	// 2^53-1 is the provider's count: charged as reported, no estimate (a user each: the charge is huge).
	for _, ep := range []string{"chat", "responses", "embeddings"} {
		e.mustAdmin("POST", "/v1/admin/users", map[string]any{"id": "ui-" + ep, "plan": "pro"}, 201)
		f.mode.Store("usage:9007199254740991")
		path, body := bodyFor(ep, routeOf(ep, "1"), "ui-"+ep, false)
		if a := e.send(path, body); a.status != 200 || a.hdr.Get("X-Provant-Charge") == "" || a.hdr.Get("X-Provant-Charge-Estimated") != "" {
			t.Fatalf("%s usage 2^53-1: %d %v %s", ep, a.status, a.hdr, a.body)
		}
	}
	t.Logf("PASS refused usage (-1, 1.5, 1e30, 2^53) and no usage, on chat, responses and embeddings: answered 200 and charged by estimate (input,output: header, ledger row, %s and %s), not a target failure, not in provant_unbilled_total; streams end with their terminal event, charged by estimate; 2^53-1 charged as reported", estIn, estOut)
}

// logBuf is a log sink tests read.
type logBuf struct {
	mu sync.Mutex
	b  bytes.Buffer
}

func (l *logBuf) Write(p []byte) (int, error) {
	l.mu.Lock()
	defer l.mu.Unlock()
	return l.b.Write(p)
}

func (l *logBuf) String() string {
	l.mu.Lock()
	defer l.mu.Unlock()
	return l.b.String()
}

func (l *logBuf) Reset() {
	l.mu.Lock()
	defer l.mu.Unlock()
	l.b.Reset()
}

// logTo sends the default logger's lines to h until t ends. slog.SetDefault points the log package at h too,
// and the first logger writes through that package: without its output back, the lines of every later test
// would go to h as well.
func logTo(t *testing.T, h slog.Handler) {
	prev, out, flags := slog.Default(), log.Writer(), log.Flags()
	slog.SetDefault(slog.New(h))
	t.Cleanup(func() {
		slog.SetDefault(prev)
		log.SetOutput(out)
		log.SetFlags(flags)
	})
}

// captureLogs sends the default logger's lines (text, INFO and up) to a buffer until t ends.
func captureLogs(t *testing.T) *logBuf {
	l := &logBuf{}
	logTo(t, slog.NewTextHandler(l, nil))
	return l
}

// TestRefusalNamed: why a provider refused a request is in the log by the names the provider gives it, its
// type and code. Its message, which may quote the request, is not, nor is it shown to a client as a name.
func TestRefusalNamed(t *testing.T) {
	e, f := errorsSetup(t)
	e.mustAdmin("POST", "/v1/admin/users", map[string]any{"id": "named", "plan": "pro"}, 201)
	l := captureLogs(t)
	for _, mode := range []string{"says:", "event:"} {
		stream := mode == "event:"
		l.Reset()
		f.mode.Store(mode + "the words of a person")
		a := e.send(bodyFor("chat", "c1", "named", stream))
		if a.status != 400 || !strings.Contains(a.body, "the words of a person") {
			t.Fatalf("stream %v: a refused request: %d %s", stream, a.status, a.body)
		}
		line := ""
		for _, s := range strings.Split(l.String(), "\n") {
			if strings.Contains(s, "attempt failed") {
				line = s
			}
		}
		if !strings.Contains(line, "provider_error=invalid_request_error/provider_code") || !strings.Contains(line, "status=400") {
			t.Errorf("stream %v: the log does not say why the provider refused: %q", stream, line)
		}
		if strings.Contains(l.String(), "the words of a person") {
			t.Errorf("stream %v: the provider's message is in the log: %s", stream, l.String())
		}
	}
}

// TestUpstreamBodyCap: a non-stream answer over PROVANT_MAX_UPSTREAM_BODY_MB is an upstream failure
// (502 upstream_body_too_large, a target failure, fallback), read no further.
func TestUpstreamBodyCap(t *testing.T) {
	t.Setenv("PROVANT_MAX_UPSTREAM_BODY_MB", "8")
	e, f := errorsSetup(t)
	e.mustAdmin("POST", "/v1/admin/users", map[string]any{"id": "big", "plan": "pro"}, 201)
	f.mode.Store("big:20")
	a := e.send(bodyFor("chat", "c1", "big", false))
	f.clean(t, "20 MiB answer", a.status, a.hdr, a.body)
	er := shaped(t, "20 MiB answer", []byte(a.body))
	if a.status != 502 || er["code"] != "upstream_body_too_large" {
		t.Fatalf("20 MiB answer, cap 8: %d %s", a.status, a.body)
	}
	a = e.send(bodyFor("chat", "c3", "big", false))
	if a.status != 200 || !strings.Contains(a.hdr.Get("X-Provant-Deployment"), "y-small") {
		t.Fatalf("20 MiB answer with a second target: %d %s", a.status, a.body)
	}
	t.Log("PASS a 20 MiB answer over an 8 MiB cap: 502 upstream_body_too_large; with a second target, its 200")
}
