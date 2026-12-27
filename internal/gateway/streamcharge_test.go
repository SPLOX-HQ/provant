package gateway_test

import (
	"bufio"
	"bytes"
	"encoding/json"
	"fmt"
	"io"
	"net/http"
	"os"
	"regexp"
	"strings"
	"sync"
	"testing"
	"time"
)

// The charge of a stream: every stream that sent content is charged once, at its end, whatever ended
// it, by the session's report with the client's request (the provider's counts where it reported
// them, the core's estimate for the rest); a stream that ended before any content is not charged.
// testdata/streams.json: routes oai (OpenAI chat), anth (Anthropic), gem (Gemini), resp (an OpenAI
// Responses target), half (a model with bytes_per_token 2), failing (answers 503), dead (a refused
// connection) and fb (x-first, then gpt-small); stream_idle_timeout_seconds 1, stream_max_seconds 3,
// upstream_header_timeout_seconds 2.

func sseData(v any) string {
	b, _ := json.Marshal(v)
	return "data: " + string(b) + "\n\n"
}

func sseEvent(name string, v any) string {
	b, _ := json.Marshal(v)
	return "event: " + name + "\ndata: " + string(b) + "\n\n"
}

// upDialect is one provider dialect the tests write streams in: its events before the content
// (head), a content piece, and an error event.
type upDialect struct {
	head    string
	content func(string) string
	errEv   string
}

var upDialects = map[string]upDialect{
	"oai": {
		head: sseData(map[string]any{"id": "up-1", "object": "chat.completion.chunk", "created": 1, "model": "m",
			"choices": []any{map[string]any{"index": 0, "delta": map[string]any{"role": "assistant", "content": ""}, "finish_reason": nil}}}),
		content: func(t string) string {
			return sseData(map[string]any{"id": "up-1", "object": "chat.completion.chunk", "created": 1, "model": "m",
				"choices": []any{map[string]any{"index": 0, "delta": map[string]any{"content": t}, "finish_reason": nil}}})
		},
		errEv: sseData(map[string]any{"error": map[string]any{"message": "overloaded", "type": "server_error"}}),
	},
	"anth": {
		head: sseEvent("message_start", map[string]any{"type": "message_start", "message": map[string]any{"id": "msg_up",
			"type": "message", "role": "assistant", "model": "m", "content": []any{}, "stop_reason": nil, "stop_sequence": nil,
			"usage": map[string]any{"input_tokens": 1000, "output_tokens": 1}}}) +
			sseEvent("content_block_start", map[string]any{"type": "content_block_start", "index": 0,
				"content_block": map[string]any{"type": "text", "text": ""}}),
		content: func(t string) string {
			return sseEvent("content_block_delta", map[string]any{"type": "content_block_delta", "index": 0,
				"delta": map[string]any{"type": "text_delta", "text": t}})
		},
		errEv: sseEvent("error", map[string]any{"type": "error", "error": map[string]any{"type": "overloaded_error", "message": "Overloaded"}}),
	},
	"gem": {
		head: "",
		content: func(t string) string {
			return sseData(map[string]any{"candidates": []any{map[string]any{"content": map[string]any{"role": "model",
				"parts": []any{map[string]any{"text": t}}}, "index": 0}},
				"usageMetadata": map[string]any{"promptTokenCount": 1000, "totalTokenCount": 1000}})
		},
		errEv: sseData(map[string]any{"error": map[string]any{"code": 503, "message": "overloaded", "status": "UNAVAILABLE"}}),
	},
	"resp": {
		head: sseEvent("response.created", map[string]any{"type": "response.created", "response": map[string]any{"id": "resp_up",
			"object": "response", "status": "in_progress", "output": []any{}}}) +
			sseEvent("response.output_item.added", map[string]any{"type": "response.output_item.added", "output_index": 0,
				"item": map[string]any{"type": "message", "id": "msg_up", "role": "assistant", "status": "in_progress", "content": []any{}}}) +
			sseEvent("response.content_part.added", map[string]any{"type": "response.content_part.added", "item_id": "msg_up",
				"output_index": 0, "content_index": 0, "part": map[string]any{"type": "output_text", "text": "", "annotations": []any{}}}),
		content: func(t string) string {
			return sseEvent("response.output_text.delta", map[string]any{"type": "response.output_text.delta", "item_id": "msg_up",
				"output_index": 0, "content_index": 0, "delta": t})
		},
		errEv: sseEvent("error", map[string]any{"type": "error", "code": "server_error", "message": "overloaded", "param": nil}),
	},
}

var endRe = regexp.MustCompile(`end:([a-z]+)`)

// endsUpstream answers a stream request whose body holds "end:<kind>" in its provider's dialect as
// the kind says (with "only:x-first" in it, only the deployment x-first does; the others answer as
// the mock); any other request as the mock does. The kinds after a first content piece: drop (the
// connection closes), idle and disconnect (silence until the request is cancelled), max (a piece
// every 250 ms), errorevent (the dialect's error event), bigline (a 2 MiB line). Before any content:
// reset (the connection closes before an answer), firstbyte (200 and no byte), firsterror (the error
// event first), roleidle (the events before content, then silence), bigfirst (a 2 MiB first line).
func endsUpstream(e *env) http.HandlerFunc {
	return func(w http.ResponseWriter, r *http.Request) {
		b, _ := io.ReadAll(r.Body)
		m := endRe.FindSubmatch(b)
		if m == nil || bytes.Contains(b, []byte("only:x-first")) && !bytes.Contains(b, []byte(`"model":"x-first"`)) {
			r.Body = io.NopCloser(bytes.NewReader(b))
			e.up.ServeHTTP(w, r)
			return
		}
		kind := string(m[1])
		d := upDialects["oai"]
		switch {
		case strings.HasSuffix(r.URL.Path, "/messages"):
			d = upDialects["anth"]
		case strings.Contains(r.URL.Path, ":streamGenerateContent"):
			d = upDialects["gem"]
		case strings.HasSuffix(r.URL.Path, "/responses"):
			d = upDialects["resp"]
		}
		fl, _ := w.(http.Flusher)
		write := func(s string) {
			io.WriteString(w, s)
			fl.Flush()
		}
		wait := func() {
			select {
			case <-r.Context().Done():
			case <-time.After(10 * time.Second):
			}
		}
		drop := func() {
			if hj, ok := w.(http.Hijacker); ok {
				if conn, _, err := hj.Hijack(); err == nil {
					conn.Close()
				}
			}
		}
		if kind == "reset" {
			drop()
			return
		}
		w.Header().Set("content-type", "text/event-stream")
		w.WriteHeader(200)
		switch kind {
		case "firstbyte":
			fl.Flush()
			wait()
			return
		case "firsterror":
			write(d.errEv)
			return
		case "roleidle":
			write(d.head)
			wait()
			return
		case "bigfirst":
			write("data: " + strings.Repeat("x", 2<<20))
			return
		}
		write(d.head + d.content("Hello there, "))
		switch kind {
		case "drop":
			drop()
		case "idle", "disconnect":
			wait()
		case "max":
			for i := 0; i < 40; i++ {
				select {
				case <-r.Context().Done():
					return
				case <-time.After(250 * time.Millisecond):
					write(d.content("more "))
				}
			}
		case "errorevent":
			write(d.errEv)
		case "bigline":
			write("data: " + strings.Repeat("x", 2<<20))
			wait()
		}
	}
}

// streamResult is a stream as the client read it.
type streamResult struct {
	status   int
	id       string // the gateway's X-Request-Id
	content  int    // the content bytes received (chat deltas or Responses text deltas)
	terminal bool   // data: [DONE] or event: response.completed
	text     string
}

// streamRead posts a stream request as the app key and reads its answer: to its end, or (leave)
// until the first content arrives, when the client closes the connection.
func (e *env) streamRead(path string, body map[string]any, hdr map[string]string, leave bool) streamResult {
	e.t.Helper()
	h := map[string]string{"Authorization": "Bearer " + appKey}
	for k, v := range hdr {
		h[k] = v
	}
	hr := e.post(path, body, h)
	defer hr.Body.Close()
	res := streamResult{status: hr.StatusCode, id: hr.Header.Get("X-Request-Id")}
	var txt strings.Builder
	sc := bufio.NewScanner(hr.Body)
	sc.Buffer(make([]byte, 1<<20), 1<<26)
	for sc.Scan() {
		l := sc.Text()
		txt.WriteString(l + "\n")
		if l == "data: [DONE]" || l == "event: response.completed" {
			res.terminal = true
		}
		d, ok := strings.CutPrefix(l, "data: ")
		if !ok {
			continue
		}
		var ev struct {
			Type    string `json:"type"`
			Delta   string `json:"delta"`
			Choices []struct {
				Delta struct {
					Content string `json:"content"`
				} `json:"delta"`
			} `json:"choices"`
		}
		if json.Unmarshal([]byte(d), &ev) != nil {
			continue
		}
		n := 0
		if ev.Type == "response.output_text.delta" {
			n = len(ev.Delta)
		}
		for _, c := range ev.Choices {
			n += len(c.Delta.Content)
		}
		res.content += n
		if leave && res.content > 0 {
			break
		}
	}
	res.text = txt.String()
	return res
}

// ledgerRow is a ledger row's tokens, estimated parts and deployment.
type ledgerRow struct {
	in, out                       int64
	cacheRead, cacheWrite, reason int64
	parts, dep                    string
	clientID                      string
}

// rowOf waits (up to 10 s) for the ledger row of the gateway's request id and reads it; ok false
// when there is none.
func (e *env) rowOf(id string, wait time.Duration) (ledgerRow, bool) {
	e.t.Helper()
	q := `SELECT input_tokens, output_tokens, cache_read, cache_write, reasoning_tokens, estimated_parts, deployment,
	client_request_id FROM ledger WHERE request_id = ?`
	if e.st.Dialect == "postgres" {
		q = strings.Replace(q, "?", "$1", 1)
	}
	deadline := time.Now().Add(wait)
	for {
		var r ledgerRow
		err := e.st.DB.QueryRow(q, id).Scan(&r.in, &r.out, &r.cacheRead, &r.cacheWrite, &r.reason, &r.parts, &r.dep, &r.clientID)
		if err == nil {
			return r, true
		}
		if time.Now().After(deadline) {
			return r, false
		}
		time.Sleep(50 * time.Millisecond)
	}
}

func ceilDiv(a, b int) int64 { return int64((a + b - 1) / b) }

// streamCase is one stream end through the gateway and the charge it must give.
type streamCase struct {
	name, path, route, text string
	leave                   bool   // the client leaves after the first content
	parts                   string // the estimated parts wanted ("" for the provider's counts)
	bpt                     int    // the model's bytes_per_token (4 when 0)
	limit                   int    // the request's token limit (100: chatBody's max_tokens, respBody's max_output_tokens)
	reportedIn              int64  // the input the provider reported, when it did
}

func (e *env) bodyOf(c streamCase) map[string]any {
	if c.path == "/v1/responses" {
		return respBody(c.route, c.text, map[string]any{"user": "sc", "stream": true})
	}
	b := chatBody(c.route, c.text, map[string]any{"user": "sc", "stream": true,
		"stream_options": map[string]any{"include_usage": true}})
	if c.limit != 0 && c.limit != 100 {
		b["max_tokens"] = c.limit
	}
	return b
}

// TestStreamEndsCharged: each way a stream that sent content can end gives exactly one ledger row,
// keyed by the gateway's request id with the client's X-Request-Id in client_request_id, whose
// estimated_parts are exactly the parts the provider did not report, and whose estimate is the
// formula: input = ceil(request text bytes / bytes_per_token), output = min(ceil(content bytes /
// bytes_per_token), the request's limit).
func TestStreamEndsCharged(t *testing.T) {
	t.Setenv("PROVANT_MAX_STREAM_LINE_MB", "1")
	e := setupWith(t, "testdata/streams.json")
	h := endsUpstream(e)
	e.override.Store(&h)
	e.mustAdmin("POST", "/v1/admin/users", map[string]any{"id": "sc", "plan": "pro"}, 201)
	chat, resp := "/v1/chat/completions", "/v1/responses"
	cases := []streamCase{
		{name: "chat: completed with usage", path: chat, route: "oai", text: "say hello to the world", parts: ""},
		{name: "chat: completed with no usage", path: chat, route: "oai", text: "say hello nousage", parts: "input,output"},
		{name: "chat: client disconnect", path: chat, route: "oai", text: "say hello end:disconnect", leave: true, parts: "input,output"},
		{name: "chat: idle cut", path: chat, route: "oai", text: "say hello end:idle", parts: "input,output"},
		{name: "chat: maximum-duration cut", path: chat, route: "oai", text: "say hello end:max", parts: "input,output"},
		{name: "chat: upstream drop", path: chat, route: "oai", text: "say hello end:drop", parts: "input,output"},
		{name: "chat: upstream error event", path: chat, route: "oai", text: "say hello end:errorevent", parts: "input,output"},
		{name: "chat: a line over the line cap", path: chat, route: "oai", text: "say hello end:bigline", parts: "input,output"},
		{name: "chat: Anthropic cut (message_start reported input)", path: chat, route: "anth", text: "say hello end:drop", parts: "output", reportedIn: 1000},
		{name: "chat: Gemini cut (a chunk's usageMetadata reported input)", path: chat, route: "gem", text: "say hello end:drop", parts: "output", reportedIn: 1000},
		{name: "chat: bytes_per_token 2, no usage", path: chat, route: "half", text: "say hello nousage", parts: "input,output", bpt: 2},
		{name: "chat: the max_tokens cap", path: chat, route: "oai", text: "long answer bytes:4000 nousage", parts: "input,output", limit: 10},
		{name: "responses to a chat target: completed with no usage", path: resp, route: "oai", text: "say hello nousage", parts: "input,output"},
		{name: "responses to a chat target: client disconnect", path: resp, route: "oai", text: "say hello end:disconnect", leave: true, parts: "input,output"},
		{name: "responses to a chat target: upstream drop", path: resp, route: "oai", text: "say hello end:drop", parts: "input,output"},
		{name: "responses pass-through: completed with no usage", path: resp, route: "resp", text: "say hello nousage", parts: "input,output"},
		{name: "responses pass-through: client disconnect", path: resp, route: "resp", text: "say hello end:disconnect", leave: true, parts: "input,output"},
		{name: "responses pass-through: upstream drop", path: resp, route: "resp", text: "say hello end:drop", parts: "input,output"},
		{name: "responses pass-through: idle cut", path: resp, route: "resp", text: "say hello end:idle", parts: "input,output"},
	}
	for i, c := range cases {
		if c.bpt == 0 {
			c.bpt = 4
		}
		if c.limit == 0 {
			c.limit = 100
		}
		rows := e.ledgerRows()
		client := fmt.Sprintf("client-%d", i)
		r := e.streamRead(c.path, e.bodyOf(c), map[string]string{"X-Request-Id": client}, c.leave)
		if r.status != 200 || r.content == 0 || r.id == "" || r.id == client {
			t.Fatalf("%s: status %d, %d content bytes, request id %q:\n%.800s", c.name, r.status, r.content, r.id, r.text)
		}
		row, ok := e.rowOf(r.id, 10*time.Second)
		if !ok {
			t.Fatalf("%s: no ledger row for %s", c.name, r.id)
		}
		time.Sleep(100 * time.Millisecond)
		if n := e.ledgerRows(); n != rows+1 {
			t.Fatalf("%s: %d ledger rows written, want 1", c.name, n-rows)
		}
		if row.clientID != client {
			t.Fatalf("%s: client_request_id %q, want %q", c.name, row.clientID, client)
		}
		if row.parts != c.parts {
			t.Fatalf("%s: estimated_parts %q, want %q (row %+v)", c.name, row.parts, c.parts, row)
		}
		wantIn := c.reportedIn
		if strings.Contains(c.parts, "input") {
			wantIn = ceilDiv(len(c.text), c.bpt)
		}
		wantOut := min(ceilDiv(r.content, c.bpt), int64(c.limit))
		switch {
		case c.parts == "":
			if row.in != 1000 || row.out != 50 { // the mock's usage
				t.Fatalf("%s: tokens %d/%d, want the provider's 1000/50", c.name, row.in, row.out)
			}
		case row.in != wantIn || row.out != wantOut:
			t.Fatalf("%s: tokens %d/%d, want %d/%d (text %d bytes, %d content bytes, bytes_per_token %d, limit %d)",
				c.name, row.in, row.out, wantIn, wantOut, len(c.text), r.content, c.bpt, c.limit)
		case strings.Contains(c.parts, "input") && (row.cacheRead != 0 || row.cacheWrite != 0):
			t.Fatalf("%s: an estimated input with cache counts %d/%d, want 0/0", c.name, row.cacheRead, row.cacheWrite)
		case strings.Contains(c.parts, "output") && row.reason != 0:
			t.Fatalf("%s: an estimated output with %d reasoning tokens, want 0", c.name, row.reason)
		}
		t.Logf("PASS %s: one row, estimated_parts %q, tokens %d/%d (%d content bytes, bytes_per_token %d)", c.name, row.parts, row.in, row.out, r.content, c.bpt)
	}
}

// TestStreamCompleteSameAsRaw: a stream completed with the provider's usage is charged with the
// record a charge of the whole raw stream gives (the core's law CompleteUnchanged): the same
// tokens, cost and charge.
func TestStreamCompleteSameAsRaw(t *testing.T) {
	e := setupWith(t, "testdata/streams.json")
	var mu sync.Mutex
	var raw bytes.Buffer
	h := http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		tw := &teeWriter{ResponseWriter: w, mu: &mu, buf: &raw}
		e.up.ServeHTTP(tw, r)
	})
	e.override.Store(&h)
	e.mustAdmin("POST", "/v1/admin/users", map[string]any{"id": "sc", "plan": "pro"}, 201)
	c := streamCase{path: "/v1/chat/completions", route: "oai", text: "say hello to the world"}
	r := e.streamRead(c.path, e.bodyOf(c), nil, false)
	if r.status != 200 || !r.terminal {
		t.Fatalf("stream: %d %v", r.status, r.terminal)
	}
	if _, ok := e.rowOf(r.id, 10*time.Second); !ok {
		t.Fatal("no ledger row")
	}
	rec := e.mustAdmin("GET", "/v1/admin/ledger/"+r.id, nil, 200).Body
	// the same charge, of the whole raw stream, by the core directly
	cfg := loadFixture(t, e)
	var billing map[string]any
	json.Unmarshal(cfg["billing"], &billing)
	billing["users"] = map[string]any{"sc": map[string]any{"plan": "pro", "anchor": 0}} // as the gateway holds the user
	mu.Lock()
	in, _ := json.Marshal(map[string]any{"config": cfg["config"], "billing": billing, "user": map[string]any{"id": "sc"},
		"route": "oai", "deployment": "mockoai/gpt-small", "request_id": r.id, "time": e.clock.Load(), "labels": []any{},
		"stream": []string{raw.String()}})
	mu.Unlock()
	ownCall.Store(true)
	out, err := e.core.Call("charge", in)
	ownCall.Store(false)
	if err != nil {
		t.Fatal(err)
	}
	var a struct {
		Charged map[string]any `json:"charged"`
	}
	json.Unmarshal([]byte(out), &a)
	if a.Charged == nil {
		t.Fatalf("charge of the raw stream: %s", out)
	}
	for _, k := range []string{"metered", "cost", "charge"} {
		g, _ := json.Marshal(rec[k])
		w, _ := json.Marshal(a.Charged[k])
		if !bytes.Equal(g, w) || len(g) < 5 {
			t.Fatalf("%s: the ledger's %s, the raw stream's %s", k, g, w)
		}
	}
	if _, ok := rec["estimated"]; ok {
		t.Fatalf("a completed stream with usage is not estimated: %v", rec)
	}
	t.Logf("PASS a completed stream with the provider's usage: the ledger record's metered, cost and charge equal the charge of the whole raw stream; no estimated member")
}

type teeWriter struct {
	http.ResponseWriter
	mu  *sync.Mutex
	buf *bytes.Buffer
}

func (t *teeWriter) Write(p []byte) (int, error) {
	t.mu.Lock()
	t.buf.Write(p)
	t.mu.Unlock()
	return t.ResponseWriter.Write(p)
}

func (t *teeWriter) Flush() { t.ResponseWriter.(http.Flusher).Flush() }

// loadFixture is the gateway's config file as it runs (URLs replaced): its config and billing.
func loadFixture(t *testing.T, e *env) map[string]json.RawMessage {
	t.Helper()
	b, err := os.ReadFile(e.cfg)
	if err != nil {
		t.Fatal(err)
	}
	var m map[string]json.RawMessage
	json.Unmarshal(b, &m)
	return m
}

// TestStreamNotChargedBeforeContent: a stream that ends before its first content byte reached the
// client leaves no ledger row and changes no counter (the user's usage, the estimated and unbilled
// metrics): an upstream non-200, a refused or reset connection, an error event first, the
// first-byte or idle timeout before content, an over-long first line, the client leaving before
// content. On a route with a second target the request is charged once, for the target that
// answered.
func TestStreamNotChargedBeforeContent(t *testing.T) {
	t.Setenv("PROVANT_MAX_STREAM_LINE_MB", "1")
	e := setupWith(t, "testdata/streams.json")
	h := endsUpstream(e)
	e.override.Store(&h)
	e.mustAdmin("POST", "/v1/admin/users", map[string]any{"id": "sc", "plan": "pro"}, 201)
	counters := func() string {
		u := e.mustAdmin("GET", "/v1/admin/users/sc/usage", nil, 200).Raw
		return fmt.Sprintf("%s|%v|%v|%v|%v", u, e.metric(`provant_estimated_charges_total{part="input"}`),
			e.metric(`provant_estimated_charges_total{part="output"}`), e.metric(`provant_unbilled_total{reason="charge_failed"}`),
			e.metric(`provant_unbilled_total{reason="charge_refused"}`))
	}
	cases := []struct{ name, path, route, text string }{
		{"an upstream non-200", "/v1/chat/completions", "failing", "say hello"},
		{"a refused connection", "/v1/chat/completions", "dead", "say hello"},
		{"a reset connection", "/v1/chat/completions", "oai", "say hello end:reset"},
		{"an error event first", "/v1/chat/completions", "oai", "say hello end:firsterror"},
		{"the first-byte timeout", "/v1/chat/completions", "oai", "say hello end:firstbyte"},
		{"the idle timeout before content", "/v1/chat/completions", "oai", "say hello end:roleidle"},
		{"an over-long first line", "/v1/chat/completions", "oai", "say hello end:bigfirst"},
		{"Anthropic: an error event first", "/v1/chat/completions", "anth", "say hello end:firsterror"},
		{"responses pass-through: an error event first", "/v1/responses", "resp", "say hello end:firsterror"},
		{"responses pass-through: an over-long first line", "/v1/responses", "resp", "say hello end:bigfirst"},
		{"responses pass-through: the idle timeout before content", "/v1/responses", "resp", "say hello end:roleidle"},
	}
	for _, c := range cases {
		e.clock.Add(120) // past the cooldown the earlier target failures started
		before, rows := counters(), e.ledgerRows()
		r := e.streamRead(c.path, e.bodyOf(streamCase{path: c.path, route: c.route, text: c.text}), nil, false)
		if r.status == 200 && r.content > 0 {
			t.Fatalf("%s: content reached the client: %d %.400s", c.name, r.status, r.text)
		}
		time.Sleep(200 * time.Millisecond)
		if n := e.ledgerRows(); n != rows {
			t.Fatalf("%s: %d ledger rows written", c.name, n-rows)
		}
		if after := counters(); after != before {
			t.Fatalf("%s: a counter changed:\n%s\n%s", c.name, before, after)
		}
		t.Logf("PASS %s: answered %d, no ledger row, no counter changed", c.name, r.status)
	}
	// The client leaves before any content (the provider sends nothing for 2 s).
	e.clock.Add(120)
	before, rows := counters(), e.ledgerRows()
	b, _ := json.Marshal(e.bodyOf(streamCase{path: "/v1/chat/completions", route: "oai", text: "say hello end:firstbyte"}))
	req, _ := http.NewRequest("POST", e.gw.URL+"/v1/chat/completions", bytes.NewReader(b))
	req.Header.Set("Authorization", "Bearer "+appKey)
	cl := &http.Client{Timeout: 300 * time.Millisecond}
	if hr, err := cl.Do(req); err == nil {
		hr.Body.Close()
		t.Fatalf("the client leaving before content: answered %d before any content", hr.StatusCode)
	}
	time.Sleep(3 * time.Second)
	if n := e.ledgerRows(); n != rows || counters() != before {
		t.Fatalf("the client leaving before content: %d rows, counters %s -> %s", n-rows, before, counters())
	}
	t.Logf("PASS the client leaving before content: no ledger row, no counter changed")
	// A route with a second target: the first fails before content, the second answers.
	for _, kind := range []string{"firsterror", "reset", "bigfirst"} {
		e.clock.Add(120)
		rows := e.ledgerRows()
		r := e.streamRead("/v1/chat/completions", e.bodyOf(streamCase{path: "/v1/chat/completions", route: "fb",
			text: "say hello only:x-first end:" + kind}), nil, false)
		row, ok := e.rowOf(r.id, 10*time.Second)
		if r.status != 200 || !r.terminal || !ok || row.dep != "mockoai/gpt-small" {
			t.Fatalf("fallback after %s: %d terminal %v row %v %+v", kind, r.status, r.terminal, ok, row)
		}
		time.Sleep(100 * time.Millisecond)
		if n := e.ledgerRows(); n != rows+1 {
			t.Fatalf("fallback after %s: %d rows", kind, n-rows)
		}
		t.Logf("PASS x-first failed before content (%s), gpt-small answered: one row, for mockoai/gpt-small", kind)
	}
}

// TestStreamDisconnectRace: a client disconnect racing the stream's own end (the client leaves as
// the last events arrive) gives exactly one ledger row per stream (scripts/acceptance.sh runs it
// with -race).
func TestStreamDisconnectRace(t *testing.T) {
	e := setupWith(t, "testdata/streams.json")
	e.mustAdmin("POST", "/v1/admin/users", map[string]any{"id": "sc", "plan": "pro"}, 201)
	var wg sync.WaitGroup
	ids := make(chan string, 40)
	for i := 0; i < 40; i++ {
		wg.Add(1)
		go func(i int) {
			defer wg.Done()
			path := "/v1/chat/completions"
			if i%2 == 1 {
				path = "/v1/responses"
			}
			r := e.streamRead(path, e.bodyOf(streamCase{path: path, route: "oai", text: "say hello nousage"}), nil, true)
			ids <- r.id
		}(i)
	}
	wg.Wait()
	close(ids)
	n := 0
	for id := range ids {
		if _, ok := e.rowOf(id, 10*time.Second); !ok {
			t.Fatalf("no ledger row for %s", id)
		}
		n++
	}
	time.Sleep(300 * time.Millisecond)
	if got := e.ledgerRows(); got != n {
		t.Fatalf("%d streams, %d ledger rows", n, got)
	}
	t.Logf("PASS %d streams whose client left at the first content, racing their end: one ledger row each", n)
}
