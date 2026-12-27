package gateway_test

import (
	"bufio"
	"encoding/json"
	"fmt"
	"io"
	"net/http"
	"os"
	"path/filepath"
	"regexp"
	"strconv"
	"strings"
	"sync/atomic"
	"testing"
	"time"

	"github.com/SPLOX-HQ/provant/internal/gateway"
	"github.com/SPLOX-HQ/provant/internal/store"
	"github.com/SPLOX-HQ/provant/internal/testdb"
)

// The tests of PROVANT_MAX_STREAM_CONTENT_MB, the most content one stream may forward to its client.
// They run with a 1 MiB cap (fast) on testdata/streams.json with longer stream limits (capSetup),
// against capUpstream: a provider that streams as much content as the request asks.

var capRe = regexp.MustCompile(`cap:([a-z]+):(\d+)`)

// capSent is what capUpstream did for one request: the content bytes it was asked for, the bytes
// it wrote, and whether its connection was closed (a write failed, or the request was cancelled)
// before it had written all of it.
type capSent struct {
	want, wrote int64
	closed      bool
}

const capDelta = 16 << 10 // the content of one delta

// capUpstream answers a stream request whose body holds "cap:<kind>:<n>" with n bytes of content
// of the kind (text, tools: one tool call's argument deltas, reasoning) in 16 KiB deltas, in the
// provider's dialect (by path: OpenAI chat, Anthropic, Gemini, OpenAI Responses), then the stream's
// end (finish, usage where the dialect has it in its end, terminal event). Any other request is the
// mock's. Each answered request's capSent goes to sent.
func capUpstream(e *env, sent chan<- capSent) http.HandlerFunc {
	return func(w http.ResponseWriter, r *http.Request) {
		b, _ := io.ReadAll(r.Body)
		m := capRe.FindSubmatch(b)
		if m == nil {
			r.Body = io.NopCloser(strings.NewReader(string(b)))
			e.up.ServeHTTP(w, r)
			return
		}
		kind := string(m[1])
		n, _ := strconv.ParseInt(string(m[2]), 10, 64)
		rec := capSent{want: n}
		defer func() { sent <- rec }()
		fl := w.(http.Flusher)
		write := func(s string) bool {
			if rec.closed {
				return false
			}
			if r.Context().Err() != nil {
				rec.closed = true
				return false
			}
			k, err := io.WriteString(w, s)
			rec.wrote += int64(k)
			if err != nil {
				rec.closed = true
				return false
			}
			fl.Flush()
			return true
		}
		w.Header().Set("content-type", "text/event-stream")
		w.WriteHeader(200)
		dialect := "oai"
		switch {
		case strings.HasSuffix(r.URL.Path, "/messages"):
			dialect = "anth"
		case strings.Contains(r.URL.Path, ":streamGenerateContent"):
			dialect = "gem"
		case strings.HasSuffix(r.URL.Path, "/responses"):
			dialect = "resp"
		}
		head, delta, end := capDialect(dialect, kind, n)
		if !write(head) {
			return
		}
		chunk := strings.Repeat("a", capDelta)
		for left := n; left > 0; left -= capDelta {
			if !write(delta(chunk[:min(left, capDelta)])) {
				return
			}
		}
		write(end)
	}
}

// capDialect is a dialect's stream of n bytes of content of a kind: its events before the content,
// one content delta, and its end.
func capDialect(dialect, kind string, n int64) (string, func(string) string, string) {
	chunk := func(delta map[string]any, finish any) string {
		return sseData(map[string]any{"id": "up-1", "object": "chat.completion.chunk", "created": 1, "model": "m",
			"choices": []any{map[string]any{"index": 0, "delta": delta, "finish_reason": finish}}})
	}
	whole := strings.Repeat("a", int(n)) // the whole content, for the events that restate it
	switch dialect {
	case "anth":
		block := map[string]any{"type": "text", "text": ""}
		dtype, dkey := "text_delta", "text"
		switch kind {
		case "tools":
			block = map[string]any{"type": "tool_use", "id": "toolu_1", "name": "f", "input": map[string]any{}}
			dtype, dkey = "input_json_delta", "partial_json"
		case "reasoning":
			block = map[string]any{"type": "thinking", "thinking": "", "signature": ""}
			dtype, dkey = "thinking_delta", "thinking"
		}
		head := sseEvent("message_start", map[string]any{"type": "message_start", "message": map[string]any{"id": "msg_up",
			"type": "message", "role": "assistant", "model": "m", "content": []any{}, "stop_reason": nil, "stop_sequence": nil,
			"usage": map[string]any{"input_tokens": 1000, "output_tokens": 1}}}) +
			sseEvent("content_block_start", map[string]any{"type": "content_block_start", "index": 0, "content_block": block})
		delta := func(t string) string {
			return sseEvent("content_block_delta", map[string]any{"type": "content_block_delta", "index": 0,
				"delta": map[string]any{"type": dtype, dkey: t}})
		}
		end := sseEvent("content_block_stop", map[string]any{"type": "content_block_stop", "index": 0}) +
			sseEvent("message_delta", map[string]any{"type": "message_delta", "delta": map[string]any{"stop_reason": "end_turn",
				"stop_sequence": nil}, "usage": map[string]any{"output_tokens": 50}}) +
			sseEvent("message_stop", map[string]any{"type": "message_stop"})
		return head, delta, end
	case "gem":
		delta := func(t string) string {
			part := map[string]any{"text": t}
			if kind == "reasoning" {
				part["thought"] = true
			}
			return sseData(map[string]any{"candidates": []any{map[string]any{"content": map[string]any{"role": "model",
				"parts": []any{part}}, "index": 0}}, "usageMetadata": map[string]any{"promptTokenCount": 1000, "totalTokenCount": 1000}})
		}
		end := sseData(map[string]any{"candidates": []any{map[string]any{"content": map[string]any{"role": "model",
			"parts": []any{map[string]any{"text": "."}}}, "finishReason": "STOP", "index": 0}},
			"usageMetadata": map[string]any{"promptTokenCount": 1000, "candidatesTokenCount": 50, "totalTokenCount": 1050}})
		return "", delta, end
	case "resp":
		created := sseEvent("response.created", map[string]any{"type": "response.created", "response": map[string]any{"id": "resp_up",
			"object": "response", "status": "in_progress", "output": []any{}}})
		usage := map[string]any{"input_tokens": 1000, "output_tokens": 50, "total_tokens": 1050}
		switch kind {
		case "tools":
			item := map[string]any{"type": "function_call", "id": "fc_up", "call_id": "call_1", "name": "f", "arguments": "", "status": "in_progress"}
			head := created + sseEvent("response.output_item.added", map[string]any{"type": "response.output_item.added", "output_index": 0, "item": item})
			delta := func(t string) string {
				return sseEvent("response.function_call_arguments.delta", map[string]any{"type": "response.function_call_arguments.delta",
					"item_id": "fc_up", "output_index": 0, "delta": t})
			}
			done := map[string]any{"type": "function_call", "id": "fc_up", "call_id": "call_1", "name": "f", "arguments": whole, "status": "completed"}
			end := sseEvent("response.completed", map[string]any{"type": "response.completed", "response": map[string]any{"id": "resp_up",
				"object": "response", "status": "completed", "output": []any{done}, "usage": usage}})
			return head, delta, end
		case "reasoning":
			item := map[string]any{"type": "reasoning", "id": "rs_up", "summary": []any{}}
			head := created + sseEvent("response.output_item.added", map[string]any{"type": "response.output_item.added", "output_index": 0, "item": item})
			delta := func(t string) string {
				return sseEvent("response.reasoning_text.delta", map[string]any{"type": "response.reasoning_text.delta",
					"item_id": "rs_up", "output_index": 0, "content_index": 0, "delta": t})
			}
			done := map[string]any{"type": "reasoning", "id": "rs_up", "summary": []any{},
				"content": []any{map[string]any{"type": "reasoning_text", "text": whole}}}
			end := sseEvent("response.completed", map[string]any{"type": "response.completed", "response": map[string]any{"id": "resp_up",
				"object": "response", "status": "completed", "output": []any{done}, "usage": usage}})
			return head, delta, end
		}
		head := created + sseEvent("response.output_item.added", map[string]any{"type": "response.output_item.added", "output_index": 0,
			"item": map[string]any{"type": "message", "id": "msg_up", "role": "assistant", "status": "in_progress", "content": []any{}}}) +
			sseEvent("response.content_part.added", map[string]any{"type": "response.content_part.added", "item_id": "msg_up",
				"output_index": 0, "content_index": 0, "part": map[string]any{"type": "output_text", "text": "", "annotations": []any{}}})
		delta := func(t string) string {
			return sseEvent("response.output_text.delta", map[string]any{"type": "response.output_text.delta", "item_id": "msg_up",
				"output_index": 0, "content_index": 0, "delta": t})
		}
		msg := map[string]any{"type": "message", "id": "msg_up", "role": "assistant", "status": "completed",
			"content": []any{map[string]any{"type": "output_text", "text": whole, "annotations": []any{}}}}
		end := sseEvent("response.completed", map[string]any{"type": "response.completed", "response": map[string]any{"id": "resp_up",
			"object": "response", "status": "completed", "output": []any{msg}, "usage": usage}})
		return head, delta, end
	}
	switch kind {
	case "tools":
		head := chunk(map[string]any{"role": "assistant", "content": nil, "tool_calls": []any{map[string]any{"index": 0, "id": "call_1",
			"type": "function", "function": map[string]any{"name": "f", "arguments": ""}}}}, nil)
		delta := func(t string) string {
			return chunk(map[string]any{"tool_calls": []any{map[string]any{"index": 0, "function": map[string]any{"arguments": t}}}}, nil)
		}
		return head, delta, chunk(map[string]any{}, "tool_calls") + "data: [DONE]\n\n"
	}
	head := chunk(map[string]any{"role": "assistant", "content": ""}, nil)
	delta := func(t string) string { return chunk(map[string]any{"content": t}, nil) }
	return head, delta, chunk(map[string]any{}, "stop") + "data: [DONE]\n\n"
}

// capSetup is the stream tests' gateway (testdata/streams.json) with stream limits long enough
// for streams of tens of MiB, and capUpstream as its provider.
func capSetup(t *testing.T) (*env, chan capSent) {
	b, err := os.ReadFile("testdata/streams.json")
	if err != nil {
		t.Fatal(err)
	}
	var f map[string]any
	json.Unmarshal(b, &f)
	f["limits"] = map[string]any{"stream_idle_timeout_seconds": 20, "stream_max_seconds": 300, "upstream_header_timeout_seconds": 10}
	b, _ = json.Marshal(f)
	fixture := filepath.Join(t.TempDir(), "streams-cap.json")
	os.WriteFile(fixture, b, 0600)
	e := setupWith(t, fixture)
	sent := make(chan capSent, 16)
	h := capUpstream(e, sent)
	e.override.Store(&h)
	return e, sent
}

// capResult is a capped stream as the client read it.
type capResult struct {
	status   int
	id       string
	raw      string // the whole answer
	content  int64  // content bytes: text, reasoning, tool call names and argument fragments
	terminal bool   // a terminal event: data: [DONE], response.completed, response.incomplete, message_stop
	lastData string // the data of the last event
}

// capRead posts a stream request and reads its answer to the end, counting the content as the
// core counts forwarded content: chat deltas (content, reasoning_content, tool call names and
// arguments) and Responses events (output text, reasoning text and summary, function call names
// and arguments).
func (e *env) capRead(path string, body map[string]any) capResult {
	e.t.Helper()
	hr := e.post(path, body, map[string]string{"Authorization": "Bearer " + appKey})
	defer hr.Body.Close()
	res := capResult{status: hr.StatusCode, id: hr.Header.Get("X-Request-Id")}
	var raw strings.Builder
	sc := bufio.NewScanner(hr.Body)
	sc.Buffer(make([]byte, 1<<20), 1<<27)
	for sc.Scan() {
		l := sc.Text()
		raw.WriteString(l + "\n")
		if l == "data: [DONE]" || l == "event: response.completed" || l == "event: response.incomplete" || l == "event: message_stop" {
			res.terminal = true
		}
		d, ok := strings.CutPrefix(l, "data: ")
		if !ok {
			continue
		}
		res.lastData = d
		var ev struct {
			Type  string `json:"type"`
			Delta string `json:"delta"`
			Item  struct {
				Type string `json:"type"`
				Name string `json:"name"`
			} `json:"item"`
			Choices []struct {
				Delta struct {
					Content   string `json:"content"`
					Reasoning string `json:"reasoning_content"`
					ToolCalls []struct {
						Function struct {
							Name      string `json:"name"`
							Arguments string `json:"arguments"`
						} `json:"function"`
					} `json:"tool_calls"`
				} `json:"delta"`
			} `json:"choices"`
		}
		if json.Unmarshal([]byte(d), &ev) != nil {
			continue
		}
		switch ev.Type {
		case "response.output_text.delta", "response.function_call_arguments.delta", "response.reasoning_text.delta",
			"response.reasoning_summary_text.delta":
			res.content += int64(len(ev.Delta))
		case "response.output_item.added":
			if ev.Item.Type == "function_call" {
				res.content += int64(len(ev.Item.Name))
			}
		}
		for _, c := range ev.Choices {
			res.content += int64(len(c.Delta.Content) + len(c.Delta.Reasoning))
			for _, tc := range c.Delta.ToolCalls {
				res.content += int64(len(tc.Function.Name) + len(tc.Function.Arguments))
			}
		}
	}
	res.raw = raw.String()
	return res
}

// capRow is a ledger row's tokens, estimated parts and stream end.
type capRow struct {
	in, out       int64
	parts, end    string
	stream, found bool
}

func (e *env) capRowOf(id string) capRow {
	e.t.Helper()
	q := `SELECT input_tokens, output_tokens, estimated_parts, stream_end, stream FROM ledger WHERE request_id = ?`
	if e.st.Dialect == "postgres" {
		q = strings.Replace(q, "?", "$1", 1)
	}
	deadline := time.Now().Add(10 * time.Second)
	for {
		var r capRow
		if err := e.st.DB.QueryRow(q, id).Scan(&r.in, &r.out, &r.parts, &r.end, &r.stream); err == nil {
			r.found = true
			return r
		}
		if time.Now().After(deadline) {
			return r
		}
		time.Sleep(50 * time.Millisecond)
	}
}

// capUsers counts the users capUser made.
var capUsers atomic.Int64

// capUser is a new user on plan pro: each capped stream is charged a lot, and its own user keeps
// the plan's spend limits from refusing the next.
func (e *env) capUser() string {
	u := fmt.Sprintf("cap-%d", capUsers.Add(1))
	e.mustAdmin("POST", "/v1/admin/users", map[string]any{"id": u, "plan": "pro"}, 201)
	return u
}

// capBody is a stream request of route, as a new user, asking capUpstream for n bytes of content
// of kind.
func (e *env) capBody(path, route, kind string, n int64, limit int) map[string]any {
	text := fmt.Sprintf("stream please cap:%s:%d", kind, n)
	if path == "/v1/responses" {
		return respBody(route, text, map[string]any{"user": e.capUser(), "stream": true, "max_output_tokens": limit})
	}
	return chatBody(route, text, map[string]any{"user": e.capUser(), "stream": true, "max_tokens": limit})
}

// waitSent is capUpstream's record of the request just answered.
func waitSent(t *testing.T, sent chan capSent, name string) capSent {
	t.Helper()
	select {
	case s := <-sent:
		return s
	case <-time.After(30 * time.Second):
		t.Fatalf("%s: the upstream's handler did not end", name)
	}
	return capSent{}
}

const capLimit = 4000000 // the request's token limit

// TestStreamContentCapEnv: PROVANT_MAX_STREAM_CONTENT_MB unset is 32 MiB, 0 is no cap, a whole
// number n is n MiB; a negative, fractional, empty or non-numeric value is an error naming the
// variable and what it accepts, and gateway.New refuses to start with it.
func TestStreamContentCapEnv(t *testing.T) {
	os.Unsetenv("PROVANT_MAX_STREAM_CONTENT_MB")
	if n, err := gateway.StreamContentCap(); err != nil || n != 32<<20 {
		t.Fatalf("unset: %d %v, want 32 MiB", n, err)
	}
	for v, want := range map[string]int64{"0": 0, "1": 1 << 20, "32": 32 << 20, "4096": 4096 << 20} {
		t.Setenv("PROVANT_MAX_STREAM_CONTENT_MB", v)
		if n, err := gateway.StreamContentCap(); err != nil || n != want {
			t.Fatalf("%q: %d %v, want %d", v, n, err, want)
		}
	}
	for _, v := range []string{"-1", "abc", "1.5", "", " 5", "8MB", "99999999999999999999"} {
		t.Setenv("PROVANT_MAX_STREAM_CONTENT_MB", v)
		_, err := gateway.StreamContentCap()
		if err == nil || !strings.Contains(err.Error(), "PROVANT_MAX_STREAM_CONTENT_MB") || !strings.Contains(err.Error(), "whole number of MiB") {
			t.Fatalf("%q: %v, want an error naming the variable and its values", v, err)
		}
	}
	t.Setenv("PROVANT_MAX_STREAM_CONTENT_MB", "-1")
	st, err := store.Open(testdb.URL(t))
	if err != nil {
		t.Fatal(err)
	}
	defer st.Close()
	if _, err := gateway.New("testdata/streams.json", st, adminToken, nil); err == nil || !strings.Contains(err.Error(), "PROVANT_MAX_STREAM_CONTENT_MB") {
		t.Fatalf("gateway.New with -1: %v, want refused", err)
	}
	t.Log("PASS PROVANT_MAX_STREAM_CONTENT_MB: unset 32 MiB, 0 no cap, n MiB; -1, abc, 1.5, empty, ' 5', 8MB, an overflow refused naming the variable (gateway.New too)")
}

// TestStreamContentCap: with PROVANT_MAX_STREAM_CONTENT_MB=1, on /v1/chat/completions (OpenAI chat,
// Anthropic, Gemini targets) and /v1/responses (a chat target, a Responses target):
//   - text just under the cap passes as an uncapped run passes it (byte for byte), ends with its
//     terminal event and has a clean row;
//   - text, tool-call arguments and reasoning over the cap are cut: the provider's connection is
//     closed before it sent its stream, the client gets the content up to the cut and then one error
//     event stream_too_large in its dialect (provant origin gateway), no terminal event, no upstream
//     URL or key; one ledger row with stream_end too_large charged by the rule for a cut stream (the
//     provider's counts where it reported them, else input = ceil(text bytes / 4), output =
//     min(ceil(content bytes / 4), the token limit), estimated_parts exactly the estimated parts); the admin ledger
//     record and the usage export say stream_end too_large; the log line says stream_end=too_large;
//     provant_streams_total{end="too_large"} goes up by 1.
func TestStreamContentCap(t *testing.T) {
	t.Setenv("PROVANT_MAX_STREAM_CONTENT_MB", "1")
	e, sent := capSetup(t)
	logs := captureLogs(t)
	const capB = 1 << 20
	chat, resp := "/v1/chat/completions", "/v1/responses"

	under := []struct{ name, path, route string }{
		{"chat to an OpenAI-chat target", chat, "oai"},
		{"chat to an Anthropic target", chat, "anth"},
		{"chat to a Gemini target", chat, "gem"},
		{"responses to a chat target", resp, "oai"},
		{"responses to a Responses target", resp, "resp"},
	}
	for _, c := range under {
		n := int64(capB - 8<<10)
		capped := e.capRead(c.path, e.capBody(c.path, c.route, "text", n, capLimit))
		waitSent(t, sent, c.name)
		t.Setenv("PROVANT_MAX_STREAM_CONTENT_MB", "0")
		free := e.capRead(c.path, e.capBody(c.path, c.route, "text", n, capLimit))
		waitSent(t, sent, c.name)
		t.Setenv("PROVANT_MAX_STREAM_CONTENT_MB", "1")
		if capped.status != 200 || !capped.terminal || capped.content < n || int64(len(capped.raw)) <= capB {
			t.Fatalf("under the cap, %s: %d, terminal %v, %d content bytes (%d bytes in all):\n%.600s", c.name, capped.status,
				capped.terminal, capped.content, len(capped.raw), capped.raw[max(0, len(capped.raw)-600):])
		}
		if strings.ReplaceAll(capped.raw, capped.id, "ID") != strings.ReplaceAll(free.raw, free.id, "ID") {
			t.Fatalf("under the cap, %s: the answer differs from the uncapped run's", c.name)
		}
		row := e.capRowOf(capped.id)
		if !row.found || row.end != "clean" || !row.stream {
			t.Fatalf("under the cap, %s: row %+v, want a stream row ending clean", c.name, row)
		}
		t.Logf("PASS under the cap, %s: %d content bytes (%d bytes of SSE) passed as uncapped, terminal event, row stream_end clean", c.name, capped.content, len(capped.raw))
	}

	over := []struct {
		name, path, route, kind string
		parts                   string // the estimated parts
		reportedIn              int64  // the provider's input count, when it reported it
	}{
		{"text, chat to an OpenAI-chat target", chat, "oai", "text", "input,output", 0},
		{"text, chat to an Anthropic target", chat, "anth", "text", "output", 1000},
		{"text, chat to a Gemini target", chat, "gem", "text", "output", 1000},
		{"text, responses to a chat target", resp, "oai", "text", "input,output", 0},
		{"text, responses to a Responses target", resp, "resp", "text", "input,output", 0},
		{"tool-call arguments, chat to an OpenAI-chat target", chat, "oai", "tools", "input,output", 0},
		{"tool-call arguments, chat to an Anthropic target", chat, "anth", "tools", "output", 1000},
		{"tool-call arguments, responses to a chat target", resp, "oai", "tools", "input,output", 0},
		{"tool-call arguments, responses to a Responses target", resp, "resp", "tools", "input,output", 0},
		{"reasoning, chat to an Anthropic target", chat, "anth", "reasoning", "output", 1000},
		{"reasoning, chat to a Gemini target", chat, "gem", "reasoning", "output", 1000},
		{"reasoning, responses to a Responses target", resp, "resp", "reasoning", "input,output", 0},
	}
	const total = 64 << 20 // what the provider would send
	tooLarge := func() int {
		v, _ := strconv.Atoi(e.metricValue(`provant_streams_total{end="too_large"}`))
		return v
	}
	for _, c := range over {
		before, rows := tooLarge(), e.ledgerRows()
		body := e.capBody(c.path, c.route, c.kind, total, capLimit)
		r := e.capRead(c.path, body)
		if r.status != 200 {
			t.Fatalf("%s: %d %.600s", c.name, r.status, r.raw)
		}
		up := waitSent(t, sent, c.name)
		if !up.closed || up.wrote >= up.want {
			t.Fatalf("%s: the provider's connection was not closed (it wrote %d bytes, closed %v)", c.name, up.wrote, up.closed)
		}
		if r.status != 200 || r.terminal || r.content <= capB || r.content > capB+capDelta+(64<<10) {
			t.Fatalf("%s: %d, terminal %v, %d content bytes, want 200, no terminal event, just over %d:\n%.600s\n%s", c.name, r.status,
				r.terminal, r.content, capB, r.raw[max(0, len(r.raw)-600):], logs.String()[max(0, len(logs.String())-3000):])
		}
		var last struct {
			Type    string `json:"type"`
			Code    string `json:"code"`
			Provant struct {
				Origin string `json:"origin"`
			} `json:"provant"`
			Error *struct {
				Code    string `json:"code"`
				Type    string `json:"type"`
				Provant struct {
					Origin string `json:"origin"`
				} `json:"provant"`
			} `json:"error"`
		}
		json.Unmarshal([]byte(r.lastData), &last)
		code, origin := last.Code, last.Provant.Origin
		if c.path == chat {
			if last.Error == nil {
				t.Fatalf("%s: the last event is not an error chunk: %.300s", c.name, r.lastData)
			}
			code, origin = last.Error.Code, last.Error.Provant.Origin
		} else if last.Type != "error" || !strings.Contains(r.raw, "event: error\ndata: ") {
			t.Fatalf("%s: the last event is not a Responses error event: %.300s", c.name, r.lastData)
		}
		if code != "stream_too_large" || origin != "gateway" || strings.Count(r.raw, "stream_too_large") != 1 {
			t.Fatalf("%s: last event %.300s, want one error stream_too_large of origin gateway", c.name, r.lastData)
		}
		if strings.Contains(r.raw, e.upURL) || strings.Contains(r.raw, "mock-provider-key") || strings.Contains(r.raw, "127.0.0.1") {
			t.Fatalf("%s: the answer names the upstream or its key", c.name)
		}
		row := e.capRowOf(r.id)
		time.Sleep(100 * time.Millisecond)
		if n := e.ledgerRows(); !row.found || n != rows+1 {
			t.Fatalf("%s: %d ledger rows written (found %v), want 1", c.name, n-rows, row.found)
		}
		textLen := len(fmt.Sprintf("stream please cap:%s:%d", c.kind, total))
		wantIn := c.reportedIn
		if strings.Contains(c.parts, "input") {
			wantIn = ceilDiv(textLen, 4)
		}
		wantOut := min(ceilDiv(int(r.content), 4), capLimit)
		if row.end != "too_large" || !row.stream || row.parts != c.parts || row.in != wantIn || row.out != wantOut || row.out == 0 {
			t.Fatalf("%s: row %+v, want stream_end too_large, estimated_parts %q, tokens %d/%d (%d content bytes)", c.name, row,
				c.parts, wantIn, wantOut, r.content)
		}
		rec := e.mustAdmin("GET", "/v1/admin/ledger/"+r.id, nil, 200)
		if rec.Body["stream_end"] != "too_large" {
			t.Fatalf("%s: the admin ledger record's stream_end is %v", c.name, rec.Body["stream_end"])
		}
		if got := tooLarge(); got != before+1 {
			t.Fatalf("%s: provant_streams_total{end=\"too_large\"} went from %d to %d, want +1", c.name, before, got)
		}
		if !regexp.MustCompile(`msg=request .*request_id=` + r.id + ` .*stream_end=too_large`).MatchString(logs.String()) {
			t.Fatalf("%s: no request log line with stream_end=too_large:\n%s", c.name, logs.String())
		}
		t.Logf("PASS over the cap, %s: provider closed after %d of %d bytes; client got %d content bytes, then error stream_too_large (origin gateway), no terminal event; one row too_large, estimated_parts %q, tokens %d/%d; ledger record, log line and metric say too_large",
			c.name, up.wrote, up.want, r.content, row.parts, row.in, row.out)
	}
	// The usage export carries stream_end on stream rows.
	ex := e.mustAdmin("GET", "/v1/admin/usage/export?limit=1000", nil, 200)
	ends := map[string]int{}
	evs, _ := ex.Body["data"].([]any)
	for _, ev := range evs {
		m, _ := ev.(map[string]any)
		s, _ := m["stream_end"].(string)
		ends[s]++
	}
	if ends["too_large"] != len(over) || ends["clean"] != 2*len(under) {
		t.Fatalf("usage export: stream ends %v, want %d too_large and %d clean", ends, len(over), 2*len(under))
	}
	t.Logf("PASS GET /v1/admin/usage/export: stream_end on every stream event (%v)", ends)
}

// TestStreamContentCapOff: with PROVANT_MAX_STREAM_CONTENT_MB=0 a stream of 33 MiB of text (over the
// default cap) completes uncut, with [DONE] and a clean row.
func TestStreamContentCapOff(t *testing.T) {
	t.Setenv("PROVANT_MAX_STREAM_CONTENT_MB", "0")
	e, sent := capSetup(t)
	const n = 33 << 20
	r := e.capRead("/v1/chat/completions", e.capBody("/v1/chat/completions", "oai", "text", n, capLimit))
	up := waitSent(t, sent, "33 MiB")
	if r.status != 200 || !r.terminal || r.content != n || up.closed || strings.Contains(r.raw, "stream_too_large") {
		t.Fatalf("33 MiB with no cap: %d, terminal %v, %d content bytes, provider closed %v:\n%.600s", r.status, r.terminal,
			r.content, up.closed, r.raw[max(0, len(r.raw)-600):])
	}
	row := e.capRowOf(r.id)
	if !row.found || row.end != "clean" || row.out != capLimit {
		t.Fatalf("33 MiB with no cap: row %+v, want clean with output %d", row, capLimit)
	}
	t.Logf("PASS PROVANT_MAX_STREAM_CONTENT_MB=0: 33 MiB of text (%d bytes of SSE) uncut to [DONE], row stream_end clean", len(r.raw))
}
