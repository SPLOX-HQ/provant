package gateway_test

import (
	"encoding/json"
	"fmt"
	"io"
	"net/http"
	"strings"
	"testing"
	"time"
)

// Streams that contradict their closing event. A stream session (stream_start/stream_step, the path
// the gateway streams every request through) reads back at its closing step what it forwarded. An
// OpenAI Responses stream whose forwarded deltas contradict its closing event (tool-call arguments
// compared as lenient JSON, text compared; reasoning not compared) ends in the session with the
// malformed error event ("a stream whose events do not add up as they arrive") instead of the
// completed event, with no fallback, phase interrupted (core/docs/LAWS.md, SessionReadsBack and
// SessionContradicts). The gateway does not pass the core's event on: it ends the stream with its
// own error event, code upstream_malformed, in the client's dialect and without a terminal event,
// and charges the stream as a cut after content: stream_end cut, the parts the provider did not
// report estimated. An agreeing stream (whitespace-only JSON differences included) and one that
// differs from its close only in reasoning complete (SessionAgrees).

const contradictMalformed = "a stream whose events do not add up as they arrive"

// contradictUsage is the provider's usage in response.completed (when the request does not say
// nousage).
var contradictUsage = map[string]any{"input_tokens": 9, "output_tokens": 4, "total_tokens": 13}

func responsesCompleted(output []any, nousage bool) map[string]any {
	full := map[string]any{"id": "resp_up", "object": "response", "created_at": 1, "status": "completed",
		"model": "resp-small", "output": output}
	if !nousage {
		full["usage"] = contradictUsage
	}
	return map[string]any{"response": full}
}

type sseBuilder struct{ strings.Builder }

func (b *sseBuilder) ev(name string, v map[string]any) {
	v["type"] = name
	b.WriteString(sseEvent(name, v))
}

func (b *sseBuilder) created() {
	b.ev("response.created", map[string]any{"response": map[string]any{"id": "resp_up", "object": "response",
		"status": "in_progress", "output": []any{}}})
}

// toolCallEvents is a Responses stream of one get_weather call whose argument deltas are deltas
// and that response.output_item.done and response.completed close with final.
func toolCallEvents(deltas []string, final string, nousage bool) string {
	fc := map[string]any{"type": "function_call", "id": "fc_1", "call_id": "call_1", "name": "get_weather",
		"arguments": "", "status": "in_progress"}
	done := map[string]any{"type": "function_call", "id": "fc_1", "call_id": "call_1", "name": "get_weather",
		"arguments": final, "status": "completed"}
	var b sseBuilder
	b.created()
	b.ev("response.output_item.added", map[string]any{"output_index": 0, "item": fc})
	for _, d := range deltas {
		b.ev("response.function_call_arguments.delta", map[string]any{"item_id": "fc_1", "output_index": 0, "delta": d})
	}
	b.ev("response.function_call_arguments.done", map[string]any{"item_id": "fc_1", "output_index": 0, "arguments": strings.Join(deltas, "")})
	b.ev("response.output_item.done", map[string]any{"output_index": 0, "item": done})
	b.ev("response.completed", responsesCompleted([]any{done}, nousage))
	return b.String()
}

// reasoningEvents is a Responses stream of a reasoning item whose summary delta is "think A" and
// whose closed item says "think B", then a message whose text deltas "Hel", "lo" agree with its
// close "Hello": it differs from its closing event only in reasoning.
func reasoningEvents(nousage bool) string {
	rs := map[string]any{"type": "reasoning", "id": "rs_1", "summary": []any{}}
	rdone := map[string]any{"type": "reasoning", "id": "rs_1", "summary": []any{map[string]any{"type": "summary_text", "text": "think B"}}}
	msg := map[string]any{"type": "message", "id": "msg_1", "role": "assistant", "status": "in_progress", "content": []any{}}
	mdone := map[string]any{"type": "message", "id": "msg_1", "role": "assistant", "status": "completed",
		"content": []any{map[string]any{"type": "output_text", "text": "Hello", "annotations": []any{}}}}
	var b sseBuilder
	b.created()
	b.ev("response.output_item.added", map[string]any{"output_index": 0, "item": rs})
	b.ev("response.reasoning_summary_text.delta", map[string]any{"item_id": "rs_1", "output_index": 0, "summary_index": 0, "delta": "think A"})
	b.ev("response.output_item.done", map[string]any{"output_index": 0, "item": rdone})
	b.ev("response.output_item.added", map[string]any{"output_index": 1, "item": msg})
	for _, d := range []string{"Hel", "lo"} {
		b.ev("response.output_text.delta", map[string]any{"item_id": "msg_1", "output_index": 1, "content_index": 0, "delta": d})
	}
	b.ev("response.output_item.done", map[string]any{"output_index": 1, "item": mdone})
	b.ev("response.completed", responsesCompleted([]any{rdone, mdone}, nousage))
	return b.String()
}

// notJSONChatEvents is an OpenAI chat stream of one get_weather call whose argument deltas "aaaa",
// "bbbb" are not a JSON object, closed with finish_reason tool_calls and the provider's usage 9/4.
func notJSONChatEvents() string {
	chunk := func(delta map[string]any, finish any, usage bool) string {
		c := map[string]any{"id": "chatcmpl-up", "object": "chat.completion.chunk", "created": 1, "model": "gpt-small",
			"choices": []any{map[string]any{"index": 0, "delta": delta, "finish_reason": finish}}}
		if usage {
			c["usage"] = map[string]any{"prompt_tokens": 9, "completion_tokens": 4, "total_tokens": 13}
		}
		b, _ := json.Marshal(c)
		return "data: " + string(b) + "\n\n"
	}
	tc := func(f map[string]any) map[string]any {
		return map[string]any{"tool_calls": []any{map[string]any{"index": 0, "id": "call_1", "type": "function", "function": f}}}
	}
	return chunk(map[string]any{"role": "assistant", "content": nil, "tool_calls": tc(map[string]any{"name": "get_weather", "arguments": ""})["tool_calls"]}, nil, false) +
		chunk(tc(map[string]any{"arguments": "aaaa"}), nil, false) + chunk(tc(map[string]any{"arguments": "bbbb"}), nil, false) +
		chunk(map[string]any{}, "tool_calls", true) + "data: [DONE]\n\n"
}

// contradictEvents is the contradicting stream: argument deltas `{"a":` and `1}` that
// response.completed closes with {"a":2}.
func contradictEvents(nousage bool) string {
	return toolCallEvents([]string{`{"a":`, `1}`}, `{"a":2}`, nousage)
}

// lateContradictEvents is a stream whose items agree with their deltas and whose last event,
// response.completed, alone says something else.
func lateContradictEvents(nousage bool) string {
	fc := func(args, status string) map[string]any {
		return map[string]any{"type": "function_call", "id": "fc_1", "call_id": "call_1", "name": "get_weather",
			"arguments": args, "status": status}
	}
	var b sseBuilder
	b.created()
	b.ev("response.output_item.added", map[string]any{"output_index": 0, "item": fc("", "in_progress")})
	for _, d := range []string{`{"a":`, `1}`} {
		b.ev("response.function_call_arguments.delta", map[string]any{"item_id": "fc_1", "output_index": 0, "delta": d})
	}
	b.ev("response.function_call_arguments.done", map[string]any{"item_id": "fc_1", "output_index": 0, "arguments": `{"a":1}`})
	b.ev("response.output_item.done", map[string]any{"output_index": 0, "item": fc(`{"a":1}`, "completed")})
	b.ev("response.completed", responsesCompleted([]any{fc(`{"a":2}`, "completed")}, nousage))
	return b.String()
}

// contradictUpstream answers a Responses request whose body holds "latecontra" with
// lateContradictEvents, "contradict" with
// contradictEvents, "agreews" with the agreeing stream whose deltas `{"a": ` and `1}` the close
// writes {"a":1}, "reasondiff" with reasoningEvents (each without usage when the body holds
// "nousage"); any other request as the mock does.
func contradictUpstream(e *env) http.HandlerFunc {
	return func(w http.ResponseWriter, r *http.Request) {
		b, _ := io.ReadAll(r.Body)
		body := string(b)
		nousage := strings.Contains(body, "nousage")
		var events string
		switch {
		case strings.HasSuffix(r.URL.Path, "/chat/completions") && strings.Contains(body, "notjson"):
			events = notJSONChatEvents()
		case !strings.HasSuffix(r.URL.Path, "/responses"):
		case strings.Contains(body, "latecontra"):
			events = lateContradictEvents(nousage)
		case strings.Contains(body, "contradict"):
			events = contradictEvents(nousage)
		case strings.Contains(body, "agreews"):
			events = toolCallEvents([]string{`{"a": `, `1}`}, `{"a":1}`, nousage)
		case strings.Contains(body, "reasondiff"):
			events = reasoningEvents(nousage)
		}
		if events == "" {
			r.Body = io.NopCloser(strings.NewReader(body))
			e.up.ServeHTTP(w, r)
			return
		}
		w.Header().Set("content-type", "text/event-stream")
		w.WriteHeader(200)
		io.WriteString(w, events)
	}
}

var weatherTool = []any{map[string]any{"type": "function", "function": map[string]any{"name": "get_weather",
	"parameters": map[string]any{"type": "object"}}}}

// chatToolCall is what a chat.completions client assembles from a stream's chunks: the first tool
// call's name and its arguments as the deltas wrote them, the arguments of the call the final
// "provant" parts carry, the text, the finish reason, and the last error chunk's code and origin.
type chatToolCall struct {
	name, deltaArgs, provantArgs, text, finish string
	errorEvent                                 bool
	errCode, errOrigin                         string
}

func assembleChat(text string) chatToolCall {
	var c chatToolCall
	for _, l := range strings.Split(text, "\n") {
		d, ok := strings.CutPrefix(l, "data: ")
		if !ok || d == "[DONE]" {
			continue
		}
		var ch struct {
			Error *struct {
				Code    string `json:"code"`
				Provant struct {
					Origin string `json:"origin"`
				} `json:"provant"`
			} `json:"error"`
			Choices []struct {
				Delta struct {
					Content   string `json:"content"`
					ToolCalls []struct {
						Function struct {
							Name      string `json:"name"`
							Arguments string `json:"arguments"`
						} `json:"function"`
					} `json:"tool_calls"`
					Provant struct {
						Parts []struct {
							Type      string          `json:"type"`
							Arguments json.RawMessage `json:"arguments"`
						} `json:"parts"`
					} `json:"provant"`
				} `json:"delta"`
				Finish *string `json:"finish_reason"`
			} `json:"choices"`
		}
		if json.Unmarshal([]byte(d), &ch) != nil {
			continue
		}
		if ch.Error != nil {
			c.errorEvent, c.errCode, c.errOrigin = true, ch.Error.Code, ch.Error.Provant.Origin
		}
		for _, x := range ch.Choices {
			c.text += x.Delta.Content
			for _, tc := range x.Delta.ToolCalls {
				c.name += tc.Function.Name
				c.deltaArgs += tc.Function.Arguments
			}
			for _, p := range x.Delta.Provant.Parts {
				if p.Type == "tool_call" {
					c.provantArgs = string(p.Arguments)
				}
			}
			if x.Finish != nil {
				c.finish = *x.Finish
			}
		}
	}
	return c
}

// lastResponsesError is the code and origin of the last "event: error" of a Responses stream.
func lastResponsesError(text string) (code, origin string, ok bool) {
	i := strings.LastIndex(text, "event: error\ndata: ")
	if i < 0 {
		return "", "", false
	}
	line, _, _ := strings.Cut(text[i+len("event: error\ndata: "):], "\n")
	var ev struct {
		Type    string `json:"type"`
		Code    string `json:"code"`
		Provant struct {
			Origin string `json:"origin"`
		} `json:"provant"`
	}
	if json.Unmarshal([]byte(line), &ev) != nil || ev.Type != "error" {
		return "", "", false
	}
	return ev.Code, ev.Provant.Origin, true
}

// exportEvent is the /v1/admin/usage/export event of a request id.
func (e *env) exportEvent(id string) map[string]any {
	e.t.Helper()
	ex := e.mustAdmin("GET", "/v1/admin/usage/export?limit=1000", nil, 200).Body
	evs, _ := ex["data"].([]any)
	for _, x := range evs {
		if m, _ := x.(map[string]any); m["id"] == id {
			return m
		}
	}
	return nil
}

// TestStreamContradictionOneShot: the core's one-shot read of the contradicting stream
// (reply_routed with the whole stream in "stream", decodeStream) is the malformed error. The
// gateway's streams do not read a stream that way (TestStreamContradiction is the path they take).
func TestStreamContradictionOneShot(t *testing.T) {
	e := setupWith(t, "testdata/streams.json")
	// The core's one-shot read of the whole stream: the malformed error.
	cfg := loadFixture(t, e)
	var config map[string]any
	json.Unmarshal([]byte(strings.ReplaceAll(string(cfg["config"]), "MOCK_URL", e.upURL)), &config)
	in, _ := json.Marshal(map[string]any{"config": config, "deployment": "mockresp/resp-small", "state": "",
		"request": chatBody("resp", "weather contradict", map[string]any{"stream": true, "tools": weatherTool}),
		"stream":  []string{contradictEvents(false)}})
	ownCall.Store(true)
	out, err := e.core.Call("reply_routed", in)
	ownCall.Store(false)
	if err != nil || !strings.Contains(out, contradictMalformed) {
		t.Fatalf("the core's one-shot read of the contradicting stream: %v %.300s; want the malformed error", err, out)
	}
	t.Logf("PASS the core's one-shot read (reply_routed with the whole stream) refuses it: %q", contradictMalformed)
}

// TestStreamContradiction: a Responses stream through the gateway, in the two paths a Responses
// target streams by (a chat.completions client: the core's stream session reads the Responses
// wire and its pieces go to the client; a Responses client: the provider's events pass through,
// the session reading the same bytes for its report), on both clients, with and without the
// provider's usage:
//
//   - argument deltas {"a":1} that response.completed closes with {"a":2}: the client gets the
//     deltas forwarded before the close (`{"a":` then `1}`), then the gateway's error event (chat:
//     data {"error": {code upstream_malformed, provant.origin gateway}}; Responses: event: error,
//     code upstream_malformed) and no terminal event (no data: [DONE], no response.completed),
//     nothing of the core's own error event (its message, the module); one ledger row, stream_end
//     cut, charged by the rule for a stream cut after content: the session read no usage at its
//     failed close, so input and output are estimated (estimated_parts input,output, input =
//     ceil(request text bytes / 4), output = ceil(forwarded bytes / 4), the call's name and the
//     shown arguments: 18), never zero; the ledger record and /v1/admin/usage/export show the same;
//   - argument deltas `{"a": ` and `1}` that the close writes {"a":1} (white space only): the
//     terminal event, stream_end clean, the provider's 9/4 (estimated without usage);
//   - a reasoning summary shown as "think A" and closed as "think B", the text agreeing: the same;
//   - tool-call arguments "aaaabbbb" of an OpenAI chat target, which are no JSON object: the terminal
//     event, the client's deltas are the model's text, the provant member keeps it as INVALID_JSON,
//     stream_end clean, the provider's 9/4.
func TestStreamContradiction(t *testing.T) {
	e := setupWith(t, "testdata/streams.json")
	h := contradictUpstream(e)
	e.override.Store(&h)
	e.mustAdmin("POST", "/v1/admin/users", map[string]any{"id": "sc", "plan": "pro"}, 201)

	const chat, resp = "/v1/chat/completions", "/v1/responses"
	type kind int
	const (
		contradicts kind = iota
		agreesWS
		reasoningOnly
		notJSON
	)
	cases := []struct {
		name, path, text string
		kind             kind
		nousage          bool
	}{
		{"contradiction, chat client, with usage", chat, "weather contradict", contradicts, false},
		{"contradiction, chat client, no usage", chat, "weather contradict nousage", contradicts, true},
		{"contradiction, Responses client (pass-through), with usage", resp, "weather contradict", contradicts, false},
		{"contradiction, Responses client (pass-through), no usage", resp, "weather contradict nousage", contradicts, true},
		{"the last event alone contradicts, chat client", chat, "weather latecontra", contradicts, false},
		{"the last event alone contradicts, Responses client (pass-through)", resp, "weather latecontra", contradicts, false},
		{"the last event alone contradicts, Responses client (pass-through), no usage", resp, "weather latecontra nousage", contradicts, true},
		{"agreeing but for white space, chat client", chat, "weather agreews", agreesWS, false},
		{"agreeing but for white space, chat client, no usage", chat, "weather agreews nousage", agreesWS, true},
		{"agreeing but for white space, Responses client (pass-through)", resp, "weather agreews", agreesWS, false},
		{"reasoning differs only, chat client", chat, "weather reasondiff", reasoningOnly, false},
		{"reasoning differs only, Responses client (pass-through)", resp, "weather reasondiff", reasoningOnly, false},
		{"reasoning differs only, Responses client (pass-through), no usage", resp, "weather reasondiff nousage", reasoningOnly, true},
		{"chat target, tool-call arguments not JSON, chat client", chat, "weather notjson", notJSON, false},
	}
	for i, c := range cases {
		e.clock.Add(120)
		rows := e.ledgerRows()
		client := fmt.Sprintf("contradict-%d", i)
		var body map[string]any
		route := "resp"
		if c.kind == notJSON {
			route = "oai"
		}
		if c.path == resp {
			body = respBody(route, c.text, map[string]any{"user": "sc", "stream": true,
				"tools": []any{map[string]any{"type": "function", "name": "get_weather", "parameters": map[string]any{"type": "object"}}}})
		} else {
			body = chatBody(route, c.text, map[string]any{"user": "sc", "stream": true, "tools": weatherTool,
				"stream_options": map[string]any{"include_usage": true}})
		}
		r := e.streamRead(c.path, body, map[string]string{"X-Request-Id": client}, false)
		if r.status != 200 || r.id == "" {
			t.Fatalf("%s: status %d, request id %q:\n%.1500s", c.name, r.status, r.id, r.text)
		}
		if strings.Contains(r.text, e.upURL) || strings.Contains(r.text, "127.0.0.1") || strings.Contains(r.text, contradictMalformed) ||
			c.kind == contradicts && strings.Contains(r.text, "responses/openai") {
			t.Fatalf("%s: the upstream URL, the module or the core's own error reached the client:\n%.1500s", c.name, r.text)
		}
		// what the client got
		switch {
		case c.kind == contradicts && c.path == chat:
			tc := assembleChat(r.text)
			if tc.name != "get_weather" || tc.deltaArgs != `{"a":1}` || tc.provantArgs != "" || tc.finish != "" ||
				!tc.errorEvent || tc.errCode != "upstream_malformed" || tc.errOrigin != "gateway" || r.terminal ||
				strings.Contains(r.text, "data: [DONE]") {
				t.Fatalf("%s: want the deltas, then the error chunk upstream_malformed of origin gateway, no completed parts, no finish reason, no [DONE]: %+v\n%.2000s",
					c.name, tc, r.text)
			}
			if !strings.HasPrefix(r.text[strings.LastIndex(strings.TrimRight(r.text, "\n"), "\n")+1:], `data: {"error":`) {
				t.Fatalf("%s: the stream does not end with the error chunk:\n%.2000s", c.name, r.text)
			}
		case c.kind == contradicts:
			code, origin, ok := lastResponsesError(r.text)
			if !strings.Contains(r.text, "event: response.function_call_arguments.delta") || !strings.Contains(r.text, `"delta":"1}"`) ||
				!ok || code != "upstream_malformed" || origin != "gateway" || r.terminal || strings.Contains(r.text, "event: response.completed") {
				t.Fatalf("%s: want the provider's deltas passed through, then event: error upstream_malformed of origin gateway and no response.completed:\n%.2000s",
					c.name, r.text)
			}
			if !strings.HasSuffix(strings.TrimRight(r.text, "\n"), "}") || strings.LastIndex(r.text, "event: ") != strings.LastIndex(r.text, "event: error") {
				t.Fatalf("%s: the stream does not end with the error event:\n%.2000s", c.name, r.text)
			}
		case c.path == chat:
			tc := assembleChat(r.text)
			ok := tc.errorEvent == false && r.terminal && strings.Contains(r.text, "data: [DONE]")
			switch c.kind {
			case agreesWS:
				ok = ok && tc.name == "get_weather" && tc.deltaArgs == `{"a": 1}` && tc.provantArgs == `{"a":1}` && tc.finish == "tool_calls"
			case notJSON:
				ok = ok && tc.name == "get_weather" && tc.deltaArgs == "aaaabbbb" && tc.provantArgs == `{"INVALID_JSON":"aaaabbbb"}` && tc.finish == "tool_calls"
			default:
				ok = ok && tc.text == "Hello" && tc.finish == "stop"
			}
			if !ok {
				t.Fatalf("%s: want the complete stream (no error, finish reason, [DONE]): %+v\n%.2000s", c.name, tc, r.text)
			}
		default:
			if !r.terminal || !strings.Contains(r.text, "event: response.completed") || strings.Contains(r.text, "event: error") {
				t.Fatalf("%s: want the provider's events passed through to response.completed, no error:\n%.2000s", c.name, r.text)
			}
		}
		// what was charged
		row := e.capRowOf(r.id)
		time.Sleep(100 * time.Millisecond)
		if n := e.ledgerRows(); !row.found || n != rows+1 {
			t.Fatalf("%s: %d ledger rows written (found %v), want 1", c.name, n-rows, row.found)
		}
		forwarded := len("get_weather") + len(`{"a":1}`)
		wantEnd, wantParts, wantIn, wantOut := "clean", "", int64(9), int64(4)
		switch {
		case c.kind == contradicts:
			// the close failed before its usage was read: both sides estimated, as for any cut
			wantEnd, wantParts, wantIn, wantOut = "cut", "input,output", ceilDiv(len(c.text), 4), ceilDiv(forwarded, 4)
			if strings.Contains(c.text, "latecontra") && !c.nousage {
				wantParts, wantIn = "output", 9 // the last event was read, and it gave the input's count
			}
		case c.nousage:
			wantParts, wantIn = "input,output", ceilDiv(len(c.text), 4)
			wantOut = ceilDiv(len("get_weather")+len(`{"a": 1}`), 4)
			if c.kind == reasoningOnly {
				wantOut = row.out // text and reasoning shown: checked only to be charged
			}
		}
		if row.end != wantEnd || !row.stream || row.parts != wantParts || row.in != wantIn || row.out != wantOut || row.in == 0 || row.out == 0 {
			t.Fatalf("%s: row %+v; want stream_end %s, estimated_parts %q, tokens %d/%d", c.name, row, wantEnd, wantParts, wantIn, wantOut)
		}
		rec := e.mustAdmin("GET", "/v1/admin/ledger/"+r.id, nil, 200).Body
		ex := e.exportEvent(r.id)
		charge, _ := json.Marshal(rec["charge"])
		if rec["stream_end"] != wantEnd || ex == nil || ex["stream_end"] != wantEnd || rec["charge"] == nil ||
			strings.Contains(string(charge), `"num":0,`) || string(charge) == "0" {
			t.Fatalf("%s: the ledger record (stream_end %v, charge %s) and the usage export (%v) do not show the row", c.name, rec["stream_end"], charge, ex)
		}
		if wantParts != "" {
			pj, _ := json.Marshal(ex["estimated_parts"])
			rj, _ := json.Marshal(rec["estimated_parts"])
			want, _ := json.Marshal(strings.Split(wantParts, ","))
			if rec["estimated"] != true || ex["estimated"] != true || string(pj) != string(want) || string(rj) != string(pj) {
				t.Fatalf("%s: estimated %v/%v, estimated_parts %s/%s in the record and the export, want true and %s",
					c.name, rec["estimated"], ex["estimated"], rj, pj, want)
			}
		}
		t.Logf("PASS %s: %s; one row, stream_end %s, estimated_parts %q, tokens %d/%d, charge %s; the record and the usage export agree",
			c.name, map[kind]string{contradicts: "the deltas forwarded, then the gateway's upstream_malformed error event, no terminal event",
				notJSON:  "complete, to its terminal event, the arguments as the model wrote them",
				agreesWS: "complete, to its terminal event", reasoningOnly: "complete, to its terminal event"}[c.kind],
			row.end, row.parts, row.in, row.out, charge)
	}
}
