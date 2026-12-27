// Package mock is a fake upstream for tests and for docker-compose.mock.yml: an OpenAI-compatible
// /chat/completions, /responses (Responses API) and /embeddings, and an Anthropic-compatible
// /v1/messages that return canned answers, as JSON or as SSE with usage. No real provider is ever
// called.
//
// It also answers the other dialects the core writes, as JSON (non-stream) or SSE: Gemini
// (/models/<name>:generateContent, :streamGenerateContent), Cohere (/chat), Ollama (/api/chat) and
// Bedrock Converse (/model/<id>/converse, JSON only).
//
// Behaviour by request:
//   - a model name containing "fail" answers 503 (overloaded);
//   - "tokens:N" in the last user message sets the input tokens (default 1000; output is 50);
//   - "nousage" in it: the answer carries no usage (no usage chunk, member or event);
//   - "cache:R/W" in it: an Anthropic answer reports R cache reads and W cache writes;
//   - "thoughts:N" in it: a Gemini answer reports N thoughts tokens;
//   - "bytes:N" in it: an OpenAI-chat stream of about N bytes of ordinary chunks (16-byte deltas);
//   - "logprobs": true in an OpenAI-chat request: the answer carries logprobs;
//   - a classifier request (a system message listing "Choices:") answers "code" when the user's
//     message speaks of programming, else "chat".
//
// Latency (off by default; cmd/mockupstream reads MOCK_LATENCY_MS, MOCK_TTFT_MS, MOCK_CHUNKS and
// MOCK_STREAM_MS): a non-stream answer is written after Latency; a stream sends its first event
// after TTFT and then Chunks content pieces spread evenly until StreamDur after the request.
package mock

import (
	"encoding/json"
	"fmt"
	"io"
	"net/http"
	"regexp"
	"strconv"
	"strings"
	"sync/atomic"
	"time"
)

// Upstream counts the calls it answered.
type Upstream struct {
	Calls atomic.Int64
	Fails atomic.Int64
	// Last is the body of the last answered request (tests check what was passed through).
	Last atomic.Value

	Latency   time.Duration // non-stream answer time
	TTFT      time.Duration // time to a stream's first event
	Chunks    int           // content pieces of a stream (0: two)
	StreamDur time.Duration // a stream's whole time
}

// pieces splits the answer into the stream's content pieces.
func (u *Upstream) pieces(answer string) []string {
	if u.Chunks <= 1 {
		return []string{answer[:len(answer)/2], answer[len(answer)/2:]}
	}
	out := make([]string, u.Chunks)
	for i := range out {
		out[i] = "tok "
	}
	out[0] = answer + " "
	return out
}

// pace sleeps before the i-th of n stream events: the first after TTFT, the rest evenly until
// StreamDur.
func (u *Upstream) pace(start time.Time, i, n int) {
	if u.TTFT == 0 && u.StreamDur == 0 {
		return
	}
	at := u.TTFT
	if i > 0 && n > 1 && u.StreamDur > u.TTFT {
		at = u.TTFT + time.Duration(int64(u.StreamDur-u.TTFT)*int64(i)/int64(n-1))
	}
	if d := at - time.Since(start); d > 0 {
		time.Sleep(d)
	}
}

var (
	codeRe  = regexp.MustCompile(`(?i)\b(cod(e|es|ing)|program(s|ming)?|functions?|scripts?|bugs?|debug|compile[rs]?|sql|select|regex|python|javascript|typescript|golang|rust|java|html|css|json|api)\b`)
	tokRe   = regexp.MustCompile(`tokens:(\d+)`)
	cacheRe = regexp.MustCompile(`cache:(\d+)/(\d+)`)
	thinkRe = regexp.MustCompile(`thoughts:(\d+)`)
	bytesRe = regexp.MustCompile(`bytes:(\d+)`)
)

const outTokens = 50

func (u *Upstream) ServeHTTP(w http.ResponseWriter, r *http.Request) {
	if r.URL.Path == "/__calls" {
		fmt.Fprintf(w, `{"calls":%d,"fails":%d}`, u.Calls.Load(), u.Fails.Load())
		return
	}
	if r.URL.Path == "/health" {
		io.WriteString(w, "ok")
		return
	}
	b, _ := io.ReadAll(r.Body)
	var req map[string]any
	if json.Unmarshal(b, &req) != nil {
		http.Error(w, `{"error":{"message":"bad json"}}`, 400)
		return
	}
	model, _ := req["model"].(string)
	stream, _ := req["stream"].(bool)
	anth := strings.HasSuffix(r.URL.Path, "/messages")
	resp := strings.HasSuffix(r.URL.Path, "/responses")
	emb := strings.HasSuffix(r.URL.Path, "/embeddings")
	other := dialectOf(r.URL.Path)
	if !anth && !resp && !emb && other == "" && !strings.HasSuffix(r.URL.Path, "/chat/completions") {
		http.Error(w, `{"error":{"message":"not found"}}`, 404)
		return
	}
	if strings.Contains(model, "fail") {
		u.Fails.Add(1)
		w.Header().Set("content-type", "application/json")
		w.WriteHeader(503)
		if anth {
			io.WriteString(w, `{"type":"error","error":{"type":"overloaded_error","message":"mock overloaded"}}`)
		} else {
			io.WriteString(w, `{"error":{"message":"mock overloaded","type":"server_error","code":"overloaded"}}`)
		}
		return
	}
	u.Calls.Add(1)
	u.Last.Store(string(b))
	if emb {
		u.embeddings(w, req, model)
		return
	}
	if resp {
		text := ""
		switch x := req["input"].(type) {
		case string:
			text = x
		case []any:
			if len(x) > 0 {
				m, _ := x[len(x)-1].(map[string]any)
				text = contentText(m["content"])
			}
		}
		u.responses(w, r, model, text, stream)
		return
	}
	start := time.Now()
	if !stream && u.Latency > 0 {
		time.Sleep(u.Latency)
	}
	if other != "" {
		u.dialect(w, r, other, req, stream, start)
		return
	}
	text, classifier := lastText(req)
	in := 1000
	if m := tokRe.FindStringSubmatch(text); m != nil {
		in, _ = strconv.Atoi(m[1])
	}
	nousage := strings.Contains(text, "nousage")
	answer := "Hello from mock " + model + "."
	if classifier {
		answer = "chat"
		if codeRe.MatchString(text) {
			answer = "code"
		}
	}
	if m := bytesRe.FindStringSubmatch(text); m != nil && stream && !anth {
		n, _ := strconv.Atoi(m[1])
		u.bigStream(w, model, n, in, nousage)
		return
	}
	ps := u.pieces(answer)
	out := outTokens
	anthUsage := func(o int) map[string]any {
		x := map[string]any{"input_tokens": in, "output_tokens": o}
		if m := cacheRe.FindStringSubmatch(text); m != nil {
			cr, _ := strconv.Atoi(m[1])
			cw, _ := strconv.Atoi(m[2])
			x["cache_read_input_tokens"], x["cache_creation_input_tokens"] = cr, cw
		}
		return x
	}
	switch {
	case anth && !stream:
		a := map[string]any{"id": "msg_mock", "type": "message", "role": "assistant", "model": model,
			"content":     []any{map[string]any{"type": "text", "text": answer}},
			"stop_reason": "end_turn", "stop_sequence": nil,
			"usage": anthUsage(out)}
		if nousage {
			delete(a, "usage")
		}
		writeJSON(w, a)
	case anth:
		msg := map[string]any{"id": "msg_mock",
			"type": "message", "role": "assistant", "model": model, "content": []any{}, "stop_reason": nil,
			"stop_sequence": nil, "usage": anthUsage(1)}
		md := map[string]any{"type": "message_delta",
			"delta": map[string]any{"stop_reason": "end_turn", "stop_sequence": nil},
			"usage": map[string]any{"output_tokens": out}}
		if nousage {
			delete(msg, "usage")
			delete(md, "usage")
		}
		evs := []string{
			ev("message_start", map[string]any{"type": "message_start", "message": msg}),
			ev("content_block_start", map[string]any{"type": "content_block_start", "index": 0,
				"content_block": map[string]any{"type": "text", "text": ""}}),
		}
		for _, p := range ps {
			evs = append(evs, ev("content_block_delta", map[string]any{"type": "content_block_delta", "index": 0,
				"delta": map[string]any{"type": "text_delta", "text": p}}))
		}
		evs = append(evs,
			ev("content_block_stop", map[string]any{"type": "content_block_stop", "index": 0}),
			ev("message_delta", md),
			ev("message_stop", map[string]any{"type": "message_stop"}))
		u.sse(w, r, start, evs, 2)
	case !stream:
		choice := map[string]any{"index": 0, "message": map[string]any{"role": "assistant", "content": answer},
			"finish_reason": "stop"}
		if req["logprobs"] == true {
			choice["logprobs"] = map[string]any{"content": []any{map[string]any{"token": "Hello", "logprob": -0.25,
				"bytes": []any{72, 101, 108, 108, 111}, "top_logprobs": []any{}}}, "refusal": nil}
		}
		a := map[string]any{"id": "chatcmpl-mock", "object": "chat.completion", "created": 1, "model": model,
			"choices": []any{choice},
			"usage":   map[string]any{"prompt_tokens": in, "completion_tokens": out, "total_tokens": in + out}}
		if nousage {
			delete(a, "usage")
		}
		writeJSON(w, a)
	default:
		chunk := func(delta map[string]any, finish any) string {
			return data(map[string]any{"id": "chatcmpl-mock", "object": "chat.completion.chunk", "created": 1,
				"model": model, "choices": []any{map[string]any{"index": 0, "delta": delta, "finish_reason": finish}}})
		}
		evs := []string{chunk(map[string]any{"role": "assistant", "content": ""}, nil)}
		for _, p := range ps {
			evs = append(evs, chunk(map[string]any{"content": p}, nil))
		}
		evs = append(evs, chunk(map[string]any{}, "stop"))
		if !nousage {
			evs = append(evs, data(map[string]any{"id": "chatcmpl-mock", "object": "chat.completion.chunk", "created": 1, "model": model,
				"choices": []any{}, "usage": map[string]any{"prompt_tokens": in, "completion_tokens": out,
					"total_tokens": in + out}}))
		}
		evs = append(evs, "data: [DONE]\n\n")
		u.sse(w, r, start, evs, 1)
	}
}

func lastText(req map[string]any) (string, bool) {
	classifier := false
	if s, ok := req["system"].(string); ok && strings.Contains(s, "Choices:") {
		classifier = true
	}
	ms, _ := req["messages"].([]any)
	var last string
	for _, m := range ms {
		mm, _ := m.(map[string]any)
		t := contentText(mm["content"])
		if mm["role"] == "system" && strings.Contains(t, "Choices:") {
			classifier = true
		}
		if mm["role"] == "user" {
			last = t
		}
	}
	return last, classifier
}

func contentText(c any) string {
	switch x := c.(type) {
	case string:
		return x
	case []any:
		var b strings.Builder
		for _, p := range x {
			if pm, ok := p.(map[string]any); ok {
				if t, ok := pm["text"].(string); ok {
					b.WriteString(t)
				}
			}
		}
		return b.String()
	}
	return ""
}

func writeJSON(w http.ResponseWriter, v any) {
	w.Header().Set("content-type", "application/json")
	json.NewEncoder(w).Encode(v)
}

func ev(name string, v any) string {
	b, _ := json.Marshal(v)
	return "event: " + name + "\ndata: " + string(b) + "\n\n"
}

func data(v any) string {
	b, _ := json.Marshal(v)
	return "data: " + string(b) + "\n\n"
}

// sse writes the events, paced: the first `lead` events with the first content piece (at TTFT),
// then one event per step until the last content piece (at StreamDur), the closing ones with it.
func (u *Upstream) sse(w http.ResponseWriter, r *http.Request, start time.Time, events []string, lead int) {
	w.Header().Set("content-type", "text/event-stream")
	w.WriteHeader(200)
	fl, _ := w.(http.Flusher)
	n := len(events) - lead
	for i, e := range events {
		step := i - lead
		if step < 0 {
			step = 0
		}
		if step < n {
			u.pace(start, step, n)
		}
		if r.Context().Err() != nil {
			return
		}
		io.WriteString(w, e)
		if fl != nil && (i >= lead || i == len(events)-1) {
			fl.Flush()
		}
	}
}

// responses answers a Responses API request: a response object, or its SSE events (created,
// output item and text deltas, completed with usage).
func (u *Upstream) responses(w http.ResponseWriter, r *http.Request, model, text string, stream bool) {
	start := time.Now()
	in := 1000
	if m := tokRe.FindStringSubmatch(text); m != nil {
		in, _ = strconv.Atoi(m[1])
	}
	pieces := u.pieces("Hello from mock " + model + ".")
	answer := strings.Join(pieces, "") // the whole text the events end with is what they said before
	msg := func(t string, status string) map[string]any {
		return map[string]any{"type": "message", "id": "msg_mock", "role": "assistant", "status": status,
			"content": []any{map[string]any{"type": "output_text", "text": t, "annotations": []any{}}}}
	}
	usage := map[string]any{"input_tokens": in, "input_tokens_details": map[string]any{"cached_tokens": 0},
		"output_tokens": outTokens, "output_tokens_details": map[string]any{"reasoning_tokens": 0}, "total_tokens": in + outTokens}
	full := map[string]any{"id": "resp_mock", "object": "response", "created_at": 1, "status": "completed", "model": model,
		"output": []any{msg(answer, "completed")}, "usage": usage}
	if strings.Contains(text, "nousage") {
		delete(full, "usage")
	}
	if !stream {
		writeJSON(w, full)
		return
	}
	pending := map[string]any{"id": "resp_mock", "object": "response", "created_at": 1, "status": "in_progress",
		"model": model, "output": []any{}, "usage": nil}
	seq := 0
	e := func(typ string, v map[string]any) string {
		v["type"], v["sequence_number"] = typ, seq
		seq++
		return ev(typ, v)
	}
	evs := []string{
		e("response.created", map[string]any{"response": pending}),
		e("response.in_progress", map[string]any{"response": pending}),
		e("response.output_item.added", map[string]any{"output_index": 0, "item": map[string]any{"type": "message",
			"id": "msg_mock", "role": "assistant", "status": "in_progress", "content": []any{}}}),
		e("response.content_part.added", map[string]any{"item_id": "msg_mock", "output_index": 0, "content_index": 0,
			"part": map[string]any{"type": "output_text", "text": "", "annotations": []any{}}}),
	}
	for _, p := range pieces {
		evs = append(evs, e("response.output_text.delta", map[string]any{"item_id": "msg_mock", "output_index": 0,
			"content_index": 0, "delta": p}))
	}
	evs = append(evs,
		e("response.output_text.done", map[string]any{"item_id": "msg_mock", "output_index": 0, "content_index": 0, "text": answer}),
		e("response.content_part.done", map[string]any{"item_id": "msg_mock", "output_index": 0, "content_index": 0,
			"part": map[string]any{"type": "output_text", "text": answer, "annotations": []any{}}}),
		e("response.output_item.done", map[string]any{"output_index": 0, "item": msg(answer, "completed")}),
		e("response.completed", map[string]any{"response": full}))
	u.sse(w, r, start, evs, 4)
}

// embeddings answers an embeddings request: one vector per input (3 floats, or base64 when asked),
// usage 7 prompt tokens per input unless "tokens:N" is in it.
func (u *Upstream) embeddings(w http.ResponseWriter, req map[string]any, model string) {
	var inputs []string
	switch x := req["input"].(type) {
	case string:
		inputs = []string{x}
	case []any:
		for _, i := range x {
			s, _ := i.(string)
			inputs = append(inputs, s)
		}
	}
	tokens := 0
	data := []any{}
	for i, t := range inputs {
		n := 7
		if m := tokRe.FindStringSubmatch(t); m != nil {
			n, _ = strconv.Atoi(m[1])
		}
		tokens += n
		var vec any = []any{0.125, -0.5, 0.25}
		if req["encoding_format"] == "base64" {
			vec = "AAAAPgAAAL8AAIA+" // the same three float32s, little endian
		}
		data = append(data, map[string]any{"object": "embedding", "index": i, "embedding": vec})
	}
	writeJSON(w, map[string]any{"object": "list", "data": data, "model": model,
		"usage": map[string]any{"prompt_tokens": tokens, "total_tokens": tokens}})
}

// dialectOf names the dialect of a path the core writes, by the path's own form: "generate" for
// Gemini's :generateContent, "apichat" for Ollama's /api/chat, "v2chat" for Cohere's /v2/chat,
// "converse" for Bedrock Converse ("" for any other path).
func dialectOf(path string) string {
	switch {
	case strings.Contains(path, ":generateContent"), strings.Contains(path, ":streamGenerateContent"):
		return "generate"
	case strings.HasSuffix(path, "/api/chat"):
		return "apichat"
	case strings.HasSuffix(path, "/chat"):
		return "v2chat"
	case strings.HasSuffix(path, "/converse"):
		return "converse"
	}
	return ""
}

// dialectText is the last user text of a Gemini (contents/parts), Cohere, Ollama or Converse
// request (messages).
func dialectText(req map[string]any) string {
	if cs, ok := req["contents"].([]any); ok {
		last := ""
		for _, c := range cs {
			cm, _ := c.(map[string]any)
			if cm["role"] == "user" {
				last = contentText(cm["parts"])
			}
		}
		return last
	}
	t, _ := lastText(req)
	return t
}

// dialect answers a Gemini, Cohere, Ollama or Bedrock Converse request: the answer "Hello from
// mock <model>." with its usage in the dialect's own members (Gemini also as an SSE stream).
func (u *Upstream) dialect(w http.ResponseWriter, r *http.Request, d string, req map[string]any, stream bool, start time.Time) {
	text := dialectText(req)
	in := 1000
	if m := tokRe.FindStringSubmatch(text); m != nil {
		in, _ = strconv.Atoi(m[1])
	}
	nousage := strings.Contains(text, "nousage")
	model, _ := req["model"].(string)
	// Gemini and Converse name the model in the path
	if model == "" {
		p := r.URL.Path
		if i := strings.LastIndex(p, "/models/"); i >= 0 {
			model, _, _ = strings.Cut(p[i+len("/models/"):], ":")
		} else if i := strings.LastIndex(p, "/model/"); i >= 0 {
			model, _, _ = strings.Cut(p[i+len("/model/"):], "/")
		}
	}
	answer := "Hello from mock " + model + "."
	out := outTokens
	put := func(a map[string]any, k string, v any) map[string]any {
		if !nousage {
			a[k] = v
		}
		return a
	}
	switch d {
	case "generate":
		um := map[string]any{"promptTokenCount": in, "candidatesTokenCount": out, "totalTokenCount": in + out}
		if m := thinkRe.FindStringSubmatch(text); m != nil {
			th, _ := strconv.Atoi(m[1])
			um["thoughtsTokenCount"], um["totalTokenCount"] = th, in+out+th
		}
		cand := func(t string, finish bool) map[string]any {
			c := map[string]any{"content": map[string]any{"role": "model", "parts": []any{map[string]any{"text": t}}}, "index": 0}
			if finish {
				c["finishReason"] = "STOP"
			}
			return c
		}
		if !strings.Contains(r.URL.Path, ":streamGenerateContent") {
			writeJSON(w, put(map[string]any{"candidates": []any{cand(answer, true)}, "modelVersion": model}, "usageMetadata", um))
			return
		}
		ps := u.pieces(answer)
		var evs []string
		for i, p := range ps {
			c := map[string]any{"candidates": []any{cand(p, i == len(ps)-1)}, "modelVersion": model}
			if i == len(ps)-1 {
				put(c, "usageMetadata", um)
			}
			evs = append(evs, data(c))
		}
		u.sse(w, r, start, evs, 1)
	case "v2chat":
		writeJSON(w, put(map[string]any{"id": "mock", "finish_reason": "COMPLETE",
			"message": map[string]any{"role": "assistant", "content": []any{map[string]any{"type": "text", "text": answer}}}},
			"usage", map[string]any{"billed_units": map[string]any{"input_tokens": in, "output_tokens": out},
				"tokens": map[string]any{"input_tokens": in, "output_tokens": out}}))
	case "apichat":
		a := map[string]any{"model": model, "created_at": "2026-12-10T12:00:00Z",
			"message": map[string]any{"role": "assistant", "content": answer}, "done": true, "done_reason": "stop"}
		put(a, "prompt_eval_count", in)
		put(a, "eval_count", out)
		writeJSON(w, a)
	default: // converse
		writeJSON(w, put(map[string]any{"output": map[string]any{"message": map[string]any{"role": "assistant",
			"content": []any{map[string]any{"text": answer}}}}, "stopReason": "end_turn"},
			"usage", map[string]any{"inputTokens": in, "outputTokens": out, "totalTokens": in + out}))
	}
}

// bigStream is an OpenAI-chat stream of about n bytes of ordinary chunks (each a 16-byte content
// delta, as a provider sends a few tokens at a time), then the finish chunk, the usage chunk (unless
// nousage) and [DONE]: a long stream, never one long line.
func (u *Upstream) bigStream(w http.ResponseWriter, model string, n, in int, nousage bool) {
	w.Header().Set("content-type", "text/event-stream")
	w.WriteHeader(200)
	fl, _ := w.(http.Flusher)
	chunk := `data: {"id":"chatcmpl-mock","object":"chat.completion.chunk","created":1,"model":` + strconv.Quote(model) +
		`,"choices":[{"index":0,"delta":{"content":"lorem ipsum dolo"},"finish_reason":null}]}` + "\n\n"
	var page strings.Builder
	for page.Len() < 64<<10 {
		page.WriteString(chunk)
	}
	p := page.String()
	per := strings.Count(p, "\n\n")
	io.WriteString(w, `data: {"id":"chatcmpl-mock","object":"chat.completion.chunk","created":1,"model":`+strconv.Quote(model)+
		`,"choices":[{"index":0,"delta":{"role":"assistant","content":""},"finish_reason":null}]}`+"\n\n")
	content := 0
	for sent := 0; sent < n; sent += len(p) {
		if _, err := io.WriteString(w, p); err != nil {
			return
		}
		content += per * 16
		if fl != nil && sent%(1<<20) < len(p) {
			fl.Flush()
		}
	}
	io.WriteString(w, data(map[string]any{"id": "chatcmpl-mock", "object": "chat.completion.chunk", "created": 1, "model": model,
		"choices": []any{map[string]any{"index": 0, "delta": map[string]any{}, "finish_reason": "stop"}}}))
	if !nousage {
		io.WriteString(w, data(map[string]any{"id": "chatcmpl-mock", "object": "chat.completion.chunk", "created": 1, "model": model,
			"choices": []any{}, "usage": map[string]any{"prompt_tokens": in, "completion_tokens": (content + 3) / 4,
				"total_tokens": in + (content+3)/4}}))
	}
	io.WriteString(w, "data: [DONE]\n\n")
	if fl != nil {
		fl.Flush()
	}
}
