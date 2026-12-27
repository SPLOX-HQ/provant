package gateway_test

import (
	"crypto/rand"
	"encoding/base64"
	"encoding/json"
	"fmt"
	"io"
	"math/big"
	"net/http"
	"net/http/httptest"
	"os"
	"path/filepath"
	"strings"
	"sync"
	"testing"
	"time"

	"github.com/SPLOX-HQ/provant/internal/gateway"
	"github.com/SPLOX-HQ/provant/internal/store"
)

type turnJSON = map[string]any

func turnEncode(v any) string {
	b, err := json.Marshal(v)
	if err != nil {
		panic(err)
	}
	return string(b)
}
func turnWrite(t *testing.T, path, data string) {
	t.Helper()
	if err := os.WriteFile(path, []byte(data), 0600); err != nil {
		t.Fatal(err)
	}
}
func turnRead(t *testing.T, path string) turnJSON {
	t.Helper()
	b, err := os.ReadFile(path)
	if err != nil {
		t.Fatal(err)
	}
	var m turnJSON
	if err = json.Unmarshal(b, &m); err != nil {
		t.Fatal(err)
	}
	return m
}

type turnRig struct {
	*env
	auth, other, east string
	mu                sync.Mutex
	calls             []turnJSON
	decisions         int
}

func newTurnRig(t *testing.T) *turnRig {
	t.Helper()
	dir := t.TempDir()
	key := filepath.Join(dir, "history.key")
	raw := make([]byte, 32)
	rand.Read(raw)
	turnWrite(t, key, base64.StdEncoding.EncodeToString(raw))
	cfg := turnRead(t, "testdata/e2e.json")
	cfg["history"] = turnJSON{"routes": []string{"smart", "other"}, "key_file": key, "ttl_seconds": 86400}
	c := cfg["config"].(turnJSON)
	c["providers"] = turnJSON{"west": turnJSON{"module": "responses/openai", "url": "MOCK_URL/v1", "key": "mock"}}
	c["deployments"] = []any{turnJSON{"model": "small", "provider": "west", "name": "alpha", "issuer": "west", "account_bound": true}}
	direct := turnJSON{"strategy": turnJSON{"deployment": "west/alpha"}, "on": []string{"overloaded"}}
	c["routes"] = turnJSON{"smart": direct, "other": direct}
	c["keys"] = turnJSON{appKey: turnJSON{"routes": []string{"smart", "other"}}}
	bill := cfg["billing"].(turnJSON)
	bill["unit"] = "usd"
	bill["prices"] = turnJSON{"routes": turnJSON{"smart": turnJSON{"tokens": turnJSON{"in": 1, "out": 2, "cache_read": 1, "cache_write": 1}}}}
	fixture := filepath.Join(dir, "fixture.json")
	turnWrite(t, fixture, turnEncode(cfg))
	e := setupWith(t, fixture)
	keyFor := func(user string) string {
		e.mustAdmin("POST", "/v1/admin/users", turnJSON{"id": user, "plan": "pro"}, 201)
		return "Bearer " + e.vkey(turnJSON{"user": user, "name": "client"})["key"].(string)
	}
	h := &turnRig{env: e, auth: keyFor("owner"), other: keyFor("guest")}
	h.east = "east" + strings.ToLower(rand.Text()[:10])
	handler := http.HandlerFunc(h.mock)
	e.override.Store(&handler)
	return h
}

// route points route smart at target and reloads. The first call adds deployment B to the config, a
// deployment of its own and not another name for A.
func (h *turnRig) route(target string) {
	cfg := turnRead(h.t, h.cfg)
	c := cfg["config"].(turnJSON)
	p := c["providers"].(turnJSON)
	if p[h.east] == nil {
		p[h.east] = turnJSON{"module": "anthropic/anthropic", "url": h.upURL, "key": "mock"}
		c["deployments"] = append(c["deployments"].([]any), turnJSON{"model": "big", "provider": h.east, "name": "beta", "issuer": h.east, "account_bound": true})
	}
	a, b := turnJSON{"deployment": "west/alpha"}, turnJSON{"deployment": h.east + "/beta"}
	strategy := map[string]turnJSON{"A": a, "B": b, "decide": {"decision_model": "router", "choices": turnJSON{"code": a, "chat": b}, "otherwise": []any{a}}}[target]
	c["routes"].(turnJSON)["smart"].(turnJSON)["strategy"] = strategy
	turnWrite(h.t, h.cfg, turnEncode(cfg))
	h.mustAdmin("POST", "/v1/admin/reload", nil, 200)
}

func (h *turnRig) restart() {
	h.gw.Close()
	h.srv.Close()
	h.st.Close()
	st, err := store.Open(h.dbURL)
	if err != nil {
		h.t.Fatal(err)
	}
	h.st = st
	s, err := gateway.New(h.cfg, st, adminToken, func() time.Time { return time.Unix(h.clock.Load(), 0) })
	if err != nil {
		h.t.Fatal(err)
	}
	h.srv = s
	h.t.Cleanup(s.Close)
	h.gw = httptest.NewServer(s.Handler())
	h.t.Cleanup(h.gw.Close)
}

func turnAbsent(t *testing.T, s string, values ...string) {
	t.Helper()
	for _, v := range values {
		if strings.Contains(s, v) {
			t.Errorf("unexpected %q", v)
		}
	}
}
func turnPublic(t *testing.T, s string) {
	t.Helper()
	turnAbsent(t, s, "private-", "rs_hidden", "encrypted_content", "provant:", `"parts"`, "provant.parts", `"signature"`, `"reasoning_content"`, "resp_remote")
}

func (h *turnRig) mock(w http.ResponseWriter, r *http.Request) {
	var q turnJSON
	if err := json.NewDecoder(r.Body).Decode(&q); err != nil {
		h.t.Error(err)
		w.WriteHeader(400)
		return
	}
	h.mu.Lock()
	defer h.mu.Unlock()
	raw := turnEncode(q)
	turnAbsent(h.t, raw, "previous_response_id", "resp_pv_", "chatcmpl-pv-", `"provant"`, "provant:")
	if r.Header.Get("X-Provant-Parent") != "" {
		h.t.Error("parent header forwarded")
	}
	w.Header().Set("Content-Type", "application/json")
	if q["model"] == "classifier-model" {
		h.decisions++
		turnPublic(h.t, raw)
		choice := "code"
		if h.decisions%2 == 0 {
			choice = "chat"
		}
		fmt.Fprintf(w, `{"id":"pick","object":"chat.completion","model":"classifier-model","choices":[{"index":0,"message":{"role":"assistant","content":%q},"finish_reason":"stop"}],"usage":{"prompt_tokens":1,"completion_tokens":1,"total_tokens":2}}`, choice)
		return
	}
	h.calls = append(h.calls, q)
	n := len(h.calls)
	text := fmt.Sprintf("answer-%d", n)
	if strings.Contains(raw, "twin-root") {
		text = "same-answer"
	}
	stream := q["stream"] == true
	if stream {
		w.Header().Set("Content-Type", "text/event-stream")
	}
	switch r.URL.Path {
	case "/v1/responses":
		turnAbsent(h.t, raw, "private-b-")
		turnNative(w, n, text, stream, strings.Contains(raw, "ask-tool") && !strings.Contains(raw, "function_call_output"))
	case "/v1/messages":
		turnAbsent(h.t, raw, "private-a-", "rs_hidden")
		turnMessages(w, n, text, stream)
	default:
		h.t.Errorf("unexpected endpoint %s", r.URL.Path)
		w.WriteHeader(404)
	}
}

func turnReason(n int) turnJSON {
	return turnJSON{"type": "reasoning", "id": fmt.Sprintf("rs_hidden%d", n), "summary": []any{}, "encrypted_content": fmt.Sprintf("private-a-%d+/=", n)}
}
func turnNative(w http.ResponseWriter, n int, text string, stream, tool bool) {
	reason := turnReason(n)
	msg := turnJSON{"type": "message", "id": fmt.Sprintf("msg_%d", n), "role": "assistant", "phase": "final_answer", "status": "completed", "content": []any{turnJSON{"type": "output_text", "text": text, "annotations": []any{}}}}
	if tool {
		msg = turnJSON{"type": "function_call", "id": "fc_1", "call_id": "call_17", "name": "lookup", "arguments": `{"x":7}`, "status": "completed"}
	}
	full := turnJSON{"id": "resp_remote", "object": "response", "created_at": 1, "status": "completed", "model": "alpha", "output": []any{reason, msg}, "usage": turnJSON{"input_tokens": 10, "output_tokens": 4, "total_tokens": 14}}
	if !stream {
		io.WriteString(w, turnEncode(full))
		return
	}
	var b sseBuilder
	b.ev("response.created", turnJSON{"response": turnJSON{"id": "resp_remote", "object": "response", "status": "in_progress", "output": []any{}}})
	b.ev("response.output_item.added", turnJSON{"output_index": 0, "item": turnJSON{"type": "reasoning", "id": reason["id"], "summary": []any{}}})
	b.ev("response.output_item.done", turnJSON{"output_index": 0, "item": reason})
	if tool {
		b.ev("response.output_item.added", turnJSON{"output_index": 1, "item": turnJSON{"type": "function_call", "id": msg["id"], "call_id": msg["call_id"], "name": msg["name"], "arguments": "", "status": "in_progress"}})
		b.ev("response.function_call_arguments.delta", turnJSON{"output_index": 1, "item_id": msg["id"], "delta": msg["arguments"]})
		b.ev("response.function_call_arguments.done", turnJSON{"output_index": 1, "item_id": msg["id"], "arguments": msg["arguments"]})
	} else {
		b.ev("response.output_item.added", turnJSON{"output_index": 1, "item": turnJSON{"type": "message", "id": msg["id"], "role": "assistant", "status": "in_progress", "content": []any{}}})
		b.ev("response.output_text.delta", turnJSON{"output_index": 1, "item_id": msg["id"], "content_index": 0, "delta": text})
	}
	b.ev("response.output_item.done", turnJSON{"output_index": 1, "item": msg})
	b.ev("response.completed", turnJSON{"response": full})
	io.WriteString(w, b.String())
}

func turnThinking(n int) turnJSON {
	return turnJSON{"type": "thinking", "thinking": fmt.Sprintf("private-b-thought-%d", n), "signature": fmt.Sprintf("private-b-sign-%d+/=", n)}
}
func turnMessages(w http.ResponseWriter, n int, text string, stream bool) {
	thought := turnThinking(n)
	msg := turnJSON{"type": "message", "id": "m_1", "role": "assistant", "model": "beta", "stop_reason": "end_turn", "usage": turnJSON{"input_tokens": 10, "output_tokens": 4}, "content": []any{thought, turnJSON{"type": "text", "text": text}}}
	if !stream {
		io.WriteString(w, turnEncode(msg))
		return
	}
	var b sseBuilder
	msg["content"] = []any{}
	msg["stop_reason"] = nil
	msg["usage"] = turnJSON{"input_tokens": 10, "output_tokens": 0}
	b.ev("message_start", turnJSON{"message": msg})
	b.ev("content_block_start", turnJSON{"index": 0, "content_block": turnJSON{"type": "thinking", "thinking": "", "signature": ""}})
	b.ev("content_block_delta", turnJSON{"index": 0, "delta": turnJSON{"type": "thinking_delta", "thinking": thought["thinking"]}})
	b.ev("content_block_delta", turnJSON{"index": 0, "delta": turnJSON{"type": "signature_delta", "signature": thought["signature"]}})
	b.ev("content_block_stop", turnJSON{"index": 0})
	b.ev("content_block_start", turnJSON{"index": 1, "content_block": turnJSON{"type": "text", "text": ""}})
	b.ev("content_block_delta", turnJSON{"index": 1, "delta": turnJSON{"type": "text_delta", "text": text}})
	b.ev("content_block_stop", turnJSON{"index": 1})
	b.ev("message_delta", turnJSON{"delta": turnJSON{"stop_reason": "end_turn"}, "usage": turnJSON{"output_tokens": 4}})
	b.ev("message_stop", turnJSON{})
	io.WriteString(w, b.String())
}

func (h *turnRig) snapshot() ([]turnJSON, int) {
	h.mu.Lock()
	defer h.mu.Unlock()
	return append([]turnJSON(nil), h.calls...), h.decisions
}
func (h *turnRig) send(q turnJSON, auth, parent string) resp {
	path := "/v1/responses"
	headers := map[string]string{"Authorization": auth}
	if q["messages"] != nil {
		path = "/v1/chat/completions"
		if parent != "" {
			headers["X-Provant-Parent"] = parent
		}
	} else if parent != "" {
		q["previous_response_id"] = parent
	}
	r := h.do("POST", path, q, headers)
	turnPublic(h.t, r.Raw)
	if r.Status == 200 {
		turnAbsent(h.t, r.Raw, `"provant"`)
	}
	return r
}
func (h *turnRig) next(q turnJSON, parent, want string) string {
	h.t.Helper()
	r := h.send(q, h.auth, parent)
	if r.Status != 200 {
		h.t.Fatalf("HTTP %d: %s", r.Status, r.Raw)
	}
	body := r.Body
	prefix := "resp_pv_"
	if q["messages"] != nil {
		prefix = "chatcmpl-pv-"
	}
	if q["stream"] == true {
		var created, delta string
		completed := 0
		for _, line := range strings.Split(r.Raw, "\n") {
			if !strings.HasPrefix(line, "data:") {
				continue
			}
			var event turnJSON
			if json.Unmarshal([]byte(strings.TrimSpace(line[5:])), &event) != nil {
				continue
			}
			obj, _ := event["response"].(turnJSON)
			switch event["type"] {
			case "response.created":
				created, _ = obj["id"].(string)
			case "response.output_text.delta":
				delta += fmt.Sprint(event["delta"])
			case "response.completed":
				body = obj
				completed++
			}
		}
		if completed != 1 || created != body["id"] || delta != want {
			h.t.Fatalf("bad Responses stream: %s", r.Raw)
		}
	}
	id, _ := body["id"].(string)
	if !strings.HasPrefix(id, prefix) || len(id) == len(prefix) || id == parent || !strings.Contains(turnEncode(body), want) {
		h.t.Fatalf("bad managed reply: %s", r.Raw)
	}
	return id
}

func turnRequest(text string) turnJSON { return respBody("smart", text, turnJSON{"store": true}) }

func turnOrder(t *testing.T, v any, markers ...string) {
	t.Helper()
	raw := turnEncode(v)
	rest := raw
	for _, s := range markers {
		_, tail, ok := strings.Cut(rest, s)
		if !ok || strings.Count(raw, s) != 1 {
			t.Fatalf("missing, repeated or misplaced %q in %s", s, raw)
		}
		rest = tail
	}
}

func TestTurnsResponsesRestart(t *testing.T) {
	for _, stream := range []bool{false, true} {
		t.Run(fmt.Sprintf("stream=%t", stream), func(t *testing.T) {
			h := newTurnRig(t)
			if stream {
				h.route("decide")
			}
			parent := ""
			seen := map[string]bool{}
			for i, model := range []string{"alpha", "beta", "alpha", "beta"} {
				if i == 2 {
					h.restart()
				}
				if !stream && i > 0 {
					h.route([]string{"A", "B"}[i%2])
				}
				q := turnRequest(fmt.Sprintf("prompt-%d", i+1))
				q["stream"] = stream
				q["reasoning"] = turnJSON{"effort": "medium"}
				id := h.next(q, parent, fmt.Sprintf("answer-%d", i+1))
				if seen[id] {
					t.Fatal("reused response id")
				}
				seen[id] = true
				calls, decisions := h.snapshot()
				if len(calls) != i+1 || calls[i]["model"] != model || (calls[i]["stream"] == true) != stream || stream && decisions != i+1 {
					t.Fatalf("turn %d: wrong target, stream or call count: %v (%d decisions)", i+1, calls, decisions)
				}
				wire := calls[i]
				if model == "beta" && strings.Contains(turnEncode(wire["thinking"]), "disabled") {
					t.Error("reasoning disabled")
				}
				if model == "alpha" && wire["store"] != false {
					t.Error("managed native request must set store:false")
				}
				switch i {
				case 0:
					turnOrder(t, wire["input"], "prompt-1")
				case 1:
					turnOrder(t, wire["messages"], "prompt-1", "answer-1", "prompt-2")
				case 2:
					turnOrder(t, wire["input"], "prompt-1", turnEncode(turnReason(1)), "answer-1", "prompt-2", "answer-2", "prompt-3")
					if !strings.Contains(turnEncode(wire["input"]), `"phase":"final_answer"`) {
						t.Error("missing original message phase")
					}
				case 3:
					turnOrder(t, wire["messages"], "prompt-1", "answer-1", "prompt-2", turnEncode(turnThinking(2)), "answer-2", "prompt-3", "answer-3", "prompt-4")
				}
				var chargeN, chargeD, gotParent string
				var payload []byte
				err := h.st.DB.QueryRow(`SELECT charge_num, charge_den, parent_id, payload FROM ledger JOIN conversation_turns USING(request_id) WHERE route='smart' AND response_id=$1`, id).Scan(&chargeN, &chargeD, &gotParent, &payload)
				if err != nil {
					t.Fatal(err)
				}
				charge, ok := new(big.Rat).SetString(chargeN + "/" + chargeD)
				if !ok || charge.Cmp(big.NewRat(18, 1000000)) != 0 || gotParent != parent {
					t.Fatalf("charge %s/%s parent %q, want $0.000018 parent %q", chargeN, chargeD, gotParent, parent)
				}
				turnAbsent(t, string(payload), "private-", "prompt-", "answer-")
				parent = id
			}
		})
	}
}

func (h *turnRig) reject(q turnJSON, auth, parent string) resp {
	h.t.Helper()
	before, d := h.snapshot()
	r := h.send(q, auth, parent)
	after, d2 := h.snapshot()
	if r.Status < 400 || r.Status >= 500 || len(after) != len(before) || d2 != d {
		h.t.Fatalf("expected local 4xx without upstream traffic, got %d: %s", r.Status, r.Raw)
	}
	return r
}

func TestTurnsChat(t *testing.T) {
	h := newTurnRig(t)
	id := h.next(chatBody("smart", "first-question", turnJSON{"store": true}), "", "answer-1")
	full := chatBody("smart", "ignored", nil)
	assistant := turnJSON{"role": "assistant", "content": "wrong-answer"}
	full["messages"] = []any{turnJSON{"role": "user", "content": "first-question"}, assistant, turnJSON{"role": "user", "content": "next-question"}}
	h.reject(full, h.auth, id)
	assistant["content"] = "answer-1"
	child := h.next(full, id, "answer-2")
	h.next(chatBody("smart", "last-question", nil), child, "answer-3")
	calls, _ := h.snapshot()
	if len(calls) != 3 {
		t.Fatal("wrong chat request count")
	}
	turnOrder(t, calls[1]["input"], "first-question", turnEncode(turnReason(1)), "answer-1", "next-question")
	turnOrder(t, calls[2]["input"], "first-question", turnEncode(turnReason(1)), "answer-1", "next-question", turnEncode(turnReason(2)), "answer-2", "last-question")
}

func TestTurnsBranches(t *testing.T) {
	h := newTurnRig(t)
	first := h.next(turnRequest("twin-root"), "", "same-answer")
	second := h.next(turnRequest("twin-root"), "", "same-answer")
	if first == second {
		t.Fatal("identical visible turns shared a handle")
	}
	left := h.next(turnRequest("left-child"), first, "same-answer")
	right := h.next(turnRequest("right-child"), first, "same-answer")
	if left == right {
		t.Fatal("sibling ids collided")
	}
	h.next(turnRequest("other-child"), second, "same-answer")
	h.next(turnRequest("follow-left"), left, "same-answer")
	calls, _ := h.snapshot()
	if len(calls) != 6 {
		t.Fatal("wrong branch request count")
	}
	turnAbsent(t, turnEncode(calls[1]), "private-a-", "same-answer")
	turnOrder(t, calls[3], turnEncode(turnReason(1)), "right-child")
	turnAbsent(t, turnEncode(calls[3]), "left-child", "private-a-3", "private-a-2")
	turnOrder(t, calls[4], turnEncode(turnReason(2)), "other-child")
	turnAbsent(t, turnEncode(calls[4]), "private-a-1")
	turnOrder(t, calls[5], turnEncode(turnReason(1)), "left-child", turnEncode(turnReason(3)), "follow-left")
	turnAbsent(t, turnEncode(calls[5]), "right-child", "other-child", "private-a-4", "private-a-5")
}

// TestTurnsClientCompaction: a client that compacts a conversation names only the unchanged prefix
// by id, and sends the replacement as ordinary public input, including a verbatim visible tail.
func TestTurnsClientCompaction(t *testing.T) {
	h := newTurnRig(t)
	prefix := h.next(turnRequest("shared-start"), "", "answer-1")
	h.route("B")
	middle := h.next(turnRequest("discard-detail"), prefix, "answer-2")
	original := h.next(turnRequest("tail-question"), middle, "answer-3")
	q := turnRequest("")
	q["input"] = []any{
		turnJSON{"role": "user", "content": "client-summary"},
		turnJSON{"role": "user", "content": "tail-question"},
		turnJSON{"role": "assistant", "content": "answer-3"},
		turnJSON{"role": "user", "content": "compact-question"},
	}
	compact := h.next(q, prefix, "answer-4")
	h.restart()
	h.next(turnRequest("compact-followup"), compact, "answer-5")
	h.next(turnRequest("original-followup"), original, "answer-6")
	calls, _ := h.snapshot()
	if len(calls) != 6 {
		t.Fatalf("got %d requests, want 6", len(calls))
	}
	markers := []string{"shared-start", "answer-1", "client-summary", "tail-question", "answer-3", "compact-question"}
	turnOrder(t, calls[3]["messages"], markers...)
	turnOrder(t, calls[4]["messages"], append(markers, turnEncode(turnThinking(4)), "answer-4", "compact-followup")...)
	for _, wire := range calls[3:5] {
		turnAbsent(t, turnEncode(wire), "discard-detail", "answer-2", "private-b-thought-2", "private-b-sign-2", "private-b-thought-3", "private-b-sign-3")
	}
	turnOrder(t, calls[5]["messages"], "shared-start", "answer-1", "discard-detail", turnEncode(turnThinking(2)), "answer-2", "tail-question", turnEncode(turnThinking(3)), "answer-3", "original-followup")
	turnAbsent(t, turnEncode(calls[5]), "client-summary", "compact-question", "answer-4", "compact-followup", "answer-5", "private-b-sign-4", "private-b-sign-5")
}

func TestTurnsEditFirstMessage(t *testing.T) {
	h := newTurnRig(t)
	original := h.next(turnRequest("draft-first"), "", "answer-1")
	// Editing the first message has no unchanged parent, even when the
	// client replays the same visible assistant reply.
	q := turnRequest("")
	q["input"] = []any{
		turnJSON{"role": "user", "content": "revised-first"},
		turnJSON{"role": "assistant", "content": "answer-1"},
		turnJSON{"role": "user", "content": "revised-next"},
	}
	edited := h.next(q, "", "answer-2")
	if edited == original {
		t.Fatal("edited root reused original ID")
	}
	h.restart()
	h.next(turnRequest("revised-followup"), edited, "answer-3")
	h.next(turnRequest("draft-followup"), original, "answer-4")
	calls, _ := h.snapshot()
	if len(calls) != 4 {
		t.Fatalf("got %d requests, want 4", len(calls))
	}
	turnOrder(t, calls[1]["input"], "revised-first", "answer-1", "revised-next")
	turnOrder(t, calls[2]["input"], "revised-first", "answer-1", "revised-next", turnEncode(turnReason(2)), "answer-2", "revised-followup")
	for _, wire := range calls[1:3] {
		turnAbsent(t, turnEncode(wire), "draft-first", "private-a-1", "rs_hidden1")
	}
	turnOrder(t, calls[3]["input"], "draft-first", turnEncode(turnReason(1)), "answer-1", "draft-followup")
	turnAbsent(t, turnEncode(calls[3]), "revised-", "answer-2", "answer-3", "private-a-2", "private-a-3")
}

func TestTurnsIsolation(t *testing.T) {
	h := newTurnRig(t)
	id := h.next(turnRequest("only-owner"), "", "answer-1")
	attempt := func() turnJSON { q := turnRequest("continue"); q["user"] = "owner"; return q }
	foreign := h.reject(attempt(), h.other, id)
	unknown := h.reject(attempt(), h.other, "resp_pv_"+strings.Repeat("z", len(id)-len("resp_pv_")))
	if foreign.Status != unknown.Status || errCode(foreign) != errCode(unknown) {
		t.Error("foreign and missing history are distinguishable")
	}
	turnAbsent(t, foreign.Raw, "only-owner", "answer-1")
	wrong := attempt()
	wrong["model"] = "other"
	h.reject(wrong, h.auth, id)
	h.reject(attempt(), h.auth, "resp_external")
	h.reject(respBody("smart", "next", turnJSON{"store": false}), h.auth, id)
	// Corrupt an ancestor, not the handle named by the request.
	child := h.next(turnRequest("second"), id, "answer-2")
	var payload []byte
	if err := h.st.DB.QueryRow(`SELECT payload FROM conversation_turns WHERE response_id=$1`, id).Scan(&payload); err != nil {
		t.Fatal(err)
	}
	if len(payload) == 0 {
		t.Fatal("empty payload")
	}
	payload[len(payload)-1] ^= 1
	if _, err := h.st.DB.Exec(`UPDATE conversation_turns SET payload=$1 WHERE response_id=$2`, payload, id); err != nil {
		t.Fatal(err)
	}
	h.restart()
	corrupt := h.reject(attempt(), h.auth, child)
	turnAbsent(t, corrupt.Raw, "only-owner", "answer-1", "answer-2")
}

func TestTurnsNoConsent(t *testing.T) {
	h := newTurnRig(t)
	for i, extra := range []turnJSON{nil, {"store": false}, {"store": false, "stream": true}} {
		if i == 2 {
			h.route("B")
			h.restart()
		}
		r := h.do("POST", "/v1/responses", respBody("smart", "no-save", extra), map[string]string{"Authorization": h.auth})
		if r.Status != 200 || strings.Contains(r.Raw, "resp_pv_") || i == 2 && !strings.Contains(r.Raw, "response.completed") {
			t.Fatalf("unexpected opt-out result: %d %v", r.Status, r.Body["id"])
		}
	}
	var count int
	if err := h.st.DB.QueryRow(`SELECT count(*) FROM conversation_turns`).Scan(&count); err != nil {
		t.Fatal(err)
	}
	if count != 0 {
		t.Fatalf("persisted %d turns without consent", count)
	}
}

func TestTurnsRejectPrivateInput(t *testing.T) {
	h := newTurnRig(t)
	q := chatBody("smart", "new", turnJSON{"store": true})
	q["messages"] = []any{turnJSON{"role": "assistant", "content": "fake", "provant": turnJSON{"parts": []any{turnReason(7)}, "route": "smart"}}, turnJSON{"role": "user", "content": "new"}}
	h.reject(q, h.auth, "")
	r := turnRequest("new")
	r["input"] = []any{turnReason(7), turnJSON{"role": "user", "content": "new"}}
	h.reject(r, h.auth, "")
}

func TestTurnsToolLoop(t *testing.T) {
	h := newTurnRig(t)
	tools := []any{turnJSON{"type": "function", "name": "lookup", "parameters": turnJSON{"type": "object", "properties": turnJSON{"x": turnJSON{"type": "integer"}}}}}
	q := turnRequest("ask-tool")
	q["tools"] = tools
	id := h.next(q, "", "call_17")
	result := turnRequest("")
	result["tools"] = tools
	result["input"] = []any{turnJSON{"type": "function_call_output", "call_id": "call_17", "output": "lookup-result"}}
	// B is the only allowed deployment. It cannot finish A's open loop.
	h.route("B")
	h.reject(result, h.auth, id)
	h.route("A")
	child := h.next(result, id, "answer-2")
	h.route("B")
	h.next(respBody("smart", "after-tool", turnJSON{"tools": tools, "store": true}), child, "answer-3")
	calls, _ := h.snapshot()
	if len(calls) != 3 {
		t.Fatal("wrong tool request count")
	}
	turnOrder(t, calls[1]["input"], "ask-tool", turnEncode(turnReason(1)), "lookup-result")
	turnOrder(t, calls[2]["messages"], "ask-tool", "lookup-result", "answer-2", "after-tool")
	for _, v := range []any{calls[1]["input"], calls[2]["messages"]} {
		s := turnEncode(v)
		if strings.Count(s, "call_17") != 2 || !strings.Contains(s, `"name":"lookup"`) || !strings.Contains(strings.ReplaceAll(s, `\"`, `"`), `"x":7`) {
			t.Fatalf("lost tool call/result: %s", s)
		}
	}
}

// TestTurnsAccountBoundary: the protocol and the model stay the same, only the account changes.
func TestTurnsAccountBoundary(t *testing.T) {
	h := newTurnRig(t)
	root := h.next(turnRequest("account-one"), "", "answer-1")
	original := turnRead(t, h.cfg)
	rotated := turnRead(t, h.cfg)
	key := filepath.Join(t.TempDir(), "replacement.key")
	turnWrite(t, key, rand.Text())
	rotated["secrets"].(turnJSON)["mock"] = key
	turnWrite(t, h.cfg, turnEncode(rotated))
	h.mustAdmin("POST", "/v1/admin/reload", nil, 200)
	child := h.next(turnRequest("account-two"), root, "answer-2")
	turnWrite(t, h.cfg, turnEncode(original))
	h.mustAdmin("POST", "/v1/admin/reload", nil, 200)
	h.next(turnRequest("account-back"), child, "answer-3")
	calls, _ := h.snapshot()
	if len(calls) != 3 {
		t.Fatal("wrong account request count")
	}
	turnOrder(t, calls[1]["input"], "account-one", "answer-1", "account-two")
	turnAbsent(t, turnEncode(calls[1]), "private-a-1", "rs_hidden1")
	turnOrder(t, calls[2]["input"], "account-one", turnEncode(turnReason(1)), "answer-1", "account-two", "answer-2", "account-back")
	turnAbsent(t, turnEncode(calls[2]), "private-a-2", "rs_hidden2")
}

// TestTurnsClientCompactionToolPair: a client that replaces the beginning starts a new conversation.
// The completed tool exchange is kept as a unit, the private items of its earlier context are not.
func TestTurnsClientCompactionToolPair(t *testing.T) {
	h := newTurnRig(t)
	tools := []any{turnJSON{"type": "function", "name": "lookup", "parameters": turnJSON{"type": "object", "properties": turnJSON{"x": turnJSON{"type": "integer"}}}}}
	ask := func(input any, parent, want string) string {
		t.Helper()
		q := turnRequest("")
		q["input"] = input
		q["tools"] = tools
		return h.next(q, parent, want)
	}
	start := ask("old-detail", "", "answer-1")
	call := ask("ask-tool", start, "call_17")
	result := turnJSON{"type": "function_call_output", "call_id": "call_17", "output": "lookup-result"}
	original := ask([]any{result}, call, "answer-3")
	compact := ask([]any{
		turnJSON{"role": "user", "content": "short-summary"},
		turnJSON{"role": "user", "content": "ask-tool"},
		turnJSON{"type": "function_call", "call_id": "call_17", "name": "lookup", "arguments": `{"x":7}`},
		result,
		turnJSON{"role": "assistant", "content": "answer-3"},
		turnJSON{"role": "user", "content": "compact-next"},
	}, "", "answer-4")
	h.restart()
	ask("compact-again", compact, "answer-5")
	ask("old-again", original, "answer-6")
	calls, _ := h.snapshot()
	if len(calls) != 6 {
		t.Fatalf("got %d requests, want 6", len(calls))
	}
	for _, wire := range calls[3:] {
		items, _ := wire["input"].([]any)
		var kinds []string
		for _, item := range items {
			obj, _ := item.(turnJSON)
			switch obj["type"] {
			case "function_call", "function_call_output":
				if obj["call_id"] != "call_17" {
					t.Fatalf("changed tool ID: %v", obj)
				}
				if obj["type"] == "function_call" {
					var args turnJSON
					raw, _ := obj["arguments"].(string)
					if obj["name"] != "lookup" || json.Unmarshal([]byte(raw), &args) != nil || args["x"] != float64(7) {
						t.Fatalf("changed call: %v", obj)
					}
				} else if obj["output"] != "lookup-result" {
					t.Fatalf("changed result: %v", obj)
				}
				kinds = append(kinds, obj["type"].(string))
			}
		}
		if strings.Join(kinds, ",") != "function_call,function_call_output" {
			t.Fatalf("broken tool pair: %v", items)
		}
	}
	for _, wire := range calls[3:5] {
		turnOrder(t, wire["input"], "short-summary", "ask-tool", `"name":"lookup"`, "lookup-result", "answer-3", "compact-next")
		turnAbsent(t, turnEncode(wire), "old-detail", "answer-1", "private-a-1", "private-a-2", "private-a-3", "rs_hidden1", "rs_hidden2", "rs_hidden3")
	}
	turnOrder(t, calls[4]["input"], "compact-next", turnEncode(turnReason(4)), "answer-4", "compact-again")
	turnOrder(t, calls[5]["input"], "old-detail", turnEncode(turnReason(1)), "answer-1", "ask-tool", turnEncode(turnReason(2)), `"name":"lookup"`, "lookup-result", turnEncode(turnReason(3)), "answer-3", "old-again")
	turnAbsent(t, turnEncode(calls[5]), "short-summary", "compact-next", "compact-again", "private-a-4", "private-a-5")
}
