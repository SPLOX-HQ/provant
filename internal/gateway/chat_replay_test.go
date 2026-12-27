package gateway_test

import (
	"encoding/json"
	"fmt"
	"io"
	"net/http"
	"strings"
	"testing"
)

const replayPath = "/v1/chat/completions"

func (h *turnRig) enableReplay(mode string) {
	h.t.Helper()
	cfg := turnRead(h.t, h.cfg)
	cfg["history"].(turnJSON)["chat_replay"] = mode
	turnWrite(h.t, h.cfg, turnEncode(cfg))
	h.mustAdmin("POST", "/v1/admin/reload", nil, 200)
}

func (h *turnRig) replay(q turnJSON, auth, parent, want string) resp {
	h.t.Helper()
	before, decisions := h.snapshot()
	r := h.do("POST", replayPath, q, map[string]string{"Authorization": auth, "X-Provant-Replay": parent})
	code := 400
	if want == "hit" || want == "new" {
		code = 200
	}
	if got := r.Header.Get("X-Provant-Replay-Status"); got != want || r.Status != code {
		h.t.Fatalf("replay: got %d %q, want %d %q: %s", r.Status, got, code, want, r.Raw)
	}
	turnAbsent(h.t, r.Raw, `"seal"`, `"signature"`, `"parts"`, `"encrypted_content"`, "private-b-sign-", "private-a-", "rs_hidden", "signed-call-")
	if code == 400 {
		after, d := h.snapshot()
		if len(after) != len(before) || d != decisions {
			h.t.Fatal("replay rejection reached upstream")
		}
	} else {
		turnAbsent(h.t, r.Raw, `"provant"`)
		if r.Header.Get("Cache-Control") != "no-store" {
			h.t.Error("cacheable completion")
		}
	}
	return r
}

// Assemble only what an SDK sees. The two reasoning aliases name one string.
func sdkReply(t *testing.T, r resp, stream bool) (string, turnJSON) {
	t.Helper()
	m := message(t, r.Raw, stream)
	id, _ := r.Body["id"].(string)
	if stream {
		var reasoning strings.Builder
		if !strings.HasSuffix(strings.TrimSpace(r.Raw), "data: [DONE]") {
			t.Fatal("incomplete stream")
		}
		for line := range strings.SplitSeq(r.Raw, "\n") {
			data, ok := strings.CutPrefix(line, "data: ")
			if !ok || data == "[DONE]" {
				continue
			}
			var chunk struct {
				ID      string
				Choices []struct{ Delta turnJSON }
			}
			if json.Unmarshal([]byte(data), &chunk) != nil || chunk.ID == "" || id != "" && chunk.ID != id {
				t.Fatal("invalid chunk or unstable replay ID")
			}
			id = chunk.ID
			for _, ch := range chunk.Choices {
				if ch.Delta["reasoning"] != ch.Delta["reasoning_content"] {
					t.Fatal("divergent reasoning deltas")
				}
				if s, ok := ch.Delta["reasoning"].(string); ok {
					reasoning.WriteString(s)
				}
			}
		}
		if reasoning.Len() > 0 {
			m["reasoning"] = reasoning.String()
			delete(m, "reasoning_content")
		}
	} else if m["reasoning"] != m["reasoning_content"] {
		t.Fatal("divergent reasoning fields")
	} else {
		delete(m, "reasoning")
	}
	if !strings.HasPrefix(id, "chatcmpl-pv-") || m["role"] != "assistant" || m["provant"] != nil {
		t.Fatal("not a public chat completion")
	}
	return id, m
}

func replayUser(text string) turnJSON { return turnJSON{"role": "user", "content": text} }

func TestChatReplaySigned(t *testing.T) {
	for _, mode := range []string{"private", "reasoning"} {
		t.Run(mode, func(t *testing.T) {
			h := newTurnRig(t)
			h.route("B")
			h.enableReplay(mode)
			q := chatBody("smart", "private-prompt", turnJSON{"store": true})
			first := h.replay(q, h.auth, "start", "new")
			id, m := sdkReply(t, first, false)
			if mode == "reasoning" {
				if m["reasoning_content"] != turnThinking(1)["thinking"] {
					t.Fatal("missing whole reasoning")
				}
			} else {
				turnPublic(t, first.Raw)
			}
			var payload []byte
			if err := h.st.DB.QueryRow(`SELECT payload FROM conversation_turns WHERE response_id=$1`, id).Scan(&payload); err != nil {
				t.Fatal(err)
			}
			turnAbsent(t, string(payload), "private-", "answer-1", "signature", "prefix_hash")
			h.restart()
			q["stream"] = true
			q["messages"] = append(q["messages"].([]any), m, replayUser("next-question"))
			second := h.replay(q, h.auth, id, "hit")
			child, next := sdkReply(t, second, true)
			if mode == "reasoning" {
				if next["reasoning"] != turnThinking(2)["thinking"] {
					t.Fatal("missing stream reasoning")
				}
			} else {
				turnPublic(t, second.Raw)
			}
			q["stream"] = false
			q["messages"] = append(q["messages"].([]any), next, replayUser("third"))
			h.replay(q, h.auth, child, "hit")
			calls, _ := h.snapshot()
			checkRequestTailReplay(t, calls[1], true)
			turnOrder(t, calls[2]["messages"], "private-prompt", turnEncode(turnThinking(1)), "answer-1", "next-question", turnEncode(turnThinking(2)), "answer-2", "third")
			// The core's prefix includes tools, not just messages. A hit is
			// not permission to replay a signature under changed conditions.
			q["tools"] = []any{turnJSON{"type": "function", "function": turnJSON{"name": "lookup", "parameters": turnJSON{"type": "object"}}}}
			h.replay(q, h.auth, child, "hit")
			calls, _ = h.snapshot()
			turnAbsent(t, turnEncode(calls[3]), "private-b-", `"signature"`)
		})
	}
}

func TestChatReplayExactPrefix(t *testing.T) {
	h := newTurnRig(t)
	h.route("B")
	h.enableReplay("reasoning")
	q := chatBody("smart", "question", turnJSON{"store": true, "stream": true})
	id, original := sdkReply(t, h.replay(q, h.auth, "start", "new"), true)
	q["stream"] = false
	q["messages"] = []any{replayUser("delta only")}
	h.replay(q, h.auth, id, "mismatch")
	for _, test := range []struct {
		key   string
		value any
		want  string
	}{
		{"content", "answer-2", "mismatch"}, // same length as the original
		{"role", "user", "invalid"},
		{"reasoning", "edited", "mismatch"},
		{"reasoning", nil, "mismatch"},
		{"reasoning_content", "conflict", "invalid"},
		{"provant", turnJSON{"parts": []any{}}, "invalid"},
		{"reasoning_details", []any{}, "invalid"},
		{"signature", "injected", "invalid"},
	} {
		m := turnJSON{"role": "assistant", "content": original["content"], "reasoning": original["reasoning"]}
		if test.value != nil {
			m[test.key] = test.value
		} else {
			delete(m, test.key)
		}
		q["messages"] = []any{replayUser("question"), m, replayUser("next")}
		h.replay(q, h.auth, id, test.want)
	}
	q["messages"] = []any{replayUser("Question"), original, replayUser("next")}
	h.replay(q, h.auth, id, "mismatch")
	q["messages"] = []any{replayUser("question"), original, original, replayUser("next")}
	h.replay(q, h.auth, id, "mismatch")
	original["reasoning_content"] = original["reasoning"]
	q["messages"] = []any{replayUser("question"), original, replayUser("next")}
	h.replay(q, h.auth, "start", "invalid")
	h.replay(q, h.auth, id, "hit")
	calls, _ := h.snapshot()
	turnOrder(t, calls[1]["messages"], turnEncode(turnThinking(1)), "answer-1", "next")
}

func TestChatReplayIsolation(t *testing.T) {
	h := newTurnRig(t)
	q := chatBody("smart", "twin-root", turnJSON{"store": true, "user": "alice", "safety_identifier": "alice"})
	h.replay(q, h.auth, "start", "invalid") // not enabled even on a history route
	h.enableReplay("private")
	q["store"] = false
	h.replay(q, h.auth, "start", "invalid")
	delete(q, "store")
	h.replay(q, h.auth, "start", "invalid")
	q["store"] = true
	id, m := sdkReply(t, h.replay(q, h.auth, "start", "new"), false)
	twin, same := sdkReply(t, h.replay(q, h.auth, "start", "new"), false)
	if id == twin || !jsonEqual(m, same) {
		t.Fatal("expected identical public messages with independent continuation IDs")
	}
	q["messages"] = []any{replayUser("twin-root"), m, replayUser("next")}
	otherKey := "Bearer " + h.vkey(turnJSON{"user": "owner", "name": "another"})["key"].(string)
	h.replay(q, h.other, id, "miss")
	h.replay(q, otherKey, id, "miss")
	h.replay(q, h.auth, "chatcmpl-pv-"+strings.Repeat("a", 48), "miss")
	q["model"] = "other"
	h.replay(q, h.auth, id, "miss")
	q["model"] = "smart"
	for _, key := range []string{"user", "safety_identifier"} {
		q[key] = "mallory" // even though virtual-key substitution would erase it
		h.replay(q, h.auth, id, "miss")
		q[key] = "alice"
	}
	h.reject(chatBody("smart", "delta", nil), h.auth, id) // no downgrade to X-Provant-Parent
	h.replay(q, h.auth, twin, "hit")
	h.clock.Add(100)
	r := h.replay(q, h.auth, id, "hit")
	child, next := sdkReply(t, r, false)
	calls, _ := h.snapshot()
	for i, n := range []int{2, 1} {
		turnOrder(t, calls[i+2]["input"], turnEncode(turnReason(n)), "same-answer", "next")
		turnAbsent(t, turnEncode(calls[i+2]), turnEncode(turnReason(3-n)))
	}
	h.clock.Add(86400 - 100)
	q["messages"] = append(q["messages"].([]any), next, replayUser("again"))
	h.replay(q, h.auth, child, "miss") // deadline inherited, even before purge
	if n, err := h.st.PurgeTurns(t.Context(), h.clock.Load()); err != nil || n != 4 {
		t.Fatalf("purge: %d %v", n, err)
	}
	h.replay(q, h.auth, child, "miss")
}

func TestChatReplayAppAndIssuer(t *testing.T) {
	h := newTurnRig(t)
	h.enableReplay("private")
	q := chatBody("smart", "request", turnJSON{"store": true, "safety_identifier": "end-user"})
	headers := map[string]string{"Authorization": "Bearer " + appKey, "X-Provant-Replay": "start", "X-User-Id": "owner"}
	r := h.do("POST", replayPath, q, headers)
	if r.Status != 200 {
		t.Fatal(r.Raw)
	}
	id, m := sdkReply(t, r, false)
	headers["X-Provant-Replay"] = id
	q["messages"] = []any{replayUser("request"), m, replayUser("follow-up")}
	miss := func() {
		t.Helper()
		r := h.do("POST", replayPath, q, headers)
		if r.Status != 400 || r.Header.Get("X-Provant-Replay-Status") != "miss" {
			t.Fatal("app identity crossed")
		}
	}
	headers["X-User-Id"] = "guest"
	miss()
	headers["X-User-Id"] = "owner"
	q["safety_identifier"] = "different-end-user"
	miss()
	q["safety_identifier"] = "end-user"
	cfg := turnRead(t, h.cfg)
	cfg["config"].(turnJSON)["deployments"].([]any)[0].(turnJSON)["issuer"] = "new-issuer"
	turnWrite(t, h.cfg, turnEncode(cfg))
	h.mustAdmin("POST", "/v1/admin/reload", nil, 200)
	r = h.do("POST", replayPath, q, headers)
	calls, _ := h.snapshot()
	if r.Status != 200 || r.Header.Get("X-Provant-Replay-Status") != "hit" || len(calls) != 2 {
		t.Fatal("expected only the owner to reach the changed issuer")
	}
	turnAbsent(t, turnEncode(calls[1]), "private-a-", "rs_hidden")
	turnOrder(t, calls[1]["input"], "request", "answer-1", "follow-up")
}

func TestChatReplayCutAndNoConsent(t *testing.T) {
	h := newTurnRig(t)
	h.route("B")
	h.enableReplay("reasoning")
	plain := h.send(chatBody("smart", "ordinary", nil), h.auth, "")
	if plain.Status != 200 || plain.Header.Get("X-Provant-Replay-Status") != "" {
		t.Fatal("ordinary chat changed")
	}
	up := http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		var b sseBuilder
		b.ev("message_start", turnJSON{"message": turnJSON{"id": "m", "role": "assistant", "model": "beta", "type": "message", "content": []any{}, "usage": turnJSON{"input_tokens": 9, "output_tokens": 0}}})
		b.ev("content_block_start", turnJSON{"index": 0, "content_block": turnJSON{"type": "text", "text": ""}})
		b.ev("content_block_delta", turnJSON{"index": 0, "delta": turnJSON{"type": "text_delta", "text": "partial"}})
		w.Header().Set("Content-Type", "text/event-stream")
		io.WriteString(w, b.String()) // EOF without message_stop
	})
	h.override.Store(&up)
	q := chatBody("smart", "cut", turnJSON{"store": true, "stream": true})
	r := h.do("POST", replayPath, q, map[string]string{"Authorization": h.auth, "X-Provant-Replay": "start"})
	var chunk struct{ ID string }
	line, _, _ := strings.Cut(r.Raw, "\n")
	if json.Unmarshal([]byte(strings.TrimPrefix(line, "data: ")), &chunk) != nil || chunk.ID == "" || !strings.Contains(r.Raw, "partial") || strings.Contains(r.Raw, "[DONE]") {
		t.Fatalf("expected cut after content, got %s", r.Raw)
	}
	h.replay(q, h.auth, chunk.ID, "miss")
	var count int
	if err := h.st.DB.QueryRow(`SELECT COUNT(*) FROM conversation_turns`).Scan(&count); err != nil || count != 0 {
		t.Fatalf("unsaved or cut request committed: %d %v", count, err)
	}
}

func TestChatReplaySignedTool(t *testing.T) {
	h := newTurnRig(t)
	cfg := turnRead(t, h.cfg)
	c := cfg["config"].(turnJSON)
	c["providers"].(turnJSON)["west"].(turnJSON)["module"] = "gemini/ai_studio"
	turnWrite(t, h.cfg, turnEncode(cfg))
	h.enableReplay("private")
	up := http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		var wire turnJSON
		if err := json.NewDecoder(r.Body).Decode(&wire); err != nil {
			t.Error(err)
			return
		}
		if r.Header.Get("X-Provant-Replay") != "" {
			t.Error("forwarded replay header")
		}
		h.mu.Lock()
		h.calls = append(h.calls, wire)
		h.mu.Unlock()
		part := `{"functionCall":{"name":"lookup","id":"native_id","args":{"x":7}},"thoughtSignature":"signed-call-1+/="}`
		if strings.Contains(turnEncode(wire), "functionResponse") {
			part = `{"text":"done"}`
		}
		body := `{"candidates":[{"index":0,"finishReason":"STOP","content":{"role":"model","parts":[` + part + `]}}],"usageMetadata":{"promptTokenCount":5,"candidatesTokenCount":3,"totalTokenCount":8}}`
		if strings.Contains(r.URL.Path, "stream") {
			w.Header().Set("Content-Type", "text/event-stream")
			fmt.Fprintf(w, "data: %s\n\n", body)
		} else {
			w.Header().Set("Content-Type", "application/json")
			io.WriteString(w, body)
		}
	})
	h.override.Store(&up)
	tools := []any{turnJSON{"type": "function", "function": turnJSON{"name": "lookup", "parameters": turnJSON{"type": "object"}}}}
	for _, stream := range []bool{false, true} {
		q := chatBody("smart", "ask", turnJSON{"store": true, "stream": stream, "tools": tools})
		id, m := sdkReply(t, h.replay(q, h.auth, "start", "new"), stream)
		call := m["tool_calls"].([]any)[0].(turnJSON)
		fn := call["function"].(turnJSON)
		result := turnJSON{"role": "tool", "tool_call_id": call["id"], "content": "ok"}
		q["messages"] = []any{replayUser("ask"), m, result}
		q["stream"] = false
		for _, bad := range []struct {
			m    turnJSON
			k, v string
		}{{call, "id", "other"}, {fn, "name", "other"}, {fn, "arguments", `{"x": 7}`}, {fn, "arguments", `{"x":8}`}, {result, "tool_call_id", "wrong"}} {
			old := bad.m[bad.k]
			bad.m[bad.k] = bad.v
			h.replay(q, h.auth, id, "mismatch")
			bad.m[bad.k] = old
		}
		h.replay(q, h.auth, id, "hit")
		calls, _ := h.snapshot()
		raw := turnEncode(calls[len(calls)-1])
		if strings.Count(raw, `"thoughtSignature":"signed-call-1+/="`) != 1 || !strings.Contains(raw, `"id":"native_id"`) {
			t.Fatalf("lost signed tool call: %s", raw)
		}
		turnAbsent(t, raw, "skip_thought_signature_validator", "chatcmpl-pv-", `"provant"`)
	}
}

// A replayed call has its arguments as the model wrote them: in their order, which seals cover, and
// with a name that is there twice.
func TestChatReplayArguments(t *testing.T) {
	const args = `{"z":7,"a":{"y":1,"b":2},"z":8}`
	h := newTurnRig(t)
	h.route("B")
	h.enableReplay("private")
	up := http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		body, _ := io.ReadAll(r.Body)
		h.mu.Lock()
		h.calls = append(h.calls, turnJSON{"body": string(body)})
		h.mu.Unlock()
		w.Header().Set("Content-Type", "application/json")
		io.WriteString(w, `{"type":"message","id":"m_1","role":"assistant","model":"beta","stop_reason":"tool_use","usage":{"input_tokens":10,"output_tokens":4},"content":[{"type":"tool_use","id":"call_17","name":"lookup","input":`+args+`}]}`)
	})
	h.override.Store(&up)
	q := chatBody("smart", "ask", turnJSON{"store": true, "tools": []any{turnJSON{"type": "function", "function": turnJSON{"name": "lookup", "parameters": turnJSON{"type": "object"}}}}})
	id, m := sdkReply(t, h.replay(q, h.auth, "start", "new"), false)
	call := m["tool_calls"].([]any)[0].(turnJSON)
	q["messages"] = []any{replayUser("ask"), m, turnJSON{"role": "tool", "tool_call_id": call["id"], "content": "ok"}}
	h.replay(q, h.auth, id, "hit")
	calls, _ := h.snapshot()
	if sent := calls[1]["body"].(string); !strings.Contains(sent, `"input":`+args) {
		t.Fatalf("changed arguments: %s", sent)
	}
}
