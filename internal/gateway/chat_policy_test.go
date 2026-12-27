package gateway_test

import (
	"encoding/json"
	"io"
	"net/http"
	"testing"
)

// A public reasoning echo is subject to the selected target's policy. Changing
// the target must not move any signature, even when the text can travel.
func TestChatReplaySwitchPolicy(t *testing.T) {
	for _, tc := range []struct{ mode, policy, content, field string }{
		{"private", "as_text", "answer-1", ""},
		{"private", "as_reasoning", "answer-1", ""},
		{"reasoning", "drop", "answer-1", ""},
		{"reasoning", "as_text", "private-b-thought-1\n\nanswer-1", ""},
		{"reasoning", "as_reasoning", "answer-1", "private-b-thought-1"},
	} {
		t.Run(tc.mode+"/"+tc.policy, func(t *testing.T) {
			h := newTurnRig(t)
			h.route("B")
			h.enableReplay(tc.mode)
			q := chatBody("smart", "question", turnJSON{"store": true, "stream": true})
			id, first := sdkReply(t, h.replay(q, h.auth, "start", "new"), true)
			cfg := turnRead(t, h.cfg)
			c := cfg["config"].(turnJSON)
			c["providers"].(turnJSON)["west"] = turnJSON{"module": "chat/reasoning_content/always", "url": h.upURL + "/v1", "key": "mock"}
			c["deployments"].([]any)[0].(turnJSON)["foreign_reasoning"] = tc.policy
			turnWrite(t, h.cfg, turnEncode(cfg))
			h.route("A")
			wire := make(chan turnJSON, 1)
			up := http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
				var req turnJSON
				if err := json.NewDecoder(r.Body).Decode(&req); err != nil {
					t.Error(err)
				}
				wire <- req
				w.Header().Set("Content-Type", "application/json")
				io.WriteString(w, `{"model":"alpha","choices":[{"index":0,"message":{"role":"assistant","content":"second"},"finish_reason":"stop"}],"usage":{"prompt_tokens":10,"completion_tokens":2}}`)
			})
			h.override.Store(&up)
			q["stream"] = false
			q["messages"] = []any{replayUser("question"), first, replayUser("next")}
			secondID, second := sdkReply(t, h.replay(q, h.auth, id, "hit"), false)
			select {
			case req := <-wire:
				turnAbsent(t, turnEncode(req), "private-b-sign-", `"signature"`, `"seal"`, `"provant"`)
				msgs, _ := req["messages"].([]any)
				if len(msgs) != 3 {
					t.Fatal("missing turns")
				}
				msg := msgs[1].(turnJSON)
				field, _ := msg["reasoning_content"].(string)
				if msg["content"] != tc.content || field != tc.field || msg["reasoning"] != nil {
					t.Fatalf("wrong projection: %v", msg)
				}
			default:
				t.Fatal("no upstream request")
			}
			handler := http.HandlerFunc(h.mock)
			h.override.Store(&handler)
			h.route("B")
			q["messages"] = append(q["messages"].([]any), second, replayUser("again"))
			h.replay(q, h.auth, secondID, "hit")
			calls, _ := h.snapshot()
			turnOrder(t, calls[1]["messages"], turnEncode(turnThinking(1)), "answer-1", "next", "second", "again")
		})
	}
}
