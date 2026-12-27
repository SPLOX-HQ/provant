package gateway_test

import (
	"encoding/json"
	"slices"
	"strings"
	"testing"
)

// requestTailRig is a rig on the fake Messages provider, without saved conversations: on a route
// that saves them even store:false strips the private output and forbids replaying the carrier.
func requestTailRig(t *testing.T, setting any) *turnRig {
	t.Helper()
	h := newTurnRig(t)
	h.route("B")
	c := turnRead(t, h.cfg)["config"].(turnJSON)
	for _, v := range c["deployments"].([]any) {
		d := v.(turnJSON)
		if d["provider"] == h.east {
			if setting != nil {
				d["request_tail"] = setting
			}
			h.reconfigure(turnJSON{"history": nil, "config": c})
			return h
		}
	}
	t.Fatal("missing Messages deployment")
	return nil
}

// requestTailOutput is the answer's actual output array, including its opaque reasoning item, never
// one put together from deltas, reordered or printed on failure.
func requestTailOutput(t *testing.T, r resp, stream bool) []any {
	t.Helper()
	if r.Status != 200 {
		t.Fatalf("stateless Responses: HTTP %d", r.Status)
	}
	body := r.Body
	if stream {
		completed := 0
		for line := range strings.SplitSeq(r.Raw, "\n") {
			data, ok := strings.CutPrefix(line, "data:")
			if !ok || strings.TrimSpace(data) == "[DONE]" {
				continue
			}
			var event turnJSON
			if json.Unmarshal([]byte(data), &event) != nil || event["type"] == "error" {
				t.Fatal("invalid Responses stream")
			}
			if event["type"] == "response.completed" {
				body, _ = event["response"].(turnJSON)
				completed++
			}
		}
		if completed != 1 {
			t.Fatalf("got %d response.completed events, want one", completed)
		}
	}
	output, _ := body["output"].([]any)
	if body["status"] != "completed" || len(output) == 0 {
		t.Fatal("missing completed Responses output")
	}
	return output
}

func checkRequestTailReplay(t *testing.T, wire turnJSON, signed bool) {
	t.Helper()
	messages, _ := wire["messages"].([]any)
	raw := turnEncode(wire)
	if strings.Count(raw, "answer-1") != 1 || strings.Count(raw, "next-question") != 1 {
		t.Fatal("expected the visible answer and the next question exactly once")
	}
	if !signed {
		if strings.Contains(raw, `"signature"`) || strings.Contains(raw, `"type":"thinking"`) || strings.Contains(raw, "private-") {
			t.Error("private block survived an ineligible replay")
		}
		return
	}
	for _, v := range messages {
		m := v.(turnJSON)
		if m["role"] != "assistant" || !strings.Contains(turnEncode(m["content"]), "answer-1") {
			continue
		}
		parts, _ := m["content"].([]any)
		if len(parts) < 2 || !jsonEqual(parts[0], turnThinking(1)) || strings.Count(raw, `"signature"`) != 1 {
			t.Error("expected the original signed thinking block once, before the visible answer")
		}
		return
	}
	t.Fatal("missing replayed assistant message")
}

func TestResponsesRequestTail(t *testing.T) {
	for _, tc := range []struct {
		name         string
		setting      any
		tool, stream bool
	}{
		{"default", nil, false, false},
		{"disabled", false, false, false},
		{"user", true, false, false},
		{"user-stream", true, false, true},
		{"tool-result", true, true, false},
		{"tool-result-stream", true, true, true},
	} {
		t.Run(tc.name, func(t *testing.T) {
			h := requestTailRig(t, tc.setting)
			msg := func(role, text string) turnJSON { return turnJSON{"role": role, "content": text} }
			prefix := []any{msg("user", "old-detail"), msg("assistant", "old-answer"), msg("user", "current-question")}
			q := respBody("smart", "", turnJSON{"store": false, "stream": tc.stream, "reasoning": turnJSON{"effort": "medium"}})
			if tc.tool {
				q["tools"] = []any{turnJSON{"type": "function", "name": "lookup", "parameters": turnJSON{"type": "object"}}}
				prefix = append(prefix, turnJSON{"type": "function_call", "name": "lookup", "call_id": "call_17", "arguments": "{}"},
					turnJSON{"type": "function_call_output", "call_id": "call_17", "output": "lookup-result"})
			}
			tail := []any{msg("system", "request-rule")}
			next := []any{msg("user", "next-question")}
			send := func(t *testing.T, input []any) ([]any, turnJSON) {
				t.Helper()
				before, _ := h.snapshot()
				q["input"] = input
				r := h.do("POST", "/v1/responses", q, map[string]string{"Authorization": h.auth})
				out := requestTailOutput(t, r, tc.stream)
				calls, _ := h.snapshot()
				if len(calls) != len(before)+1 {
					t.Fatalf("got %d upstream calls, want one", len(calls)-len(before))
				}
				wire := calls[len(before)]
				if (wire["stream"] == true) != tc.stream || strings.Contains(turnEncode(wire), `"request_tail"`) {
					t.Fatal("wrong stream mode or operator setting forwarded")
				}
				// The instruction at the end must still reach the provider, once.
				if last := input[len(input)-1].(turnJSON); last["role"] == "system" {
					messages, _ := wire["messages"].([]any)
					if len(messages) == 0 {
						t.Fatal("missing Messages projection")
					}
					rule := messages[len(messages)-1].(turnJSON)
					text := last["content"].(string)
					if rule["role"] != "system" || !strings.Contains(turnEncode(rule["content"]), text) || strings.Count(turnEncode(wire), text) != 1 {
						t.Error("expected the system instruction once at the end of the projection")
					}
				}
				return out, wire
			}
			answer, first := send(t, slices.Concat(prefix, tail))
			if !strings.Contains(turnEncode(answer), "provant:") || !strings.Contains(turnEncode(answer), "answer-1") {
				t.Fatal("first answer lacks the stateless reasoning item or visible text")
			}
			if tc.tool && !strings.Contains(turnEncode(first["messages"]), `"type":"tool_result"`) {
				t.Fatal("prefix did not project a tool result")
			}
			// An instruction left where it was is valid with or without request_tail.
			t.Run("exact", func(t *testing.T) {
				_, wire := send(t, slices.Concat(prefix, tail, answer, next))
				checkRequestTailReplay(t, wire, true)
			})
			for _, replay := range []struct {
				name   string
				p, end []any
				signed bool
			}{
				{"moved", prefix, tail, tc.setting == true},
				{"edited-prefix", slices.Concat([]any{msg("user", "changed-detail")}, prefix[1:]), tail, false},
				{"deleted-prefix", prefix[2:], tail, false},
				{"compacted-prefix", slices.Concat([]any{msg("user", "short-summary")}, prefix[2:]), tail, false},
				{"changed-tail", prefix, []any{msg("system", "different-rule")}, false},
				{"removed-tail", prefix, nil, false},
			} {
				t.Run(replay.name, func(t *testing.T) {
					_, wire := send(t, slices.Concat(replay.p, answer, next, replay.end))
					checkRequestTailReplay(t, wire, replay.signed)
				})
			}
			if tc.tool {
				t.Run("changed-result", func(t *testing.T) {
					edited := slices.Clone(prefix)
					edited[len(edited)-1] = turnJSON{"type": "function_call_output", "call_id": "call_17", "output": "changed-result"}
					_, wire := send(t, slices.Concat(edited, answer, next, tail))
					checkRequestTailReplay(t, wire, false)
				})
			}
			if tc.setting == nil {
				t.Run("operator-only", func(t *testing.T) {
					before, _ := h.snapshot()
					rows := h.ledgerRows()
					q["input"], q["request_tail"] = slices.Concat(prefix, answer, next, tail), true
					r := h.do("POST", "/v1/responses", q, map[string]string{"Authorization": h.auth})
					after, _ := h.snapshot()
					er, _ := r.Body["error"].(turnJSON)
					if r.Status != 400 || er["param"] != "request_tail" || len(after) != len(before) || h.ledgerRows() != rows {
						t.Fatalf("client request_tail: want refusal naming the field without forwarding or billing, got HTTP %d", r.Status)
					}
				})
			}
		})
	}
}
