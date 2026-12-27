package gateway_test

import (
	"fmt"
	"math/big"
	"strings"
	"testing"
)

// TestResponsesMessagesMidSystem: a leading instruction goes into the Messages preamble; a later one
// keeps its authority and takes effect at the new turn, not on the turns before it.
func TestResponsesMessagesMidSystem(t *testing.T) {
	for _, role := range []string{"system", "developer"} {
		t.Run(role, func(t *testing.T) {
			e := setupWith(t, "testdata/streams.json")
			e.mustAdmin("POST", "/v1/admin/users", turnJSON{"id": "reader", "plan": "pro"}, 201)
			up := capturing(e)
			q := respBody("anth", "", turnJSON{"user": "reader", "instructions": "initial-rule", "input": []any{
				turnJSON{"role": "user", "content": "earlier-question"},
				turnJSON{"role": "assistant", "content": "earlier-answer"},
				turnJSON{"role": role, "content": "updated-rule"},
				turnJSON{"role": "user", "content": "current-question"},
			}})
			e.checkParam(t, up, paramCase{route: "anth"}, "/v1/responses", q)
			turnOrder(t, up.at("system"), "initial-rule")
			turnAbsent(t, turnEncode(up.at("system")), "updated-rule")
			messages, _ := up.at("messages").([]any)
			checkMessagesPriority(t, messages)
			turnOrder(t, messages, "earlier-question", "earlier-answer", "current-question", "updated-rule")
		})
	}
}

func checkMessagesPriority(t *testing.T, messages []any) {
	t.Helper()
	n := len(messages)
	if n < 2 {
		t.Fatalf("missing user/system pair: %v", messages)
	}
	user, _ := messages[n-2].(turnJSON)
	rule, _ := messages[n-1].(turnJSON)
	if user["role"] != "user" || !strings.Contains(turnEncode(user["content"]), "current-question") ||
		rule["role"] != "system" || !strings.Contains(turnEncode(rule["content"]), "updated-rule") {
		t.Errorf("want current question followed by a system message: %s", turnEncode(messages))
	}
}

func TestResponsesMessagesAutoCache(t *testing.T) {
	e := setupWith(t, "testdata/streams.json")
	e.mustAdmin("POST", "/v1/admin/users", turnJSON{"id": "reader", "plan": "pro"}, 201)
	up := capturing(e)
	for _, stream := range []bool{false, true} {
		q := respBody("anth", "question", turnJSON{"user": "reader", "instructions": "initial-rule", "stream": stream})
		_, _, _, usage := e.stampsOf("/v1/responses", q)
		// Enabling caching is not proof of a hit or a write.
		if len(usage) != 1 || usage[0]["input_tokens"] != float64(1000) {
			t.Errorf("stream=%t: unexpected usage without provider cache counts: %v", stream, usage)
		}
		if !jsonEqual(up.at("cache_control"), turnJSON{"type": "ephemeral"}) {
			t.Errorf("stream=%t: missing automatic top-level ephemeral cache control: %v", stream, up.at("cache_control"))
		}
		turnAbsent(t, turnEncode(up.at("messages")), "cache_control")
		turnAbsent(t, turnEncode(up.at("system")), "cache_control")
	}
}

func messagesBillingEnv(t *testing.T) *env {
	t.Helper()
	e := setupWith(t, "testdata/streams.json")
	bill := turnRead(t, e.cfg)["billing"].(turnJSON)
	bill["unit"] = "usd"
	bill["prices"] = turnJSON{"routes": turnJSON{"anth": turnJSON{"tokens": turnJSON{
		"in": 5, "cache_read": 1, "cache_write": 9, "out": 20,
	}}}}
	e.reconfigure(turnJSON{"billing": bill})
	e.mustAdmin("POST", "/v1/admin/users", turnJSON{"id": "reader", "plan": "pro"}, 201)
	return e
}

// TestResponsesMessagesCacheBilling: the first two cases have identical Responses usage but
// different bills.
// A cache write is part of input_tokens, not cached_tokens. Neither price
// can be reconstructed from the public usage alone. For SSE the mock sends
// all input counts at message_start, then only output at message_delta.
func TestResponsesMessagesCacheBilling(t *testing.T) {
	// USD per million (input/read/write/output): cost 3/.30/3.75/15,
	// retail 5/1/9/20. The mock reports 50 output tokens.
	for _, tc := range []struct {
		in, read, write        int
		costMicro, chargeMicro int64
	}{
		{1000, 300, 40, 3990, 6660},
		{1040, 300, 0, 3960, 6500},
		{1000, 0, 40, 3900, 6360},
	} {
		for _, stream := range []bool{false, true} {
			t.Run(fmt.Sprintf("read=%d/write=%d/stream=%t", tc.read, tc.write, stream), func(t *testing.T) {
				e := messagesBillingEnv(t)
				text := fmt.Sprintf("tokens:%d cache:%d/%d", tc.in, tc.read, tc.write)
				q := respBody("anth", text, turnJSON{"user": "reader", "stream": stream})
				var id string
				var usage []turnJSON
				if stream {
					id, _, _, usage = e.stampsOf("/v1/responses", q)
				} else {
					r := e.as(appKey, "POST", "/v1/responses", q)
					if r.Status != 200 || r.Body["status"] != "completed" {
						t.Fatalf("HTTP %d: %s", r.Status, r.Raw)
					}
					id = r.Header.Get("X-Request-Id")
					u, _ := r.Body["usage"].(turnJSON)
					usage = []turnJSON{u}
					if r.Header.Get("X-Provant-Cost") != big.NewRat(tc.costMicro, 1_000_000).RatString() ||
						r.Header.Get("X-Provant-Charge") != big.NewRat(tc.chargeMicro, 1_000_000).RatString() ||
						r.Header.Get("X-Provant-Charge-Unit") != "usd" {
						t.Errorf("unexpected cost or charge headers: %v", r.Header)
					}
				}
				input := tc.in + tc.read + tc.write
				want := turnJSON{"input_tokens": input, "input_tokens_details": turnJSON{"cached_tokens": tc.read},
					"output_tokens": 50, "output_tokens_details": turnJSON{"reasoning_tokens": 0}, "total_tokens": input + 50}
				if len(usage) != 1 || !jsonEqual(usage[0], want) {
					t.Errorf("Responses usage = %v, want exactly one %v", usage, want)
				}
				rec := e.mustAdmin("GET", "/v1/admin/ledger/"+id, nil, 200).Body
				metered, _ := rec["metered"].(turnJSON)
				tokens := turnJSON{"input": tc.in, "cache_read": tc.read, "cache_write": tc.write, "output": 50, "reasoning": 0}
				if !jsonEqual(metered["tokens"], tokens) || rec["estimated"] == true {
					t.Errorf("ledger tokens = %v, want provider counts %v without estimates", metered["tokens"], tokens)
				}
				// The export reads the persisted columns, not the record JSON.
				ev := e.exportEvent(id)
				tokens["total"] = input + 50
				if !jsonEqual(ev["tokens"], tokens) || ev["stream"] != stream || ev["estimated"] == true || ev["unit"] != "usd" {
					t.Errorf("export = %v, want tokens %v without estimates", ev, tokens)
				}
				for field, micro := range map[string]int64{"cost": tc.costMicro, "charge": tc.chargeMicro} {
					amount := big.NewRat(micro, 1_000_000).RatString()
					exported, _ := ev[field].(turnJSON)
					if exact(rec[field]) != amount || fmt.Sprint(exported["num"], "/", exported["den"]) != amount {
						t.Errorf("%s: ledger %v, export %v, want %s USD", field, rec[field], exported, amount)
					}
				}
			})
		}
	}
}

func TestTurnsResponsesMessagesMidSystemTools(t *testing.T) {
	question := turnJSON{"role": "user", "content": "current-question"}
	rule := turnJSON{"role": "developer", "content": "updated-rule"}
	t.Run("before-user", func(t *testing.T) {
		checkMessagesToolReplay(t, []any{rule, question}, "updated-rule", "current-question")
	})
	t.Run("after-user", func(t *testing.T) {
		checkMessagesToolReplay(t, []any{question, rule}, "current-question", "updated-rule")
	})
}

func checkMessagesToolReplay(t *testing.T, input []any, earlier, later string) {
	t.Helper()
	h := newTurnRig(t)
	tools := []any{turnJSON{"type": "function", "name": "lookup", "parameters": turnJSON{
		"type": "object", "properties": turnJSON{"x": turnJSON{"type": "integer"}},
	}}}
	ask := func(input any, parent, want string, stream bool) string {
		t.Helper()
		q := turnRequest("")
		q["input"], q["tools"], q["stream"] = input, tools, stream
		return h.next(q, parent, want)
	}
	// Complete the tool exchange on A: an open call is bound to its source.
	call := ask("ask-tool", "", "call_17", false)
	result := turnJSON{"type": "function_call_output", "call_id": "call_17", "output": "lookup-result"}
	first := ask([]any{result}, call, "answer-2", false)
	h.route("B")
	second := ask(input, first, "answer-3", true)
	h.route("A")
	ask("final-question", second, "answer-4", false)
	calls, _ := h.snapshot()
	if len(calls) != 4 {
		t.Fatalf("got %d upstream calls, want 4", len(calls))
	}
	// Only the Messages wire moves the rule. The stored turn must retain
	// the original input order when replayed to the Responses target.
	messages, _ := calls[2]["messages"].([]any)
	checkMessagesPriority(t, messages)
	turnAbsent(t, turnEncode(calls[2]["system"]), "updated-rule")
	turnOrder(t, messages, "ask-tool", `"id":"call_17"`, `"name":"lookup"`, `"type":"tool_use"`,
		"lookup-result", `"tool_use_id":"call_17"`, `"type":"tool_result"`, "answer-2", "current-question", "updated-rule")
	back := calls[3]["input"]
	if strings.Count(turnEncode(back), `"call_id":"call_17"`) != 2 {
		t.Errorf("lost tool pairing on replay: %v", back)
	}
	turnOrder(t, back, "ask-tool", turnEncode(turnReason(1)), `"name":"lookup"`, "lookup-result",
		turnEncode(turnReason(2)), "answer-2", earlier, later, "answer-3", "final-question")
}
