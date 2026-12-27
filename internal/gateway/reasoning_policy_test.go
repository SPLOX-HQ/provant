package gateway_test

import (
	"maps"
	"slices"
	"strings"
	"testing"
)

func nativeDeployment(t *testing.T) *turnRig {
	t.Helper()
	h := newTurnRig(t)
	c := turnRead(t, h.cfg)["config"].(turnJSON)
	d := c["deployments"].([]any)[0].(turnJSON)
	d["reasoning_history"], d["model_rule"] = "native", "exact"
	h.reconfigure(turnJSON{"history": nil, "config": c})
	return h
}

// A stateless SDK may move a developer note or shorten the output of a tool.
// That must not invalidate an unchanged, caller-bound native item.
func TestNativeHistoryRoundTrip(t *testing.T) {
	for _, stream := range []bool{false, true} {
		h := nativeDeployment(t)
		head := turnJSON{"role": "user", "content": "ask-tool"}
		note := turnJSON{"role": "developer", "content": "temporary note"}
		q := respBody("smart", "", turnJSON{"input": []any{head, note}, "stream": stream, "store": false, "instructions": "one", "user": "customer-one"})
		ask := func(auth string) []any {
			t.Helper()
			r := h.do("POST", "/v1/responses", q, map[string]string{"Authorization": auth})
			turnAbsent(t, r.Raw, "private-a-1+/=")
			return requestTailOutput(t, r, stream)
		}
		first := ask(h.auth)
		if !strings.Contains(turnEncode(first), "provant:native-v1:") {
			t.Fatal("expected an opaque native item")
		}
		result := turnJSON{"type": "function_call_output", "call_id": "call_17", "output": "value and detail"}
		q["input"] = slices.Concat([]any{head, note}, first, []any{result})
		second := ask(h.auth)
		result["output"] = "value"
		q["instructions"] = "two"
		q["input"] = slices.Concat([]any{head}, first, []any{result}, second, []any{turnJSON{"role": "user", "content": "continue"}})
		ask(h.auth)
		calls, _ := h.snapshot()
		last := turnEncode(calls[2])
		if !strings.Contains(last, "private-a-1+/=") || !strings.Contains(last, "private-a-2+/=") || !strings.Contains(last, "call_17") || calls[2]["store"] != false {
			t.Fatal("missing original reasoning, tool call or stateless mode")
		}
		turnAbsent(t, last, "temporary note", "value and detail")
		// Caller, route and issuer are part of the scope even on the same backend.
		assertPrivate := func(auth string) {
			t.Helper()
			ask(auth)
			calls, _ := h.snapshot()
			turnAbsent(t, turnEncode(calls[len(calls)-1]), "private-a-1+/=", "private-a-2+/=", "rs_hidden1", "rs_hidden2")
		}
		assertPrivate(h.other)
		q["user"] = "customer-two"
		assertPrivate(h.auth)
		q["user"], q["model"] = "customer-one", "other"
		assertPrivate(h.auth)
		q["model"] = "smart"
		changed := maps.Clone(first[0].(turnJSON))
		changed["summary"] = []any{turnJSON{"type": "summary_text", "text": "not the original"}}
		q["input"] = []any{head, changed, first[1], result}
		assertPrivate(h.auth)
		q["input"] = slices.Concat([]any{head}, first, []any{result})
		c := turnRead(t, h.cfg)["config"].(turnJSON)
		c["deployments"].([]any)[0].(turnJSON)["issuer"] = "new-issuer"
		h.reconfigure(turnJSON{"config": c})
		assertPrivate(h.auth)
	}
}

func TestNativeHistoryRefusesReferences(t *testing.T) {
	h := nativeDeployment(t)
	for _, bad := range []turnJSON{{"store": true}, {"conversation": "conv"}, {"previous_response_id": "ref"},
		{"input": []any{turnJSON{"type": "item_reference", "id": "ref"}}}} {
		q := respBody("smart", "hello", bad)
		r := h.do("POST", "/v1/responses", q, map[string]string{"Authorization": h.auth})
		if r.Status != 400 {
			t.Fatalf("reference not refused: HTTP %d", r.Status)
		}
	}
	if calls, _ := h.snapshot(); len(calls) != 0 {
		t.Fatal("provider was asked about an unsupported reference")
	}
}
