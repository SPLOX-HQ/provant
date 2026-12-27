package gateway_test

import (
	"slices"
	"strings"
	"testing"
)

func TestNativeRequestTail(t *testing.T) {
	for _, stream := range []bool{false, true} {
		h := newTurnRig(t)
		cfg := turnRead(t, h.cfg)
		cc := cfg["config"].(turnJSON)
		cc["deployments"].([]any)[0].(turnJSON)["request_tail"] = true
		h.reconfigure(turnJSON{"history": nil, "config": cc})
		h.route("A")
		head := []any{turnJSON{"role": "user", "content": "first"}}
		tail := turnJSON{"role": "system", "content": "temporary"}
		q := respBody("smart", "", turnJSON{"store": false, "stream": stream, "reasoning": turnJSON{"effort": "medium"}})
		q["input"] = append(head, tail)
		ask := func() []any {
			t.Helper()
			r := h.do("POST", "/v1/responses", q, map[string]string{"Authorization": h.auth})
			return requestTailOutput(t, r, stream)
		}
		answer := ask()
		if !strings.Contains(turnEncode(answer), "provant:") {
			t.Fatal("native answer was not projected")
		}
		q["input"] = slices.Concat(head, answer, []any{turnJSON{"role": "user", "content": "next"}, tail})
		h.route("B")
		ask()
		h.route("A")
		ask()
		calls, _ := h.snapshot()
		if len(calls) != 3 || !strings.Contains(turnEncode(calls[2]), "private-a-1+/=") || strings.Contains(turnEncode(calls[1]), "private-a-1+/=") {
			t.Fatal("incorrect encrypted item projection")
		}
		q["tools"] = []any{turnJSON{"type": "web_search"}}
		r := h.do("POST", "/v1/responses", q, map[string]string{"Authorization": h.auth})
		after, _ := h.snapshot()
		if r.Status != 400 || len(after) != 3 {
			t.Fatal("unsupported native-only input must not bypass projection")
		}
	}
}
