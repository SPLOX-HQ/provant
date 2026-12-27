package gateway_test

import (
	"strings"
	"testing"
)

func TestExternalOpaqueContinuation(t *testing.T) {
	e := pricedSetup(t)
	r := e.request("initial")
	if r.Status != 200 {
		t.Fatal(r.Status, r.Raw)
	}
	msg := at(r.Body, "choices", 0, "message")
	block := at(msg, "provant")
	token := block["route"].(string)
	if !strings.HasPrefix(token, "pv-route-v1:") || strings.Contains(r.Raw, "gpt-small") {
		t.Fatal("internal route exposed")
	}
	turns := []any{map[string]any{"role": "user", "content": "text"}, msg, map[string]any{"role": "user", "content": "next"}}
	send := func() resp {
		return e.do("POST", "/v1/chat/completions", map[string]any{"model": "cheap", "messages": turns}, map[string]string{"Authorization": "Bearer " + e.token})
	}
	if v := send(); v.Status != 200 {
		t.Errorf("continuation %d %s", v.Status, v.Raw)
	}
	block["route"] = token + "x"
	if v := send(); v.Status != 400 || e.providerCalls.Load() != 2 {
		t.Error("corrupt continuation was accepted")
	}
	e.await(t, func(x *testWallet) bool { return len(x.commits) == 2 })
}
