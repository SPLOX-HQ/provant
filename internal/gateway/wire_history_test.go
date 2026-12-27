package gateway_test

import (
	"encoding/json"
	"strings"
	"testing"
)

func TestWireHooksNativeToolLoop(t *testing.T) {
	for _, stream := range []bool{false, true} {
		h := nativeDeployment(t)
		h.reconfigure(turnJSON{"hooks": turnJSON{
			"on_response":     turnJSON{"id": "request", "model": "route", "item_ids": "request", "allow": []string{"output"}, "allow_items": []string{"type"}, "allow_parts": []string{"text"}, "delete_headers": []string{"X-Provant-Deployment"}},
			"on_stream_event": turnJSON{"strip_framing": true},
			"routes":          turnJSON{"smart": turnJSON{"on_request": turnJSON{"set": turnJSON{"prompt_cache_retention": "24h"}, "delete": []string{"prompt_cache_key"}}}},
		}})
		head := turnJSON{"role": "user", "content": "ask-tool"}
		q := respBody("smart", "", turnJSON{"input": []any{head}, "stream": stream, "store": false, "prompt_cache_key": "client"})
		ask := func() resp { return h.do("POST", "/v1/responses", q, map[string]string{"Authorization": h.auth}) }
		r := ask()
		out := requestTailOutput(t, r, stream)
		turnAbsent(t, r.Raw, "resp_remote", "rs_hidden1", "\"fc_1\"", "private-a-1", "\"alpha\"", "sha256:")
		if len(out) != 2 || !strings.Contains(r.Raw, "provant:native-v1:") || r.Header.Get("X-Provant-Deployment") != "" || !strings.Contains(r.Raw, "resp_"+r.Header.Get("X-Request-Id")) {
			t.Fatal("missing alias or visible deployment")
		}
		reason, fn := out[0].(turnJSON), out[1].(turnJSON)
		if !strings.HasPrefix(reason["id"].(string), "rs_") || !strings.HasPrefix(fn["id"].(string), "fc_") || fn["call_id"] != "call_17" || fn["arguments"] != `{"x":7}` {
			t.Fatal("tool data changed")
		}
		if stream {
			refs := 0
			for line := range strings.SplitSeq(r.Raw, "\n") {
				data, ok := strings.CutPrefix(line, "data:")
				if !ok {
					continue
				}
				var event turnJSON
				if json.Unmarshal([]byte(data), &event) != nil {
					t.Fatal("bad event")
				}
				if event["item_id"] != nil {
					refs++
					if event["item_id"] != fn["id"] {
						t.Fatal("alias mismatch")
					}
				}
				if item, ok := event["item"].(turnJSON); ok {
					ix := int(event["output_index"].(float64))
					if item["id"] != out[ix].(turnJSON)["id"] {
						t.Fatal("alias changed mid-stream")
					}
				}
			}
			if refs != 2 {
				t.Fatal("lost argument events")
			}
		}
		q["input"] = []any{head, reason, fn, turnJSON{"type": "function_call_output", "call_id": "call_17", "output": "ok"}}
		second := ask()
		requestTailOutput(t, second, stream)
		calls, _ := h.snapshot()
		if len(calls) != 2 || calls[0]["prompt_cache_retention"] != "24h" || calls[0]["prompt_cache_key"] != nil {
			t.Fatal("request policy")
		}
		original := calls[1]["input"].([]any)[1].(turnJSON)
		if original["id"] != "rs_hidden1" || original["encrypted_content"] != "private-a-1+/=" || !strings.Contains(turnEncode(calls[1]), "call_17") {
			t.Fatal("lost replay or tool id")
		}
		reason["id"] = "rs_tampered"
		requestTailOutput(t, ask(), stream)
		calls, _ = h.snapshot()
		turnAbsent(t, turnEncode(calls[2]), "private-a-1", "rs_hidden1")
	}
}

func TestWireHooksReloadPreservesPolicy(t *testing.T) {
	e := pricedPolicy(t, "postpaid")
	e.config["hooks"] = turnJSON{"on_response": turnJSON{"allow_usage": []string{"total_tokens"}}}
	if err := e.reload(t); err != nil {
		t.Fatal(err)
	}
	e.config["hooks"] = turnJSON{"on_request": turnJSON{"set": turnJSON{"model": "other"}}}
	if err := e.reload(t); err == nil {
		t.Fatal("accepted unsafe reload")
	}
	r := e.request("after-bad-reload")
	usage := at(r.Body, "usage")
	if r.Status != 200 || len(usage) != 1 || usage["total_tokens"] == nil {
		t.Fatal("previous policy was not retained")
	}
	e.await(t, func(x *testWallet) bool { return len(x.commits) == 1 })
	e.wallet.mu.Lock()
	defer e.wallet.mu.Unlock()
	for _, receipt := range e.wallet.commits {
		var m turnJSON
		if json.Unmarshal([]byte(receipt), &m) != nil || len(at(m, "tokens")) != 5 || len(at(m, "amounts")) == 0 {
			t.Fatal("public filter changed settlement")
		}
	}
}
