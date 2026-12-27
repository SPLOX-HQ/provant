package gateway_test

import (
	"crypto/rand"
	"fmt"
	"os"
	"path/filepath"
	"testing"
)

// TestHistoryRuntimeRotation: a provider's key is rotated in its file, without a reload. The new
// account must not see the first one's private blocks, and changing back restores only the first
// account's blocks.
func TestHistoryRuntimeRotation(t *testing.T) {
	h := newTurnRig(t)
	path := turnRead(t, h.cfg)["secrets"].(turnJSON)["mock"].(string)
	orig, err := os.ReadFile(path)
	if err != nil {
		t.Fatal(err)
	}
	id := h.next(turnRequest("first"), "", "answer-1")
	turnWrite(t, path, rand.Text())
	q := turnRequest("second")
	q["stream"] = true
	id = h.next(q, id, "answer-2")
	turnWrite(t, path, string(orig))
	h.next(turnRequest("third"), id, "answer-3")
	calls, _ := h.snapshot()
	turnAbsent(t, turnEncode(calls[1]), "private-a-1", "rs_hidden1")
	turnOrder(t, calls[2]["input"], turnEncode(turnReason(1)), "answer-1", "answer-2", "third")
	turnAbsent(t, turnEncode(calls[2]), "private-a-2", "rs_hidden2")
	h.reject(turnRequest("embedded provant:{}"), h.auth, id)
}

func TestHistoryOverrideCredentials(t *testing.T) {
	h := newTurnRig(t)
	cfg := turnRead(t, h.cfg)
	c := cfg["config"].(turnJSON)
	key := filepath.Join(t.TempDir(), "second.key")
	turnWrite(t, key, rand.Text())
	cfg["secrets"].(turnJSON)["second"] = key
	c["providers"].(turnJSON)["second"] = turnJSON{"module": "responses/openai", "url": h.upURL + "/v1", "key": "second"}
	c["request_overrides"] = turnJSON{"order": true}
	var deps, choices []any
	for _, name := range []string{"west", "second"} {
		deps = append(deps, turnJSON{"model": "small", "name": "alpha", "issuer": "common", "provider": name, "account_scope": "same-label", "account_bound": false})
		choices = append(choices, turnJSON{"deployment": name + "/alpha"})
	}
	c["deployments"] = deps
	c["routes"].(turnJSON)["smart"].(turnJSON)["strategy"] = turnJSON{"first": choices}
	turnWrite(t, h.cfg, turnEncode(cfg))
	h.mustAdmin("POST", "/v1/admin/reload", nil, 200)
	live := h.srv.Core.Live()
	id := ""
	for i, name := range []string{"west", "second", "west", "second"} {
		q := turnRequest(fmt.Sprintf("question-%d", i))
		q["provider"] = turnJSON{"order": []string{name}}
		id = h.next(q, id, fmt.Sprintf("answer-%d", i+1))
	}
	calls, _ := h.snapshot()
	if len(calls) != 4 {
		t.Fatal("wrong request count")
	}
	for i, wire := range calls {
		if wire["provider"] != nil {
			t.Fatal("override forwarded")
		}
		for j := 0; j < i; j++ {
			if i%2 == j%2 {
				turnOrder(t, wire["input"], turnEncode(turnReason(j+1)), fmt.Sprintf("answer-%d", j+1))
			} else {
				turnAbsent(t, turnEncode(wire), fmt.Sprintf("rs_hidden%d", j+1), fmt.Sprintf("private-a-%d", j+1))
			}
		}
	}
	if h.srv.Core.Live() != live {
		t.Fatal("wire handle leak")
	}
}

// TestHistoryExactWireModel: two deployments with the same issuer, account and model family but
// different provider models do not see each other's private blocks in a saved conversation, even
// when a deployment's model_rule allows reuse within the family.
func TestHistoryExactWireModel(t *testing.T) {
	h := newTurnRig(t)
	cfg := turnRead(t, h.cfg)
	c := cfg["config"].(turnJSON)
	dep := c["deployments"].([]any)[0].(turnJSON)
	dep["model_rule"] = "same_family"
	c["deployments"] = append(c["deployments"].([]any), turnJSON{"model": "small", "provider": "west", "name": "alias", "issuer": "west", "model_rule": "any"})
	id := ""
	for i, name := range []string{"alpha", "alias", "alpha"} {
		c["routes"].(turnJSON)["smart"].(turnJSON)["strategy"] = turnJSON{"deployment": "west/" + name}
		turnWrite(t, h.cfg, turnEncode(cfg))
		h.mustAdmin("POST", "/v1/admin/reload", nil, 200)
		id = h.next(turnRequest(fmt.Sprintf("question-%d", i)), id, fmt.Sprintf("answer-%d", i+1))
	}
	calls, _ := h.snapshot()
	if calls[1]["model"] != "alias" {
		t.Fatal("wrong wire model")
	}
	turnAbsent(t, turnEncode(calls[1]), "rs_hidden1", "private-a-1")
	turnOrder(t, calls[2]["input"], turnEncode(turnReason(1)), "answer-1", "answer-2")
	turnAbsent(t, turnEncode(calls[2]), "rs_hidden2", "private-a-2")
}
