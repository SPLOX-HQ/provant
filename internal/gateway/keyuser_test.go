package gateway_test

import (
	"encoding/json"
	"strings"
	"testing"
)

// TestVirtualKeyUser: with a virtual key, the user member the upstream receives is the key's user
// id, whatever the client sent, on chat completions and responses (an embeddings request carries
// none); a safety_identifier the client sent is the key's user id too, so the request is not refused
// for naming two end users (the core's end-user rule).
func TestVirtualKeyUser(t *testing.T) {
	e := setupWith(t, "testdata/features.json")
	e.mustAdmin("POST", "/v1/admin/users", map[string]any{"id": "vk-owner", "plan": "pro"}, 201)
	secret, _ := e.vkey(map[string]any{"user": "vk-owner", "name": "k"})["key"].(string)
	vk := map[string]string{"Authorization": "Bearer " + secret}
	for _, c := range []struct {
		path string
		body map[string]any
	}{
		{"/v1/chat/completions", chatBody("cheap", "hi", map[string]any{"user": "victim"})},
		{"/v1/chat/completions", chatBody("cheap", "hi", map[string]any{"user": "victim", "stream": true})},
		{"/v1/responses", respBody("resp", "hi", map[string]any{"user": "victim"})},
		{"/v1/responses", respBody("cheap", "hi", map[string]any{"user": "victim"})},
		{"/v1/embeddings", map[string]any{"model": "embed", "input": "hi", "user": "victim"}},
		{"/v1/chat/completions", chatBody("cheap", "hi", nil)},
		// safety_identifier is the other end-user member (the core refuses two different end users):
		// with a virtual key both are the key's user, so the request is not refused
		{"/v1/chat/completions", chatBody("cheap", "hi", map[string]any{"user": "victim", "safety_identifier": "victim-2"})},
		{"/v1/chat/completions", chatBody("cheap", "hi", map[string]any{"safety_identifier": "victim-2", "stream": true})},
		{"/v1/responses", respBody("resp", "hi", map[string]any{"user": "victim", "safety_identifier": "victim-2"})},
		{"/v1/responses", respBody("cheap", "hi", map[string]any{"safety_identifier": "victim-2"})},
	} {
		r := e.do("POST", c.path, c.body, vk)
		if r.Status != 200 {
			t.Fatalf("%s %v: %d %s", c.path, c.body["model"], r.Status, r.Raw)
		}
		var last map[string]any
		json.Unmarshal([]byte(e.up.Last.Load().(string)), &last)
		u, sent := last["user"]
		switch {
		case c.path == "/v1/embeddings" && !sent:
			// the core sends no user member in an embeddings request (Spec.Embeddings.Request)
		case u != "vk-owner":
			t.Fatalf("%s %v: the upstream received user %v, want the key's user vk-owner", c.path, c.body["model"], u)
		}
		if si, ok := last["safety_identifier"]; ok && si != "vk-owner" {
			t.Fatalf("%s %v: the upstream received safety_identifier %v, want the key's user vk-owner", c.path, c.body["model"], si)
		}
		if strings.Contains(e.up.Last.Load().(string), "victim") {
			t.Fatalf("%s %v: the client's user reached the upstream", c.path, c.body["model"])
		}
	}
	t.Log("PASS a virtual key's requests reach the upstream with user = the key's user id (chat, chat stream, responses to a Responses and to a chat target; embeddings carry no user member), and safety_identifier = the key's user id when the client sent one (not refused as two end users); the client's user and safety_identifier never")
}
