package tests

import (
	"encoding/json"
	"reflect"
	"strings"
	"testing"

	"github.com/SPLOX-HQ/provant/internal/core"
)

func TestEndpointPolicy(t *testing.T) {
	for _, backend := range []string{"lib", "exec"} {
		t.Run(backend, func(t *testing.T) {
			c, err := core.Open(backend, "../app")
			if err != nil {
				t.Fatal(err)
			}
			const template = `{"version":1,"providers":{"p":{"module":"chat/reasoning_details/always","url":"https://unit.invalid/v1","key":"k"}},"models":{"m":{"capabilities":{"tools":true,"vision":false,"reasoning":true,"context":500,"max_output":100},"price":{"in":1,"out":3,"cache_read":1,"cache_write":1},"efforts":{"high":"high"}}},"deployments":[{"model":"m","provider":"p","name":"i/s","issuer":"local","provider_policy":POLICY},{"model":"m","provider":"p","name":"other","issuer":"local"}],"routes":{"public":{"strategy":{"deployment":"p/i/s"}}},"health":{"allowed_fails":3,"cooldown_seconds":30},"keys":{"k":{"routes":["public"]}}}`
			config := func(p string) json.RawMessage { return json.RawMessage(strings.ReplaceAll(template, "POLICY", p)) }
			const first = `{"only":["a","b/fast"],"order":["b/fast","a"],"allow_fallbacks":true}`
			const second = `{"only":["c"],"allow_fallbacks":false}`
			load := func(policy string) *core.Handle {
				h, err := c.Load(config(policy), nil, nil)
				if err != nil {
					t.Fatal(err)
				}
				t.Cleanup(h.Retire)
				return h
			}
			h1, h2 := load(first), load(second)
			check := func(h *core.Handle, cmd, id, policy string) {
				t.Helper()
				r := map[string]any{"model": "public", "provider": map[string]any{"only": []string{"fake"}}, "messages": []any{map[string]string{"role": "user", "content": "test"}}}
				out, err := h.Run(cmd, map[string]any{"deployment": id, "request": r, "provider_policy": map[string]bool{"fake": true}})
				if policy == "refuse" {
					if err == nil {
						t.Fatal("unpinned deployment not refused")
					}
					return
				}
				path, body, _ := strings.Cut(out, "\n")
				var payload map[string]any
				var want any
				if err != nil || path != "/chat/completions" || json.Unmarshal([]byte(body), &payload) != nil || json.Unmarshal([]byte(policy), &want) != nil || !reflect.DeepEqual(payload["provider"], want) {
					t.Fatalf("%s: %v: %.250s", cmd, err, out)
				}
			}
			check(h1, "chat_pinned_h", "p/i/s", first)
			check(h2, "chat_routed_h", "p/i/s", second)
			check(h1, "chat_routed_h", "p/other", "null")
			check(h1, "chat_pinned_h", "p/other", "refuse")
			for _, bad := range []string{`null`, `{}`, `{"only":[],"allow_fallbacks":true}`, `{"only":["a"],"order":["b"],"allow_fallbacks":false}`} {
				if h, err := c.Load(config(bad), nil, nil); err == nil {
					h.Retire()
					t.Fatal("invalid policy accepted")
				}
			}
			check(h1, "chat_pinned_h", "p/i/s", first)
		})
	}
}
