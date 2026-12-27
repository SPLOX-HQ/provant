package tests

import (
	"encoding/json"
	"strings"
	"testing"

	"github.com/SPLOX-HQ/provant/internal/core"
)

func TestLimits(t *testing.T) {
	for _, backend := range []string{"exec", "lib"} {
		t.Run(backend, func(t *testing.T) {
			c, err := core.Open(backend, "../app")
			if err != nil {
				t.Fatal(err)
			}
			check := func(cmd string, in map[string]any, want string) {
				t.Helper()
				if got, err := c.Run(cmd, in); err != nil && want != "" || got != want {
					t.Errorf("%s %v: %s %v, want %s", cmd, in, got, err, want)
				}
			}
			type obj = map[string]any

			const config = `{"version":1,"providers":{"p":{"module":"chat/reasoning_details/always","url":"https://unit.invalid/v1","key":"k"}},"models":{"m":{"capabilities":{"tools":true,"vision":false,"reasoning":true,"context":500,"max_output":100},"price":{"in":1,"out":3,"cache_read":1,"cache_write":1},"efforts":{"high":"high"}}},"deployments":[{"model":"m","provider":"p","name":"a","issuer":"local"},{"model":"m","provider":"p","name":"b","issuer":"local"}],"routes":{"public":{"strategy":{"deployment":"p/a"}}},"health":{"allowed_fails":2,"cooldown_seconds":60},"keys":{"k":{"routes":["public"]}}}`
			h, err := c.Load(json.RawMessage(config), nil, nil)
			if err != nil {
				t.Fatal(err)
			}
			t.Cleanup(h.Retire)
			const now = 1798192800 // Fri, 25 Dec 2026 10:00:00 GMT
			wait := func(in obj, want string) {
				t.Helper()
				in["now"] = now
				if got, err := h.Run("retry_after_h", in); err != nil && want != "" || got != want {
					t.Errorf("retry_after_h %v: %s %v, want %s", in, got, err, want)
				}
			}
			for header, want := range map[string]string{
				"7": `{"seconds":7}`, "2.5": `{"seconds":3}`, "0": `{"seconds":1}`, "5e-05": `{"seconds":1}`,
				"Fri, 25 Dec 2026 10:00:09 GMT":  `{"seconds":9}`,
				"Friday, 25-Dec-26 10:00:09 GMT": `{"seconds":9}`,
				"Fri Dec 25 10:00:09 2026":       `{"seconds":9}`,
				"Sun, 06 Nov 1994 08:49:37 GMT":  `{"seconds":1}`,
				"Wed, 30 Feb 2028 10:00:00 GMT":  `{}`, "soon": `{}`, "": `{}`, "1e9999999999": `{}`,
				strings.Repeat("9", 100000): `{}`,
			} {
				wait(obj{"status": 503, "header": header}, want)
				wait(obj{"status": 200, "header": header}, `{}`)
			}
			wait(obj{"status": 429, "refusal": obj{"resets_at": now + 5}}, `{"seconds":5}`)
			wait(obj{"status": 402, "refusal": obj{"resets_at": now + 5}}, `{}`)
			wait(obj{"status": 429}, "")

			// Two failures are allowed in 60 s; a deployment returns when all but two are older, and
			// not before its pause ends.
			row := func(name string, paused any, ago ...int) obj {
				failures := []int{}
				for _, s := range ago {
					failures = append(failures, now-s)
				}
				return obj{"deployment": "p/" + name, "paused_until": paused, "failures": failures}
			}
			route := func(status int, want string, rows ...obj) {
				t.Helper()
				wait(obj{"status": status, "attempts": [][2]int{{429, 9}, {500, 2}, {429, 0}, {429, 4}}, "health": rows}, want)
			}
			route(429, `{"seconds":4}`)
			route(502, `{}`, row("a", now+9))
			route(503, `{}`, row("a", nil, 10, 20))
			route(503, `{"seconds":20}`, row("a", nil, 10, 40, 30))
			route(503, `{"seconds":20}`, row("a", nil, 40, 10, 50, 30))
			route(503, `{"seconds":25}`, row("a", now+25, 10, 40, 30))
			route(503, `{"seconds":20}`, row("a", now+5, 10, 40, 30))
			route(503, `{"seconds":5}`, row("a", now+5), row("b", nil, 1, 1, 1))
			route(503, `{"seconds":60}`, row("a", now+600))
			route(503, `{}`, row("gone", now+5))

			for value, ok := range map[string]bool{strings.Repeat("a", 256): true, strings.Repeat("a", 257): false,
				strings.Repeat("я", 128): true, strings.Repeat("я", 129): false, "a\tb": false, "a\x7f": false, "": true} {
				want := map[bool]string{true: `{"ok":true}`, false: `{"ok":false}`}[ok]
				check("fields", obj{"as": "value", "values": []string{"x", value}}, want)
				refusal := `{"code":"invalid_user","message":"user: at most 256 bytes of UTF-8 without control characters","param":"user"}`
				if ok {
					refusal = `{}`
				}
				check("fields", obj{"headers": []any{}, "user": value}, refusal)
			}
			check("fields", obj{"as": "label", "values": []string{"a.B:c_-9", strings.Repeat("a", 64)}}, `{"ok":true}`)
			for _, name := range []any{"", "a b", "é", strings.Repeat("a", 65), nil} {
				check("fields", obj{"as": "label", "values": []any{name}}, `{"ok":false}`)
			}
			check("fields", obj{"as": "other", "values": []any{}}, "")
			// The first thing wrong is the answer.
			names := `"message":"label names are 1 to 64 of A-Z a-z 0-9 _ . : -"`
			check("fields", obj{"garbled": []string{"user", "metadata"}, "headers": []any{}},
				`{"code":"invalid_label","message":"metadata: labels must be valid UTF-8","param":"metadata"}`)
			check("fields", obj{"metadata": obj{"a b": "x"}, "user": 7, "headers": []any{}, "tools": []obj{{"type": "function"}, {"type": "function", "strict": 1}}},
				`{"code":"invalid_request","message":"strict must be a boolean","param":"tools[1].strict"}`)
			check("fields", obj{"metadata": obj{"a b": "x"}, "user": 7, "headers": []any{}}, `{"code":"invalid_label",`+names+`,"param":"metadata"}`)
			check("fields", obj{"user": 7, "headers": [][]any{{"X-User-Id", nil}, {"X-Label-A,b", "x"}}}, `{"code":"invalid_label",`+names+`}`)
			check("fields", obj{"headers": [][]any{{"Idempotency-Key", nil}, {"X-Request-Id", "\n"}}},
				`{"code":"invalid_request_id","message":"X-Request-Id: at most 256 bytes of UTF-8 without control characters"}`)
			check("fields", obj{"user": "u"}, "")
		})
	}
}
