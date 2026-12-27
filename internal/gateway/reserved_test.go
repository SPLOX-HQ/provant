package gateway_test

import (
	"testing"
)

// TestReservedUserIDs: user ids starting with key: are the limit users of virtual keys; the admin
// API refuses to create a user with one, or to give one to a user, over REST and MCP, with 400
// reserved_user_id naming the field, and writes no row. So does a request that names such a user.
func TestReservedUserIDs(t *testing.T) {
	e := setup(t)
	e.mustAdmin("POST", "/v1/admin/users", map[string]any{"id": "owner", "plan": "pro"}, 201)
	key := e.vkey(map[string]any{"user": "owner", "name": "k",
		"limits": []any{map[string]any{"name": "day", "window": "calendar_day", "amount": 10}}})
	kid, _ := key["id"].(string)
	if kid == "" {
		t.Fatalf("key: %v", key)
	}
	n := 0
	for _, id := range []string{"key:" + kid, "key:", "key:anything"} {
		for _, c := range []struct {
			method, path string
			body         map[string]any
		}{
			{"POST", "/v1/admin/users", map[string]any{"id": id, "plan": "free"}},
			{"PUT", "/v1/admin/users/" + id, map[string]any{"plan": "free"}},
			{"PATCH", "/v1/admin/users/" + id, map[string]any{"plan": "free"}},
		} {
			r := e.admin(c.method, c.path, c.body)
			n++
			er := shaped(t, c.method+" "+c.path, []byte(r.Raw))
			if r.Status != 400 || er["code"] != "reserved_user_id" || er["param"] != "id" {
				t.Fatalf("%s %s: %d %s", c.method, c.path, r.Status, r.Raw)
			}
		}
		for _, tool := range []struct {
			name string
			args map[string]any
		}{
			{"create_user", map[string]any{"body": map[string]any{"id": id, "plan": "free"}}},
			{"put_user", map[string]any{"id": id, "body": map[string]any{"plan": "free"}}},
			{"update_user", map[string]any{"id": id, "body": map[string]any{"plan": "free"}}},
		} {
			ans, isErr := mcpTool(e, tool.name, tool.args)
			n++
			er, _ := ans["error"].(map[string]any)
			if !isErr || er["code"] != "reserved_user_id" || er["param"] != "id" {
				t.Fatalf("mcp %s %s: error %v, answer %v", tool.name, id, isErr, ans)
			}
		}
		if doc, err := e.st.GetDoc(t.Context(), "users", id); err != nil || doc != nil {
			t.Fatalf("user %s: a row was written (%v, %v)", id, doc, err)
		}
	}
	if r := e.chat("key:"+kid, "cheap", "as the key's own user", nil); r.Status != 400 ||
		shaped(t, "a request as key:", []byte(r.Raw))["code"] != "reserved_user_id" {
		t.Fatalf("a request as key:%s: %d %s", kid, r.Status, r.Raw)
	}
	// The key's limits still count for its own limit user.
	secret, _ := key["key"].(string)
	if r := e.chatKey(secret, "cheap", "after"); r.Status != 200 {
		t.Fatalf("key after the refusals: %d %s", r.Status, r.Raw)
	}
	// An ordinary id that merely contains key: is a user like any other.
	e.mustAdmin("POST", "/v1/admin/users", map[string]any{"id": "monkey:1", "plan": "free"}, 201)
	t.Logf("PASS %d admin calls (REST POST/PUT/PATCH and MCP create_user/put_user/update_user) with ids key:<live key>, key:, key:anything answered 400 reserved_user_id (param id); no row written", n)
}
