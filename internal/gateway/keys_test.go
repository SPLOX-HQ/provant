package gateway_test

import (
	"context"
	"encoding/json"
	"strings"
	"testing"
	"time"

	"github.com/SPLOX-HQ/provant/internal/store"
)

// vkey creates a virtual key over REST and returns its answer (secret in "key").
func (e *env) vkey(body map[string]any) map[string]any {
	e.t.Helper()
	return e.mustAdmin("POST", "/v1/admin/keys", body, 201).Body
}

func (e *env) chatKey(secret, route, text string) resp {
	e.t.Helper()
	return e.do("POST", "/v1/chat/completions", chatBody(route, text, nil), map[string]string{"Authorization": "Bearer " + secret})
}

func mcpTool(e *env, name string, args map[string]any) (map[string]any, bool) {
	e.t.Helper()
	b, _ := json.Marshal(map[string]any{"jsonrpc": "2.0", "id": 1, "method": "tools/call",
		"params": map[string]any{"name": name, "arguments": args}})
	st, out := mcpCall(e, adminToken, string(b))
	if st != 200 {
		e.t.Fatalf("mcp %s: %d %s", name, st, out)
	}
	var m map[string]any
	json.Unmarshal([]byte(out), &m)
	res, _ := m["result"].(map[string]any)
	if res == nil {
		e.t.Fatalf("mcp %s: %s", name, out)
	}
	content, _ := res["content"].([]any)
	var answer map[string]any
	if len(content) > 0 {
		txt, _ := content[0].(map[string]any)["text"].(string)
		json.Unmarshal([]byte(txt), &answer)
	}
	return answer, res["isError"] == true
}

// Virtual keys: create with name/expiry, list without secrets, 409 on a duplicate name of the same
// user (allowed for another user), expiry 401 key_expired, revoke 401 key_revoked, update (name,
// expiry, limits) effective on the next request, rotate (same id/name, old secret 401), each op
// over REST and MCP and audited.
func TestVirtualKeys(t *testing.T) {
	e := setup(t)
	e.mustAdmin("PUT", "/v1/admin/users/alice", map[string]any{"plan": "pro"}, 201)
	e.mustAdmin("PUT", "/v1/admin/users/bob", map[string]any{"plan": "pro"}, 201)
	now := e.clock.Load()
	exp := time.Unix(now+3600, 0).UTC().Format(time.RFC3339)
	k1 := e.vkey(map[string]any{"user": "alice", "name": "ci", "expires_at": exp})
	secret1, id1 := k1["key"].(string), k1["id"].(string)
	if !strings.HasPrefix(secret1, "sk-u-") || k1["name"] != "ci" || k1["expires_at"] != exp {
		t.Fatalf("create: %v", k1)
	}
	if r := e.admin("POST", "/v1/admin/keys", map[string]any{"user": "alice", "name": "ci"}); r.Status != 409 || errCode(r) != "key_name_taken" {
		t.Fatalf("duplicate name: %d %s", r.Status, r.Raw)
	}
	e.vkey(map[string]any{"user": "bob", "name": "ci"})
	if r := e.admin("POST", "/v1/admin/keys", map[string]any{"user": "alice", "expires_at": "tomorrow"}); r.Status != 400 {
		t.Fatalf("bad expiry: %d %s", r.Status, r.Raw)
	}
	plain := e.vkey(map[string]any{"user": "alice"}) // no name, no expiry, no limits
	secretPlain := plain["key"].(string)

	if r := e.chatKey(secret1, "default", "hi"); r.Status != 200 {
		t.Fatalf("key works: %d %s", r.Status, r.Raw)
	}
	list := e.mustAdmin("GET", "/v1/admin/keys?user=alice", nil, 200)
	if strings.Contains(list.Raw, secret1) || strings.Contains(list.Raw, "sha256:") || strings.Contains(list.Raw, `"hash"`) {
		t.Fatalf("list shows a secret or hash: %s", list.Raw)
	}
	rows := list.Body["data"].([]any)
	if len(rows) != 2 {
		t.Fatalf("alice has 2 keys: %s", list.Raw)
	}
	var row map[string]any
	for _, x := range rows {
		if x.(map[string]any)["id"] == id1 {
			row = x.(map[string]any)
		}
	}
	for _, f := range []string{"id", "name", "expires_at", "limits", "last_used_at", "created_at"} {
		if _, ok := row[f]; !ok {
			t.Fatalf("list row lacks %s: %v", f, row)
		}
	}
	if row["last_used_at"] == nil || row["name"] != "ci" {
		t.Fatalf("last_used_at/name: %v", row)
	}

	// Expiry: the key works until expires_at, then 401 key_expired; a key without expiry keeps working.
	e.clock.Store(now + 3601)
	if r := e.chatKey(secret1, "default", "hi"); r.Status != 401 || errCode(r) != "key_expired" {
		t.Fatalf("expired: %d %s", r.Status, r.Raw)
	}
	if r := e.do("GET", "/v1/models", nil, map[string]string{"Authorization": "Bearer " + secret1}); r.Status != 401 || errCode(r) != "key_expired" {
		t.Fatalf("expired on /v1/models: %d %s", r.Status, r.Raw)
	}
	e.clock.Store(now + 10*365*86400)
	if r := e.chatKey(secretPlain, "default", "hi"); r.Status != 200 {
		t.Fatalf("no-expiry key ten years on: %d %s", r.Status, r.Raw)
	}
	e.clock.Store(now + 3601)

	// Update (REST): a new expiry brings the key back, the new name shows; MCP clears it again.
	u := e.mustAdmin("PATCH", "/v1/admin/keys/"+id1, map[string]any{"name": "ci-2",
		"expires_at": time.Unix(now+7200, 0).UTC().Format(time.RFC3339)}, 200)
	if u.Body["name"] != "ci-2" {
		t.Fatalf("update: %s", u.Raw)
	}
	if r := e.chatKey(secret1, "default", "hi"); r.Status != 200 {
		t.Fatalf("after update: %d %s", r.Status, r.Raw)
	}
	if a, isErr := mcpTool(e, "update_key", map[string]any{"id": id1, "body": map[string]any{"expires_at": time.Unix(now, 0).UTC().Format(time.RFC3339)}}); isErr {
		t.Fatalf("mcp update_key: %v", a)
	}
	if r := e.chatKey(secret1, "default", "hi"); r.Status != 401 || errCode(r) != "key_expired" {
		t.Fatalf("after mcp update: %d %s", r.Status, r.Raw)
	}
	e.mustAdmin("PATCH", "/v1/admin/keys/"+id1, map[string]any{"expires_at": nil}, 200)

	// Rotate (REST then MCP): same id and name, the old secret 401, the new one works.
	rot := e.mustAdmin("POST", "/v1/admin/keys/"+id1+"/rotate", nil, 200)
	secret2 := rot.Body["key"].(string)
	if rot.Body["id"] != id1 || rot.Body["name"] != "ci-2" || secret2 == secret1 {
		t.Fatalf("rotate: %s", rot.Raw)
	}
	if r := e.chatKey(secret1, "default", "hi"); r.Status != 401 {
		t.Fatalf("old secret after rotate: %d %s", r.Status, r.Raw)
	}
	if r := e.chatKey(secret2, "default", "hi"); r.Status != 200 {
		t.Fatalf("new secret: %d %s", r.Status, r.Raw)
	}
	a, isErr := mcpTool(e, "rotate_key", map[string]any{"id": id1})
	secret3, _ := a["key"].(string)
	if isErr || !strings.HasPrefix(secret3, "sk-u-") || a["id"] != id1 {
		t.Fatalf("mcp rotate_key: %v", a)
	}
	if r := e.chatKey(secret2, "default", "hi"); r.Status != 401 {
		t.Fatalf("secret 2 after mcp rotate: %d", r.Status)
	}
	if r := e.chatKey(secret3, "default", "hi"); r.Status != 200 {
		t.Fatalf("secret 3: %d %s", r.Status, r.Raw)
	}

	// Revoke (REST and MCP): 401 key_revoked at once; the name is free again.
	e.mustAdmin("DELETE", "/v1/admin/keys/"+id1, nil, 200)
	if r := e.chatKey(secret3, "default", "hi"); r.Status != 401 || errCode(r) != "key_revoked" {
		t.Fatalf("revoked: %d %s", r.Status, r.Raw)
	}
	if r := e.admin("POST", "/v1/admin/keys/"+id1+"/rotate", nil); r.Status != 409 {
		t.Fatalf("rotate a revoked key: %d", r.Status)
	}
	e.vkey(map[string]any{"user": "alice", "name": "ci-2"})
	mk, isErr := mcpTool(e, "create_key", map[string]any{"body": map[string]any{"user": "bob", "name": "mcp"}})
	if isErr || mk["key"] == nil {
		t.Fatalf("mcp create_key: %v", mk)
	}
	if _, isErr := mcpTool(e, "delete_key", map[string]any{"id": mk["id"]}); isErr {
		t.Fatal("mcp delete_key")
	}
	if r := e.chatKey(mk["key"].(string), "default", "hi"); r.Status != 401 || errCode(r) != "key_revoked" {
		t.Fatalf("mcp revoked: %d %s", r.Status, r.Raw)
	}

	// Audit: every key operation, never a secret.
	ops := map[string]int{}
	all := ""
	for _, r := range auditRows(t, e.st) {
		ops[r.Operation]++
		all += string(r.Before) + string(r.After)
	}
	for _, op := range []string{"create_key", "update_key", "rotate_key", "delete_key"} {
		if ops[op] < 2 {
			t.Fatalf("audit %s: %v", op, ops)
		}
	}
	for _, sec := range []string{secret1, secret2, secret3, secretPlain} {
		if strings.Contains(all, sec) {
			t.Fatal("a secret in the audit log")
		}
	}
	t.Logf("PASS virtual keys: name 409/other user ok, expiry 401 key_expired, revoke 401 key_revoked, update/rotate/revoke over REST and MCP, audited without secrets")
}

// Per-key limits are the core's admit for the key beside the user's: over the key's limit (under
// the user's) is refused, over the user's (under the key's) is refused, and one charge counts in
// both windows.
func TestKeyLimits(t *testing.T) {
	e := setup(t)
	ctx := context.Background()
	e.mustAdmin("PUT", "/v1/admin/users/alice", map[string]any{"plan": "pro"}, 201)
	e.mustAdmin("PUT", "/v1/admin/users/bob", map[string]any{"plan": "pro", "rpm": 1}, 201)

	// rpm: key rpm 1, user unlimited -> the second request 429 (from the key).
	k := e.vkey(map[string]any{"user": "alice", "name": "rpm", "rpm": 1})
	if r := e.chatKey(k["key"].(string), "default", "hi"); r.Status != 200 {
		t.Fatalf("first: %d %s", r.Status, r.Raw)
	}
	r := e.chatKey(k["key"].(string), "default", "hi")
	if r.Status != 429 || errCode(r) != "rpm_reached" || r.Header.Get("X-Provant-Limit-Scope") != "key" {
		t.Fatalf("key rpm: %d %v %s", r.Status, r.Header, r.Raw)
	}
	requestID := r.Header.Get("X-Request-Id")
	refused := e.waitHooks("request.refused", func(d map[string]any) bool {
		return d["request_id"] == requestID && d["user"] == "alice" && d["status"] == float64(429)
	}, 1)
	if requestID == "" || len(refused) != 1 || !refused[0].SigValid {
		t.Fatal("missing or invalid key-limit refusal webhook")
	}
	payload, err := json.Marshal(refused[0].Body)
	if err != nil || strings.Contains(string(payload), k["key"].(string)) {
		t.Fatal("invalid or unsafe key-limit refusal payload")
	}
	other := e.vkey(map[string]any{"user": "alice"})
	if r := e.chatKey(other["key"].(string), "default", "hi"); r.Status != 200 {
		t.Fatalf("the user's other key is not limited: %d %s", r.Status, r.Raw)
	}

	// user rpm 1, key rpm 5 -> the second request 429 (from the user).
	kb := e.vkey(map[string]any{"user": "bob", "rpm": 5})
	if r := e.chatKey(kb["key"].(string), "default", "hi"); r.Status != 200 {
		t.Fatalf("bob first: %d %s", r.Status, r.Raw)
	}
	r = e.chatKey(kb["key"].(string), "default", "hi")
	if r.Status != 429 || errCode(r) != "rpm_reached" || r.Header.Get("X-Provant-Limit-Scope") != "" {
		t.Fatalf("user rpm: %d %s", r.Status, r.Raw)
	}

	// Spend: a key window limit of 0.5 credits per day; a request charges 0.45: two pass, the third
	// is refused by the core (402 limit_reached, the core's status for a spend window).
	e.clock.Add(120)
	ks := e.vkey(map[string]any{"user": "alice", "name": "spend",
		"limits": []any{map[string]any{"name": "day", "window": "calendar_day", "amount": 0.5}}})
	sec := ks["key"].(string)
	id := ks["id"].(string)
	before, _, _ := e.st.Counter(ctx, store.Window{Scope: "user", Owner: "alice", Limit: "5h"})
	_ = before
	for i := 0; i < 2; i++ {
		if r := e.chatKey(sec, "default", "hi"); r.Status != 200 {
			t.Fatalf("spend %d: %d %s", i, r.Status, r.Raw)
		}
	}
	r = e.chatKey(sec, "default", "hi")
	if r.Status != 402 || errCode(r) != "limit_reached" || r.Header.Get("X-Provant-Limit-Scope") != "key" {
		t.Fatalf("key spend limit: %d %s", r.Status, r.Raw)
	}
	kc, err := e.st.Counters(ctx, "user", "key:"+id, e.clock.Load())
	if err != nil || len(kc) != 1 {
		t.Fatalf("key counters: %v %v", kc, err)
	}
	if got := kc[0].Spent.Decimal(); got != "0.9" {
		t.Fatalf("key window spent %s, want 0.9 (two charges of 0.45)", got)
	}
	// The same two charges are in the user's windows too (with the other requests of alice).
	uc, _ := e.st.Counters(ctx, "user", "alice", e.clock.Load())
	if len(uc) == 0 {
		t.Fatal("user counters")
	}
	// An update of the key's limits is effective on the next request.
	e.mustAdmin("PATCH", "/v1/admin/keys/"+id, map[string]any{"limits": []any{map[string]any{"name": "day", "window": "calendar_day", "amount": 10}}}, 200)
	if r := e.chatKey(sec, "default", "hi"); r.Status != 200 {
		t.Fatalf("after raising the key limit: %d %s", r.Status, r.Raw)
	}
	// A bad limit is refused by the core's billing check.
	if r := e.admin("PATCH", "/v1/admin/keys/"+id, map[string]any{"limits": []any{map[string]any{"name": "x"}}}); r.Status != 400 {
		t.Fatalf("bad limit: %d %s", r.Status, r.Raw)
	}
	t.Logf("PASS key limits: key rpm 429, user rpm 429, key spend 402 limit_reached, key window = 0.9 after two charges")
}

// One charge counts toward the key's window and the user's: the increase of both is the charge.
func TestKeyChargeBoth(t *testing.T) {
	e := setup(t)
	ctx := context.Background()
	e.mustAdmin("PUT", "/v1/admin/users/carol", map[string]any{"plan": "pro"}, 201)
	k := e.vkey(map[string]any{"user": "carol", "limits": []any{map[string]any{"name": "w", "window": map[string]any{"rolling_hours": 5}, "amount": 100}}})
	r := e.chatKey(k["key"].(string), "default", "hi")
	if r.Status != 200 {
		t.Fatalf("%d %s", r.Status, r.Raw)
	}
	charge := r.Header.Get("X-Provant-Charge")
	kc, _ := e.st.Counters(ctx, "user", "key:"+k["id"].(string), e.clock.Load())
	uc, _ := e.st.Counters(ctx, "user", "carol", e.clock.Load())
	var u5 string
	for _, c := range uc {
		if c.Window.Limit == "5h" {
			u5 = c.Spent.Decimal()
		}
	}
	if len(kc) != 1 || kc[0].Spent.Decimal() != u5 || u5 == "" || u5 != ratOfHeader(charge).Decimal() {
		t.Fatalf("key window %v, user 5h %s, charge header %q", kc, u5, charge)
	}
	t.Logf("PASS one charge in both windows: %s", u5)
}

// The spend report grouped by key: one row per key, and the core's merge of them (the report's
// total) equals the user's total.
func TestReportByKey(t *testing.T) {
	e := setup(t)
	e.mustAdmin("PUT", "/v1/admin/users/dora", map[string]any{"plan": "pro"}, 201)
	k1 := e.vkey(map[string]any{"user": "dora", "name": "a"})
	k2 := e.vkey(map[string]any{"user": "dora", "name": "b"})
	for i, k := range []map[string]any{k1, k2, k2} {
		if r := e.chatKey(k["key"].(string), "default", "hi"); r.Status != 200 {
			t.Fatalf("%d: %d %s", i, r.Status, r.Raw)
		}
	}
	byKey := e.mustAdmin("GET", "/v1/admin/reports/spend?by=key", nil, 200)
	byUser := e.mustAdmin("GET", "/v1/admin/reports/spend?by=user", nil, 200)
	rows := byKey.Body["rows"].([]any)
	keys := map[string]map[string]any{}
	for _, x := range rows {
		m := x.(map[string]any)
		if k, ok := m["key"].(string); ok {
			keys[k] = m
		}
	}
	if len(keys) != 2 || keys[k1["id"].(string)] == nil || keys[k2["id"].(string)] == nil {
		t.Fatalf("rows by key: %s", byKey.Raw)
	}
	var dora map[string]any
	for _, x := range byUser.Body["rows"].([]any) {
		if m := x.(map[string]any); m["key"] == "dora" {
			dora = m
		}
	}
	tk, _ := json.Marshal(byKey.Body["total"].(map[string]any)["charge"])
	du, _ := json.Marshal(dora["charge"])
	if dora == nil || string(tk) != string(du) {
		t.Fatalf("merged key rows %s != user total %s", tk, du)
	}
	t.Logf("PASS report by key: 2 rows, core-merged total = user total %s", du)
}
