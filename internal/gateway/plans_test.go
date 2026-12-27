package gateway_test

import (
	"context"
	"encoding/json"
	"os"
	"strconv"
	"strings"
	"testing"
	"time"
)

// metricValue is the value of one sample line of /metrics ("" when absent).
func (e *env) metricValue(sample string) string {
	for _, l := range strings.Split(e.admin("GET", "/metrics", nil).Raw, "\n") {
		if v, ok := strings.CutPrefix(l, sample+" "); ok {
			return v
		}
	}
	return ""
}

// TestPlanUnknown: another replica (here the store, writing as replica r1 does) puts user wh2u on
// plan wh2, which this replica's file lacks, then freezes carol, limits bob to 0 and revokes dave's
// key. This replica applies everything else (dave 401 key_revoked, carol 403, bob 402, erin 200) and
// refuses wh2u with 403 plan_unknown naming wh2, on every endpoint, never under another plan; it
// loads each revision once (not once per request); the metric and billing_status (REST, MCP) name
// wh2u. With wh2 in the file again (reload) wh2u is served; with wh2 removed again and wh2u moved to
// pro by an admin, wh2u is served and the status is empty.
func TestPlanUnknown(t *testing.T) {
	e := setup(t)
	ctx := context.Background()
	for _, u := range []map[string]any{{"id": "dave", "plan": "pro"}, {"id": "carol", "plan": "free"},
		{"id": "bob", "plan": "free"}, {"id": "erin", "plan": "pro"}} {
		e.mustAdmin("POST", "/v1/admin/users", u, 201)
	}
	secret, _ := e.vkey(map[string]any{"user": "dave", "name": "k"})["key"].(string)
	for _, u := range []string{"carol", "bob", "erin"} {
		if r := e.chat(u, "default", "hi", nil); r.Status != 200 {
			t.Fatalf("%s before: %d %s", u, r.Status, r.Raw)
		}
	}
	if r := e.chatKey(secret, "default", "hi"); r.Status != 200 {
		t.Fatalf("dave's key before: %d %s", r.Status, r.Raw)
	}

	// Replica r1 (its file has plan wh2) writes these rows, each a new billing revision.
	now := time.Now().Unix()
	put := func(id, doc string) {
		if err := e.st.PutDoc(ctx, "users", id, json.RawMessage(doc), now); err != nil {
			t.Fatal(err)
		}
		if _, err := e.st.BumpBillingRev(ctx); err != nil {
			t.Fatal(err)
		}
	}
	put("wh2u", `{"plan":"wh2"}`)
	if r := e.chat("erin", "default", "hi", nil); r.Status != 200 {
		t.Fatalf("erin after wh2u: %d %s", r.Status, r.Raw)
	}
	keys, err := e.st.ListKeys(ctx, "dave")
	if err != nil || len(keys) != 1 {
		t.Fatalf("dave's keys: %v %v", keys, err)
	}
	k := keys[0]
	k.RevokedAt = &now
	if _, err := e.st.UpdateKey(ctx, k); err != nil {
		t.Fatal(err)
	}
	if _, err := e.st.BumpBillingRev(ctx); err != nil {
		t.Fatal(err)
	}
	put("carol", `{"plan":"free","frozen":true}`)
	put("bob", `{"plan":"free","limits":[{"name":"m","window":"calendar_month","amount":0}]}`)
	loads := func() string { return e.metricValue(`provant_handle_loads_total{cause="refresh",result="ok"}`) }
	refused := func() string { return e.metricValue(`provant_handle_loads_total{cause="refresh",result="refused"}`) }
	l0, f0 := loads(), refused()

	if r := e.chatKey(secret, "default", "hi"); r.Status != 401 || !strings.Contains(r.Raw, "key_revoked") {
		t.Fatalf("dave's revoked key: %d %s", r.Status, r.Raw)
	}
	if r := e.chat("carol", "default", "hi", nil); r.Status != 403 {
		t.Fatalf("frozen carol: %d %s", r.Status, r.Raw)
	}
	if r := e.chat("bob", "default", "hi", nil); r.Status != 402 {
		t.Fatalf("bob with limit 0: %d %s", r.Status, r.Raw)
	}
	for i := 0; i < 5; i++ {
		if r := e.chat("erin", "default", "hi", nil); r.Status != 200 {
			t.Fatalf("erin: %d %s", r.Status, r.Raw)
		}
	}
	for _, path := range []string{"/v1/chat/completions", "/v1/responses", "/v1/embeddings"} {
		body := map[string]any{"model": "default", "user": "wh2u", "messages": []any{map[string]any{"role": "user", "content": "hi"}}}
		if path == "/v1/responses" {
			body = map[string]any{"model": "default", "user": "wh2u", "input": "hi"}
		} else if path == "/v1/embeddings" {
			body = map[string]any{"model": "default", "user": "wh2u", "input": "hi"}
		}
		r := e.do("POST", path, body, map[string]string{"Authorization": "Bearer " + appKey})
		er, _ := r.Body["error"].(map[string]any)
		if r.Status != 403 || er["code"] != "plan_unknown" || !strings.Contains(er["message"].(string), `"wh2"`) {
			t.Fatalf("%s for wh2u: %d %s (want 403 plan_unknown naming wh2)", path, r.Status, r.Raw)
		}
	}
	if r := e.do("GET", "/v1/models", nil, map[string]string{"Authorization": "Bearer " + appKey, "X-User-Id": "wh2u"}); r.Status != 403 {
		t.Fatalf("/v1/models for wh2u: %d %s", r.Status, r.Raw)
	}
	if r := e.admin("GET", "/v1/admin/users/wh2u/usage", nil); r.Status != 409 || !strings.Contains(r.Raw, "plan_unknown") {
		t.Fatalf("usage of wh2u: %d %s", r.Status, r.Raw)
	}
	if n, _ := e.rowsOfUser("wh2u"); n != 0 {
		t.Fatalf("wh2u has %d ledger rows", n)
	}
	// One load per revision: the first request after the last revisions loaded the section once,
	// the others nothing; nothing was refused.
	if l1, f1 := loads(), refused(); num(l1) != num(l0)+1 || f1 != f0 {
		t.Fatalf("handle loads %s -> %s (want one), refused %s -> %s", l0, l1, f0, f1)
	}
	lAfter := loads()
	for i := 0; i < 10; i++ {
		e.chat("erin", "default", "hi", nil)
		e.chat("wh2u", "default", "hi", nil)
	}
	if loads() != lAfter {
		t.Fatalf("handle loads moved without a new revision: %s -> %s", lAfter, loads())
	}
	if v := e.metricValue("provant_plan_unknown_users"); v != "1" {
		t.Fatalf("provant_plan_unknown_users %q", v)
	}
	st := e.mustAdmin("GET", "/v1/admin/billing/status", nil, 200)
	if !strings.Contains(st.Raw, `{"plan":"wh2","user":"wh2u"}`) || !strings.Contains(st.Raw, `"refused_revision":null`) {
		t.Fatalf("billing_status: %s", st.Raw)
	}
	if out, _ := mcpTool(e, "billing_status", map[string]any{}); !strings.Contains(mustJSON(out), "wh2u") {
		t.Fatalf("MCP billing_status: %v", out)
	}

	// The plan comes back in the file: wh2u is served.
	raw, _ := os.ReadFile(e.cfg)
	withWh2 := strings.Replace(string(raw), `"prepaid": {"prepaid": true}`,
		`"prepaid": {"prepaid": true}, "wh2": {"limits": [{"name": "month", "window": "calendar_month", "amount": 1000}]}`, 1)
	if withWh2 == string(raw) {
		t.Fatal("e2e.json changed shape")
	}
	os.WriteFile(e.cfg, []byte(withWh2), 0o600)
	if err := e.srv.Reload(); err != nil {
		t.Fatalf("reload with wh2: %v", err)
	}
	if r := e.chat("wh2u", "default", "hi", nil); r.Status != 200 {
		t.Fatalf("wh2u with wh2 in the file: %d %s", r.Status, r.Raw)
	}
	if v := e.metricValue("provant_plan_unknown_users"); v != "0" {
		t.Fatalf("provant_plan_unknown_users with wh2 back %q", v)
	}
	// Removed again (a reload works: it does not refuse the file), then the user is moved.
	os.WriteFile(e.cfg, raw, 0o600)
	if err := e.srv.Reload(); err != nil {
		t.Fatalf("reload without wh2: %v", err)
	}
	if r := e.chat("wh2u", "default", "hi", nil); r.Status != 403 || !strings.Contains(r.Raw, "plan_unknown") {
		t.Fatalf("wh2u after wh2 was removed again: %d %s", r.Status, r.Raw)
	}
	e.mustAdmin("PATCH", "/v1/admin/users/wh2u", map[string]any{"plan": "pro"}, 200)
	if r := e.chat("wh2u", "default", "hi", nil); r.Status != 200 {
		t.Fatalf("wh2u moved to pro: %d %s", r.Status, r.Raw)
	}
	if v := e.metricValue("provant_plan_unknown_users"); v != "0" {
		t.Fatalf("provant_plan_unknown_users after the move %q", v)
	}
	if st := e.mustAdmin("GET", "/v1/admin/billing/status", nil, 200); !strings.Contains(st.Raw, `"plan_unknown":[]`) {
		t.Fatalf("billing_status after the move: %s", st.Raw)
	}
	// An admin change through this replica to a plan it lacks is refused.
	if r := e.admin("PATCH", "/v1/admin/users/erin", map[string]any{"plan": "wh3"}); r.Status != 400 {
		t.Fatalf("admin change to an unknown plan: %d %s", r.Status, r.Raw)
	}
	t.Log("PASS revoked key 401, frozen 403, limit 0 402, wh2u 403 plan_unknown (chat, responses, embeddings, models; usage 409), one load per revision, metric and billing_status; served again with the plan back and after a move")
}

func num(s string) float64 {
	f, _ := strconv.ParseFloat(s, 64)
	return f
}

func mustJSON(v any) string {
	b, _ := json.Marshal(v)
	return string(b)
}
