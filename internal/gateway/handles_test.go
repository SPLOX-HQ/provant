package gateway_test

import (
	"context"
	"encoding/json"
	"fmt"
	"os"
	"strings"
	"sync"
	"testing"

	"github.com/SPLOX-HQ/provant/internal/core"
	"github.com/SPLOX-HQ/provant/internal/gateway"
	"github.com/SPLOX-HQ/provant/internal/store"
)

// loadCounter counts the commands the server's core is asked (load, unload, ...).
type loadCounter struct {
	mu sync.Mutex
	n  map[string]int
}

func (c *loadCounter) add(cmd string) {
	c.mu.Lock()
	c.n[cmd]++
	c.mu.Unlock()
}

func (c *loadCounter) get(cmd string) int {
	c.mu.Lock()
	defer c.mu.Unlock()
	return c.n[cmd]
}

// TestHandleLifecycle: one `load` at start; SIGHUP's Reload, POST /v1/admin/reload and every admin
// change of the billing rows each load once, swap the handle and unload the old one; a refused
// config keeps the old handle; a request in flight finishes on the handle it started with; 100
// reloads leave one live handle.
func TestHandleLifecycle(t *testing.T) {
	// The core is one per process (earlier tests loaded through it too): count from here.
	t.Setenv("PROVANT_CORE_BIN", corePath(t))
	c0, err := core.FromEnv("")
	if err != nil {
		t.Fatal(err)
	}
	loads0 := c0.Loads()
	e := setup(t)
	c := e.srv.Core
	if c != c0 || c.Loads() != loads0+1 || c.Live() != 1 {
		t.Fatalf("at start: %d loads, %d live", c.Loads()-loads0, c.Live())
	}
	lc := &loadCounter{n: map[string]int{}}
	c.Trace(lc.add)
	t.Cleanup(func() { c.Trace(nil) })
	step := func(what string, f func()) {
		t.Helper()
		l0, u0 := lc.get("load"), c.Unloads()
		f()
		if lc.get("load") != l0+1 || c.Unloads() != u0+1 || c.Live() != 1 {
			t.Fatalf("%s: %d load calls (want 1), %d unloads (want 1), %d live", what, lc.get("load")-l0, c.Unloads()-u0, c.Live())
		}
	}
	e.mustAdmin("POST", "/v1/admin/users", map[string]any{"id": "hal", "plan": "pro"}, 201)
	if r := e.chat("hal", "cheap", "hello", nil); r.Status != 200 {
		t.Fatalf("chat: %d %s", r.Status, r.Raw)
	}
	n0 := lc.get("load")
	e.chat("hal", "cheap", "again", nil)
	if lc.get("load") != n0 {
		t.Fatal("a request loaded the config")
	}
	step("SIGHUP (Reload)", func() {
		if err := e.srv.Reload(); err != nil {
			t.Fatal(err)
		}
	})
	step("POST /v1/admin/reload", func() { e.mustAdmin("POST", "/v1/admin/reload", nil, 200) })
	step("POST user", func() { e.mustAdmin("POST", "/v1/admin/users", map[string]any{"id": "ivy", "plan": "free"}, 201) })
	step("PATCH user", func() { e.mustAdmin("PATCH", "/v1/admin/users/ivy", map[string]any{"plan": "pro"}, 200) })
	step("POST account", func() {
		e.mustAdmin("POST", "/v1/admin/accounts", map[string]any{"id": "acc-l", "frozen": false}, 201)
	})
	step("DELETE account", func() { e.mustAdmin("DELETE", "/v1/admin/accounts/acc-l", nil, 200) })
	var keyID, secret string
	step("POST key", func() {
		k := e.mustAdmin("POST", "/v1/admin/keys", map[string]any{"user": "ivy"}, 201)
		keyID, secret = k.Body["id"].(string), k.Body["key"].(string)
	})
	if r := e.do("POST", "/v1/chat/completions", chatBody("cheap", "by key", nil),
		map[string]string{"Authorization": "Bearer " + secret}); r.Status != 200 {
		t.Fatalf("new key: %d %s", r.Status, r.Raw)
	}
	step("DELETE key", func() { e.mustAdmin("DELETE", "/v1/admin/keys/"+keyID, nil, 200) })
	if r := e.do("POST", "/v1/chat/completions", chatBody("cheap", "by key", nil),
		map[string]string{"Authorization": "Bearer " + secret}); r.Status == 200 {
		t.Fatalf("deleted key still admitted")
	}
	step("DELETE user", func() { e.mustAdmin("DELETE", "/v1/admin/users/ivy", nil, 200) })

	// A change the core refuses: one load, refused; nothing written, the handle kept.
	l0, u0 := lc.get("load"), c.Unloads()
	r := e.admin("POST", "/v1/admin/users", map[string]any{"id": "bad", "plan": "nosuch"})
	if r.Status != 400 || lc.get("load") != l0+1 || c.Unloads() != u0 || c.Live() != 1 {
		t.Fatalf("refused change: %d %s; %d loads, %d unloads", r.Status, r.Raw, lc.get("load")-l0, c.Unloads()-u0)
	}

	// A bad config file: the error is the one the core's admit gives for it, the old handle stays,
	// requests keep succeeding.
	good, _ := os.ReadFile(e.cfg)
	badText := strings.Replace(string(good), `"amount": 100}`, `"amount": {"num": 1, "den": 0}}`, 1)
	os.WriteFile(e.cfg, []byte(badText), 0600)
	var bad struct {
		Config  json.RawMessage `json:"config"`
		Billing json.RawMessage `json:"billing"`
	}
	json.Unmarshal([]byte(badText), &bad)
	var admit map[string]json.RawMessage
	if err := c.RunJSON("admit", map[string]any{"billing": bad.Billing, "user": map[string]any{"id": "x"},
		"route_query": map[string]any{"config": bad.Config, "secret": "s", "key": "k", "now": 0, "random": 0,
			"request": map[string]any{"model": "cheap", "messages": []any{}}}}, &admit); err != nil {
		t.Fatal(err)
	}
	l0, u0 = lc.get("load"), c.Unloads()
	r = e.admin("POST", "/v1/admin/reload", nil)
	// The place the core's refusal names, as the message of the one error shape.
	var refusal struct{ Path string }
	json.Unmarshal(admit["invalid_billing"], &refusal)
	want := "invalid_billing: " + refusal.Path + ": zero denominator"
	er, _ := r.Body["error"].(map[string]any)
	sp, _ := er["provant"].(map[string]any)
	if r.Status != 400 || er["message"] != want || er["type"] != "invalid_request_error" || sp["reloaded"] != false {
		t.Fatalf("bad reload: %d %s\nwant the message %s", r.Status, r.Raw, want)
	}
	if lc.get("load") != l0+1 || c.Unloads() != u0 || c.Live() != 1 {
		t.Fatalf("bad reload: %d loads, %d unloads, %d live", lc.get("load")-l0, c.Unloads()-u0, c.Live())
	}
	if err := e.srv.Reload(); err == nil || !strings.Contains(err.Error(), "invalid_billing") {
		t.Fatalf("SIGHUP with a bad file: %v", err)
	}
	if r := e.chat("hal", "cheap", "still serving", nil); r.Status != 200 {
		t.Fatalf("after bad reload: %d %s", r.Status, r.Raw)
	}
	os.WriteFile(e.cfg, good, 0600)

	// In flight: a request holds its handle across a reload; the old handle is unloaded when it ends.
	gate := make(chan struct{})
	e.gate.Store(&gate)
	done := make(chan resp, 1)
	go func() { done <- e.chat("hal", "cheap", "in flight", map[string]string{"X-Request-Id": "inflight-1"}) }()
	<-e.entered
	e.gate.Store(nil)
	l0, u0 = lc.get("load"), c.Unloads()
	e.mustAdmin("POST", "/v1/admin/reload", nil, 200)
	if lc.get("load") != l0+1 || c.Unloads() != u0 || c.Live() != 2 {
		t.Fatalf("reload in flight: %d loads, %d unloads, %d live (want 1, 0, 2)", lc.get("load")-l0, c.Unloads()-u0, c.Live())
	}
	if r := e.chat("hal", "cheap", "on the new handle", nil); r.Status != 200 {
		t.Fatalf("new request during the old one: %d", r.Status)
	}
	close(gate)
	if r := <-done; r.Status != 200 || r.Header.Get("X-Provant-Charge") == "" {
		t.Fatalf("in-flight request: %d %s", r.Status, r.Raw)
	}
	if n, _ := e.rowsOf("inflight-1"); n != 1 || c.Unloads() != u0+1 || c.Live() != 1 {
		t.Fatalf("after the in-flight request: ledger %d, %d unloads, %d live", n, c.Unloads()-u0, c.Live())
	}

	// 100 reloads, requests between them: one live handle, every old id unknown to the core.
	l0, u0 = lc.get("load"), c.Unloads()
	for i := 0; i < 100; i++ {
		if err := e.srv.Reload(); err != nil {
			t.Fatal(err)
		}
		if i%10 == 0 {
			e.chat("hal", "cheap", fmt.Sprint("between ", i), nil)
		}
	}
	if lc.get("load") != l0+100 || c.Unloads() != u0+100 || c.Live() != 1 {
		t.Fatalf("100 reloads: %d loads, %d unloads, %d live", lc.get("load")-l0, c.Unloads()-u0, c.Live())
	}
	if c.Mode() == "lib" {
		// The library's registry holds exactly the live handle: ids below it are gone.
		live := 0
		for id := int64(0); id < c.Loads()+50; id++ {
			out, _ := c.Run("usage_view_h", map[string]any{"handle": id, "user": map[string]any{"id": "hal"}, "counters": []any{}, "now": 0})
			if !strings.HasPrefix(out, `{"unknown_handle"`) {
				live++
			}
		}
		if live != 1 {
			t.Fatalf("handles the library's registry knows: %d (want 1)", live)
		}
	}
	t.Logf("PASS one load at start; Reload, POST reload and 7 admin changes each 1 load + 1 unload; refused change and bad file keep the handle (%s); in-flight request finished on its handle, unloaded after; 100 reloads -> %d live handle (%d loads, %d unloads in all)",
		want, c.Live(), c.Loads(), c.Unloads())
}

// fixtureRecord is a charge record as the core writes it.
func fixtureRecord(id, user, account, plan, model string, cost, charge [2]int64, unit any, labels [][2]string) json.RawMessage {
	var acc any
	if account != "" {
		acc = account
	}
	b, _ := json.Marshal(map[string]any{"request_id": id, "user": user, "plan": plan, "account": acc, "route": "default",
		"deployment": "mockanth/claude-big", "model": model,
		"metered": map[string]any{"tokens": map[string]any{"input": 100, "cache_read": 0, "cache_write": 0, "output": 10, "reasoning": 1},
			"images": 0, "audio_seconds": map[string]any{"num": 0, "den": 1}, "tool_calls": []any{}},
		"cost": map[string]any{"num": cost[0], "den": cost[1]}, "cost_tier": nil,
		"charge": map[string]any{"num": charge[0], "den": charge[1]}, "unit": unit,
		"source": map[string]any{"markup": map[string]any{"num": 1, "den": 1}}, "charge_tier": nil,
		"windows": []any{}, "balance": nil, "labels": labels})
	return b
}

// TestReportFixtures: the spend reports are the core's report over known ledger rows: exact
// fractions (num/den) and decimals, units kept apart, rows without a key in a null group, the
// period cut, and a malformed row a clear admin error.
func TestReportFixtures(t *testing.T) {
	e := setup(t)
	ctx := context.Background()
	const T = 1796000000 // 2026-11-30 07:33:20 UTC
	credits := map[string]any{"credits": map[string]any{"num": 1, "den": 100}}
	credits2 := map[string]any{"credits": map[string]any{"num": 2, "den": 200}} // the same rate
	rows := []store.RecordRow{
		{Record: fixtureRecord("fx-1", "alice", "acme", "pro", "big", [2]int64{1, 3}, [2]int64{1, 3}, "usd", [][2]string{{"team", "core"}}), Time: T},
		{Record: fixtureRecord("fx-2", "alice", "acme", "pro", "big", [2]int64{1, 6}, [2]int64{1, 6}, "usd", [][2]string{{"team", "core"}}), Time: T + 100},
		{Record: fixtureRecord("fx-3", "bob", "", "free", "small", [2]int64{2, 7}, [2]int64{5, 2}, credits, [][2]string{}), Time: T + 86400},
		{Record: fixtureRecord("fx-4", "bob", "", "free", "small", [2]int64{1, 7}, [2]int64{1, 2}, credits2, [][2]string{}), Time: T + 86500},
	}
	for _, r := range rows {
		r := r
		if err := e.st.InLedger(ctx, nil, func(tx *store.Tx) error {
			return tx.Apply([]store.Write{{InsertRecord: &r}}, false, r.Time)
		}); err != nil {
			t.Fatal(err)
		}
	}
	period := fmt.Sprintf("&from=%d&to=%d", T, T+200000)
	get := func(by string) map[string]any {
		return e.mustAdmin("GET", "/v1/admin/reports/spend?by="+by+period, nil, 200).Body
	}
	show := func(v any) string { b, _ := json.Marshal(v); return string(b) }
	type exp struct{ key, row string }
	check := func(by string, want []exp, total string) {
		t.Helper()
		b := get(by)
		rs := b["rows"].([]any)
		if len(rs) != len(want) {
			t.Fatalf("by=%s: %d groups, want %d: %s", by, len(rs), len(want), show(rs))
		}
		for i, w := range want {
			g := rs[i].(map[string]any)
			got := fmt.Sprintf("key=%v requests=%v cost=%v %v charge=%v %v units=%v charges=%v", show(g["key"]), g["requests"],
				g["cost_usd"], show(g["cost_exact"]), g["charge"], show(g["charge_exact"]), show(g["units"]), show(g["charges"]))
			if got != w.row {
				t.Errorf("by=%s group %d:\n got  %s\n want %s", by, i, got, w.row)
			}
		}
		tot := b["total"].(map[string]any)
		gotT := fmt.Sprintf("requests=%v tokens=%v cost=%v %v charges=%v", tot["requests"], tot["tokens"], tot["cost_usd"],
			show(tot["cost_exact"]), show(tot["charges"]))
		if gotT != total {
			t.Errorf("by=%s total:\n got  %s\n want %s", by, gotT, total)
		}
	}
	usd := func(d, n, den string) string {
		return `[{"charge":"` + d + `","charge_exact":{"den":` + den + `,"num":` + n + `},"unit":"usd"}]`
	}
	cr := func(d, n, den string) string {
		return `[{"charge":"` + d + `","charge_exact":{"den":` + den + `,"num":` + n + `},"unit":{"credits":{"den":100,"num":1}}}]`
	}
	alice := `requests=2 cost=0.5 {"den":2,"num":1} charge=0.5 {"den":2,"num":1} units=["usd"] charges=` + usd("0.5", "1", "2")
	bob := `requests=2 cost=0.428571428571 {"den":7,"num":3} charge=3 {"den":1,"num":3} units=["credits"] charges=` + cr("3", "3", "1")
	total := `requests=4 tokens=444 cost=0.928571428571 {"den":14,"num":13} charges=[{"charge":"0.5","charge_exact":{"den":2,"num":1},"unit":"usd"},{"charge":"3","charge_exact":{"den":1,"num":3},"unit":{"credits":{"den":100,"num":1}}}]`
	check("user", []exp{{`"alice"`, `key="alice" ` + alice}, {`"bob"`, `key="bob" ` + bob}}, total)
	check("account", []exp{{"null", `key=null ` + bob}, {`"acme"`, `key="acme" ` + alice}}, total)
	check("plan", []exp{{"", `key="free" ` + bob}, {"", `key="pro" ` + alice}}, total)
	check("day", []exp{{"", `key="2026-11-30" ` + alice}, {"", `key="2026-12-01" ` + bob}}, total)
	check("label:team", []exp{{"", `key=null ` + bob}, {"", `key="core" ` + alice}}, total)
	check("model", []exp{{"", `key="big" ` + alice}, {"", `key="small" ` + bob}}, total)
	for _, by := range []string{"route", "deployment"} {
		b := get(by)
		if rs := b["rows"].([]any); len(rs) != 1 || show(rs[0].(map[string]any)["cost_exact"]) != `{"den":14,"num":13}` {
			t.Errorf("by=%s: %s", by, show(rs))
		}
	}
	// A period that cuts: only alice's two rows.
	cut := e.mustAdmin("GET", fmt.Sprintf("/v1/admin/reports/spend?by=user&from=%d&to=%d", T, T+101), nil, 200).Body
	if rs := cut["rows"].([]any); len(rs) != 1 || show(cut["total"].(map[string]any)["cost_exact"]) != `{"den":2,"num":1}` {
		t.Errorf("cut period: %s", show(cut))
	}
	// A malformed row (charge denominator 0): the admin API answers the core's ledger_error.
	badRow := store.RecordRow{Record: fixtureRecord("fx-bad", "zed", "", "free", "small", [2]int64{1, 1}, [2]int64{1, 0}, "usd", nil), Time: T + 500000}
	if err := e.st.InLedger(ctx, nil, func(tx *store.Tx) error {
		return tx.Apply([]store.Write{{InsertRecord: &badRow}}, false, badRow.Time)
	}); err != nil {
		t.Fatal(err)
	}
	r := e.admin("GET", fmt.Sprintf("/v1/admin/reports/spend?by=user&from=%d&to=%d", T, T+600000), nil)
	if r.Status != 500 || !strings.Contains(r.Raw, `"code":"ledger_error"`) || !strings.Contains(r.Raw, `zero_denominator`) {
		t.Fatalf("malformed row: %d %s", r.Status, r.Raw)
	}
	get("user") // the period without it still reports
	t.Logf("PASS reports by user/account/plan/day/label/model/route/deployment from the core: alice 1/3+1/6 = 1/2 usd, bob 5/2+1/2 = 3 credits (1/100 and 2/200 one unit), total cost 13/14 (0.928571428571); null groups; cut period; den 0 row -> %d %s", r.Status, strings.TrimSpace(r.Raw))
}

// TestReportChunks: the spend report hands the ledger rows to the core's `report` in chunks of
// PROVANT_REPORT_CHUNK rows and joins the answers with the core's `report_merge` (a tree of
// ReportMergeFanIn answers per call). For every grouping and every chunk size, groups split across
// chunk boundaries included (chunk size 1: every group split; 60 rows in chunks of 1: 60 -> 4 -> 1,
// a two-level merge tree), the merged answer is byte for byte the core's single `report` over all
// the rows, and the HTTP answer is the same as with one chunk (one row per group, one total). An
// empty period answers the single report of no rows.
func TestReportChunks(t *testing.T) {
	e := setup(t)
	ctx := context.Background()
	const T = 1796000000
	const N = 60
	var rows []store.RecordRow
	for i := 0; i < N; i++ {
		u := []string{"ann", "ben", "cat", "dan"}[i%4]
		acc := []string{"acme", "", "zeta"}[i%3]
		var unit any = "usd"
		if i%5 == 0 {
			unit = map[string]any{"credits": map[string]any{"num": 1, "den": 100 + i%2*100}}
		}
		labels := [][2]string{{"team", []string{"core", "edge"}[i%2]}}
		if i%7 == 0 {
			labels = nil
		}
		rows = append(rows, store.RecordRow{Record: fixtureRecord(fmt.Sprintf("ch-%02d", i), u, acc, "pro", "big",
			[2]int64{1, int64(3 + i)}, [2]int64{int64(1 + i%3), int64(7 + i)}, unit, labels), Time: T + int64(i)*3600})
	}
	if err := e.st.InLedger(ctx, nil, func(tx *store.Tx) error {
		var ws []store.Write
		for i := range rows {
			ws = append(ws, store.Write{InsertRecord: &rows[i]})
		}
		return tx.Apply(ws, false, T)
	}); err != nil {
		t.Fatal(err)
	}
	from, to := int64(T), int64(T+N*3600)
	single := func(rows []store.RecordRow, group any) string {
		var a struct {
			Reported json.RawMessage `json:"reported"`
		}
		if err := e.core.RunJSON("report", map[string]any{"rows": rows, "from": from, "to": to, "group": group}, &a); err != nil || a.Reported == nil {
			t.Fatalf("single report: %v", err)
		}
		return string(a.Reported)
	}
	type grouping struct {
		by    string
		group any
		query string
	}
	groupings := []grouping{{"user", "user", "by=user"}, {"account", "account", "by=account"}, {"day", "day", "by=day"},
		{"label", map[string]any{"label": "team"}, "by=label&label=team"}}
	checked := 0
	for _, g := range groupings {
		want := single(rows, g.group)
		var oneHTTP string
		for _, chunk := range []int{100000, 1, 2, 3, 7, 16, 17} {
			t.Setenv("PROVANT_REPORT_CHUNK", fmt.Sprint(chunk))
			raw, chunks, merges, err := e.srv.SpendRaw(ctx, from, to, g.by, g.group)
			if err != nil {
				t.Fatalf("%s chunk %d: %v", g.by, chunk, err)
			}
			if wantChunks := (N + chunk - 1) / chunk; chunks != wantChunks {
				t.Fatalf("%s chunk %d: %d chunks, want %d", g.by, chunk, chunks, wantChunks)
			}
			if chunk == 1 && merges != 4+1 {
				t.Fatalf("%s chunk 1: %d report_merge calls, want 5 (60 -> 4 -> 1)", g.by, merges)
			}
			if string(raw) != want {
				t.Fatalf("%s in chunks of %d (%d chunks, %d merges):\n got %s\nwant %s", g.by, chunk, chunks, merges, raw, want)
			}
			r := e.admin("GET", fmt.Sprintf("/v1/admin/reports/spend?%s&from=%d&to=%d", g.query, from, to), nil)
			if r.Status != 200 {
				t.Fatalf("%s chunk %d: %d %s", g.by, chunk, r.Status, r.Raw)
			}
			var x map[string]json.RawMessage
			json.Unmarshal([]byte(r.Raw), &x)
			var rs []map[string]json.RawMessage
			json.Unmarshal(x["rows"], &rs)
			seen := map[string]bool{}
			for _, row := range rs {
				if seen[string(row["key"])] {
					t.Fatalf("%s chunk %d: key %s twice", g.by, chunk, row["key"])
				}
				seen[string(row["key"])] = true
			}
			delete(x, "chunks")
			b, _ := json.Marshal(x)
			if oneHTTP == "" {
				oneHTTP = string(b)
			} else if string(b) != oneHTTP {
				t.Fatalf("%s: HTTP answer in chunks of %d differs from one chunk:\n%s\n%s", g.by, chunk, b, oneHTTP)
			}
			checked++
		}
	}
	// A chunk past the bound is refused (a core call's memory grows with its rows).
	if r := e.admin("GET", fmt.Sprintf("/v1/admin/reports/spend?by=user&from=%d&to=%d&chunk=50001", from, to), nil); r.Status != 400 {
		t.Fatalf("chunk=50001: %d %s", r.Status, r.Raw)
	}
	// Single-item and empty periods.
	t.Setenv("PROVANT_REPORT_CHUNK", "1")
	for _, p := range [][2]int64{{T, T + 1}, {T - 1000, T}} {
		raw, chunks, merges, err := e.srv.SpendRaw(ctx, p[0], p[1], "user", "user")
		if err != nil {
			t.Fatal(err)
		}
		var in []store.RecordRow
		for _, r := range rows {
			if r.Time >= p[0] && r.Time < p[1] {
				in = append(in, r)
			}
		}
		if in == nil {
			in = []store.RecordRow{}
		}
		var a struct {
			Reported json.RawMessage `json:"reported"`
		}
		if err := e.core.RunJSON("report", map[string]any{"rows": in, "from": p[0], "to": p[1], "group": "user"}, &a); err != nil {
			t.Fatal(err)
		}
		if string(raw) != string(a.Reported) || chunks != 1 || merges != 0 {
			t.Fatalf("period %v: %s (%d chunks, %d merges), want %s", p, raw, chunks, merges, a.Reported)
		}
	}
	t.Logf("PASS report chunks: %d (grouping, chunk size) cases of %d rows, chunk sizes 1..17 and one chunk, merged by report_merge (fan-in %d; chunk 1: 60 -> 4 -> 1) == one core report byte for byte; HTTP answers equal, one row per group; single-row and empty periods",
		checked, N, gateway.ReportMergeFanIn)
}
