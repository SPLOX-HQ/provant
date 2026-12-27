package gateway_test

import (
	"bytes"
	"context"
	"errors"
	"fmt"
	"log/slog"
	"net/http/httptest"
	"sort"
	"strconv"
	"strings"
	"testing"
	"time"

	"github.com/SPLOX-HQ/provant/internal/gateway"
	"github.com/SPLOX-HQ/provant/internal/mock"
)

// traffic makes charged requests: per user, n chat requests through the app key.
func (e *env) traffic(users map[string]int) {
	e.t.Helper()
	names := make([]string, 0, len(users))
	for u := range users {
		names = append(names, u)
	}
	sort.Strings(names)
	for _, u := range names {
		for i := 0; i < users[u]; i++ {
			if r := e.chat(u, "cheap", fmt.Sprintf("tokens:%d", 100+i*7), nil); r.Status != 200 {
				e.t.Fatalf("chat %s: %d %s", u, r.Status, r.Raw)
			}
		}
	}
}

// ledgerRows are the ledger's ids and amount strings, as the database holds them.
func ledgerRows(t *testing.T, e *env) map[string][6]string {
	t.Helper()
	rows, err := e.st.DB.Query(`SELECT request_id, user_id, cost_num, cost_den, charge_num, charge_den, tokens_total FROM ledger`)
	if err != nil {
		t.Fatal(err)
	}
	defer rows.Close()
	out := map[string][6]string{}
	for rows.Next() {
		var id string
		var r [6]string
		var tk int64
		rows.Scan(&id, &r[0], &r[1], &r[2], &r[3], &r[4], &tk)
		r[5] = strconv.FormatInt(tk, 10)
		out[id] = r
	}
	return out
}

// tokensByUser is the ledger's token total per user.
func tokensByUser(t *testing.T, e *env) map[string]int64 {
	out := map[string]int64{}
	for _, r := range ledgerRows(t, e) {
		n, _ := strconv.ParseInt(r[5], 10, 64)
		out[r[0]] += n
	}
	return out
}

// The generic export: every committed ledger event exactly once across the pages, in a stable
// order, the amounts byte for byte the ledger's strings; the same cursor gives the same page; bad
// cursors and limits are 400; an admin token is required.
func TestExportEndpoint(t *testing.T) {
	e := setup(t)
	for _, u := range []string{"alice", "bob"} {
		e.mustAdmin("PUT", "/v1/admin/users/"+u, map[string]any{"plan": "pro"}, 201)
	}
	e.traffic(map[string]int{"alice": 3, "bob": 2})
	k := e.vkey(map[string]any{"user": "alice", "name": "exp"})
	if r := e.chatKey(k["key"].(string), "cheap", "via key"); r.Status != 200 {
		t.Fatalf("%d %s", r.Status, r.Raw)
	}
	ledger := ledgerRows(t, e)
	seen := map[string]int{}
	cursor, pages := "", 0
	var lastSeq float64
	for {
		r := e.mustAdmin("GET", "/v1/admin/usage/export?limit=2&since="+cursor, nil, 200)
		again := e.mustAdmin("GET", "/v1/admin/usage/export?limit=2&since="+cursor, nil, 200)
		if again.Raw != r.Raw {
			t.Fatalf("the same cursor gave another page:\n%s\n%s", r.Raw, again.Raw)
		}
		pages++
		for _, x := range r.Body["data"].([]any) {
			ev := x.(map[string]any)
			id := ev["id"].(string)
			seen[id]++
			if ev["seq"].(float64) <= lastSeq {
				t.Fatalf("order: seq %v after %v", ev["seq"], lastSeq)
			}
			lastSeq = ev["seq"].(float64)
			row := ledger[id]
			c, ch := ev["cost"].(map[string]any), ev["charge"].(map[string]any)
			if ev["user"] != row[0] || c["num"] != row[1] || c["den"] != row[2] || ch["num"] != row[3] || ch["den"] != row[4] {
				t.Fatalf("event %s amounts %v %v != ledger %v", id, c, ch, row)
			}
			if ev["labels"] == nil || ev["unit"] == nil || ev["time"] == nil || ev["tokens"] == nil {
				t.Fatalf("event fields: %v", ev)
			}
			if id == r.Header.Get("x") || (ev["key_id"] != nil && ev["key_id"] != k["id"]) {
				t.Fatalf("key id: %v", ev)
			}
		}
		if r.Body["has_more"] != true {
			if r.Body["next_cursor"] != cursor && len(r.Body["data"].([]any)) == 0 {
				t.Fatalf("an empty page moved the cursor: %s", r.Raw)
			}
			break
		}
		cursor = r.Body["next_cursor"].(string)
	}
	if len(seen) != len(ledger) || len(ledger) != 6 {
		t.Fatalf("exported %d of %d ledger rows", len(seen), len(ledger))
	}
	for id, n := range seen {
		if n != 1 {
			t.Fatalf("%s exported %d times", id, n)
		}
	}
	withKey := 0
	r := e.mustAdmin("GET", "/v1/admin/usage/export?limit=1000", nil, 200)
	for _, x := range r.Body["data"].([]any) {
		if x.(map[string]any)["key_id"] == k["id"] {
			withKey++
		}
	}
	if withKey != 1 {
		t.Fatalf("events with the key id: %d", withKey)
	}
	for _, q := range []string{"since=abc", "since=-1", "since=01", "limit=0", "limit=1001", "limit=x"} {
		if r := e.admin("GET", "/v1/admin/usage/export?"+q, nil); r.Status != 400 {
			t.Fatalf("%s: %d", q, r.Status)
		}
	}
	if r := e.do("GET", "/v1/admin/usage/export", nil, nil); r.Status != 401 {
		t.Fatalf("without a token: %d", r.Status)
	}
	t.Logf("PASS export endpoint: %d events over %d pages, each once, amounts = ledger strings, same cursor same page, 400 on bad cursor/limit", len(seen), pages)
}

func newBilling(t *testing.T, key string) (*mock.Billing, string) {
	b := &mock.Billing{Key: key}
	srv := httptest.NewServer(b)
	t.Cleanup(srv.Close)
	return b, srv.URL
}

func mapCustomers(e *env, m map[string]map[string]any) {
	for u, c := range m {
		e.mustAdmin("PUT", "/v1/admin/users/"+u+"/billing_customers", c, 200)
	}
}

// Stripe: one meter event per ledger event (identifier = event id, value = the ledger's token
// count), retried after 500 and 429, the unmapped user's events skipped (never counted as sent),
// a crash between send and cursor commit resent after the restart and deduplicated by Stripe, a
// reset replayed without double counting: per customer, Stripe's events are exactly the ledger's.
func TestExportStripe(t *testing.T) {
	e := setup(t)
	ctx := context.Background()
	for _, u := range []string{"alice", "bob", "carol"} {
		e.mustAdmin("PUT", "/v1/admin/users/"+u, map[string]any{"plan": "pro"}, 201)
	}
	mapCustomers(e, map[string]map[string]any{"alice": {"stripe": "cus_A"}, "bob": {"stripe": "cus_B", "metronome": "m_B"}})
	if r := e.mustAdmin("GET", "/v1/admin/users/bob/billing_customers", nil, 200); r.Body["customers"].(map[string]any)["metronome"] != "m_B" {
		t.Fatalf("mapping: %s", r.Raw)
	}
	e.traffic(map[string]int{"alice": 3, "bob": 2, "carol": 1})
	mb, url := newBilling(t, "sk_test_mock")
	cfg := gateway.ExportConfig{Name: "stripe", URL: url, Key: "sk_test_mock", Meter: "llm_tokens", Value: "tokens",
		Batch: 2, Backoff: time.Millisecond, MaxBackoff: 5 * time.Millisecond}
	x, err := e.srv.AddExporter(cfg)
	if err != nil {
		t.Fatal(err)
	}
	mb.Fail(1, 500)
	if err := x.RunOnce(ctx); err != nil {
		t.Fatalf("run with a 500 first: %v", err)
	}
	check := func(when string) {
		t.Helper()
		got := map[string]int64{}
		for _, ev := range mb.Stripe() {
			n, _ := strconv.ParseInt(ev.Get("payload[value]"), 10, 64)
			got[ev.Get("payload[stripe_customer_id]")] += n
			if ev.Get("event_name") != "llm_tokens" {
				t.Fatalf("event_name %q", ev.Get("event_name"))
			}
		}
		want := tokensByUser(t, e)
		if got["cus_A"] != want["alice"] || got["cus_B"] != want["bob"] || len(got) != 2 {
			t.Fatalf("%s: stripe totals %v, ledger %v", when, got, want)
		}
		ids := map[string]bool{}
		for id, r := range ledgerRows(t, e) {
			if r[0] != "carol" {
				ids[id] = true
			}
		}
		if s := mb.Stripe(); len(s) != len(ids) {
			t.Fatalf("%s: %d meter events for %d ledger events", when, len(s), len(ids))
		}
		for id := range mb.Stripe() {
			if !ids[id] {
				t.Fatalf("%s: identifier %s is not a ledger event of a mapped user", when, id)
			}
		}
	}
	check("first run")
	st := e.mustAdmin("GET", "/v1/admin/exporters/stripe", nil, 200).Body
	if st["skipped"] != float64(1) || st["exported"] != float64(5) || st["lag"] != float64(0) || st["enabled"] != true ||
		st["last_success_at"] == nil || !strings.Contains(fmt.Sprint(st["recent_skips"]), "no_customer") {
		t.Fatalf("status: %v", st)
	}

	// 429 then success.
	e.traffic(map[string]int{"alice": 1})
	mb.Fail(1, 429)
	if err := x.RunOnce(ctx); err != nil {
		t.Fatalf("run with a 429 first: %v", err)
	}
	check("after 429")

	// A crash between send and cursor commit: the page was delivered, the cursor did not move.
	e.traffic(map[string]int{"alice": 2, "bob": 1})
	calls0, _, _ := mb.Stats()
	crashed := cfg
	crashed.AfterSend = func() error { return errors.New("crash") }
	xc, _ := e.srv.AddExporter(crashed)
	cur0, _ := e.st.Cursor(ctx, "stripe")
	if err := xc.RunOnce(ctx); err == nil || err.Error() != "crash" {
		t.Fatalf("crash run: %v", err)
	}
	if cur1, _ := e.st.Cursor(ctx, "stripe"); cur1.Cursor != cur0.Cursor {
		t.Fatalf("the cursor moved before the commit: %d -> %d", cur0.Cursor, cur1.Cursor)
	}
	// The crashed process's lease runs out; the restart: a new exporter resumes from the stored
	// cursor, sends that page again (Stripe deduplicates), and goes on; the events before the cursor
	// are not sent again.
	e.clock.Add(3600)
	x2, _ := e.srv.AddExporter(cfg)
	if err := x2.RunOnce(ctx); err != nil {
		t.Fatal(err)
	}
	// The crash run sent the 3 new events (Stripe sends run ahead of the commits), the restart
	// sends them again: at most 3 + 3 calls.
	calls1, dups, _ := mb.Stats()
	if dups == 0 || calls1["stripe"]-calls0["stripe"] > 3+3 {
		t.Fatalf("after the restart: %d calls, %d duplicates", calls1["stripe"]-calls0["stripe"], dups)
	}
	check("after a crash between send and commit")

	// Replay from the start (admin reset, audited): everything is sent again, nothing counted twice.
	e.mustAdmin("POST", "/v1/admin/exporters/stripe/reset", map[string]any{"cursor": "0"}, 200)
	if r := e.admin("POST", "/v1/admin/exporters/stripe/reset", map[string]any{"cursor": "x"}); r.Status != 400 {
		t.Fatalf("bad reset: %d", r.Status)
	}
	if err := x2.RunOnce(ctx); err != nil {
		t.Fatal(err)
	}
	_, dups2, _ := mb.Stats()
	if dups2 <= dups {
		t.Fatal("the replay sent nothing again")
	}
	check("after a replay")
	audited := false
	for _, r := range auditRows(t, e.st) {
		audited = audited || r.Operation == "reset_exporter"
	}
	if !audited {
		t.Fatal("reset_exporter not audited")
	}
	m := e.mustAdmin("GET", "/metrics", nil, 200).Raw
	for _, s := range []string{`provant_export_events_total{exporter="stripe",result="exported"}`,
		`provant_export_events_total{exporter="stripe",result="failed"}`, `provant_export_lag_events{exporter="stripe"} 0`,
		`provant_export_last_success_timestamp_seconds{exporter="stripe"}`} {
		if !strings.Contains(m, s) {
			t.Fatalf("/metrics lacks %s", s)
		}
	}

	t.Logf("PASS stripe exporter: retry after 500 and 429, unmapped user skipped, crash between send and commit resent and deduplicated, replay deduplicated, totals = ledger")
}

// stripeSum is the sum of the values Stripe accepted, by customer, and the number of events.
func stripeSum(mb *mock.Billing) (map[string]int64, int) {
	got := map[string]int64{}
	for _, ev := range mb.Stripe() {
		n, _ := strconv.ParseInt(ev.Get("payload[value]"), 10, 64)
		got[ev.Get("payload[stripe_customer_id]")] += n
	}
	return got, len(mb.Stripe())
}

// eighthCents makes n requests of alice that each cost exactly 3/8 cent: the cheap route's model
// costs 0.1 USD per million input and 0.4 per million output tokens; 37,300 input and 50 output
// tokens are 3,750 millionths of a dollar (0.375 cents).
func eighthCents(e *env, user string, n int) {
	e.t.Helper()
	for i := 0; i < n; i++ {
		if r := e.chat(user, "cheap", "tokens:37300", nil); r.Status != 200 {
			e.t.Fatalf("chat %s: %d %s", user, r.Status, r.Raw)
		}
	}
}

// Meter values (docs/EXPORT.md): cost_cents and credits are the core's meter_value of the exact
// amount plus the customer's carry. Eight events of 3/8 cent send exactly 3 cents in all (values
// 1 at the 3rd, 6th and 8th event, the others carried, not sent); the carry is committed with
// the cursor, so a restarted exporter goes on from it; a crash between send and commit resends
// the same identifiers with the same values (recomputed from the committed carry), which Stripe
// deduplicates: nothing is counted twice and nothing is lost. credits: 8 x 0.45 credits = 3.6, 3
// sent, 3/5 carried.
func TestExportStripeMeterValues(t *testing.T) {
	e := setup(t)
	ctx := context.Background()
	for _, u := range []string{"alice", "bob"} {
		e.mustAdmin("PUT", "/v1/admin/users/"+u, map[string]any{"plan": "pro"}, 201)
	}
	mapCustomers(e, map[string]map[string]any{"alice": {"stripe": "cus_A"}, "bob": {"stripe": "cus_B"}})
	mb, url := newBilling(t, "sk_test_mock")
	cfg := gateway.ExportConfig{Name: "stripe", URL: url, Key: "sk_test_mock", Meter: "llm_cents", Value: "cost_cents",
		Batch: 3, Backoff: time.Millisecond, MaxBackoff: 5 * time.Millisecond}
	carryOf := func(customer string) string {
		t.Helper()
		cs, err := e.st.Carries(ctx, "stripe", cfg.Meter)
		if err != nil {
			t.Fatal(err)
		}
		c, ok := cs[customer]
		if !ok {
			return "none"
		}
		return c.Num + "/" + c.Den
	}

	// 4 events: 3/8, 6/8, 9/8 -> 1 (carry 1/8), 4/8. One value sent, the carry 1/2 committed.
	eighthCents(e, "alice", 4)
	x, err := e.srv.AddExporter(cfg)
	if err != nil {
		t.Fatal(err)
	}
	if err := x.RunOnce(ctx); err != nil {
		t.Fatal(err)
	}
	if got, n := stripeSum(mb); got["cus_A"] != 1 || n != 1 {
		t.Fatalf("after 4 events: %v in %d events", got, n)
	}
	if c := carryOf("cus_A"); c != "1/2" {
		t.Fatalf("carry after 4 events: %s", c)
	}
	st := e.mustAdmin("GET", "/v1/admin/exporters/stripe", nil, 200)
	if st.Body["skipped"] != float64(0) || !strings.Contains(st.Raw, `"carries":[{"customer":"cus_A","meter":"llm_cents","num":"1","den":"2"}]`) {
		t.Fatalf("status: %s", st.Raw)
	}

	// A restart: a new exporter (the old one gone) reads the committed carry and goes on.
	x.Stop()
	eighthCents(e, "alice", 4)
	x2, _ := e.srv.AddExporter(cfg)
	if err := x2.RunOnce(ctx); err != nil {
		t.Fatal(err)
	}
	if got, n := stripeSum(mb); got["cus_A"] != 3 || n != 3 {
		t.Fatalf("8 events of 3/8 cent: %v in %d events, want 3 cents in 3", got, n)
	}
	if c := carryOf("cus_A"); c != "0/1" {
		t.Fatalf("carry after 8 events: %s", c)
	}
	for _, ev := range mb.Stripe() {
		if ev.Get("payload[value]") != "1" {
			t.Fatalf("a value of %q sent", ev.Get("payload[value]"))
		}
	}

	// A crash between send and commit: bob's 8 events in pages of 3. Their values (1 at the 3rd,
	// 6th and 8th event) are computed in order before they are sent; the sends run ahead of the
	// commits, and the process dies before the first cursor commit.
	eighthCents(e, "bob", 8)
	cur0, _ := e.st.Cursor(ctx, "stripe")
	crashed := cfg
	crashed.AfterSend = func() error { return errors.New("crash") }
	xc, _ := e.srv.AddExporter(crashed)
	if err := xc.RunOnce(ctx); err == nil || err.Error() != "crash" {
		t.Fatalf("crash run: %v", err)
	}
	if cur1, _ := e.st.Cursor(ctx, "stripe"); cur1.Cursor != cur0.Cursor {
		t.Fatal("the cursor moved before the commit")
	}
	if c := carryOf("cus_B"); c != "none" {
		t.Fatalf("a carry was committed without the cursor: %s", c)
	}
	crashSent, _ := stripeSum(mb)
	if crashSent["cus_B"] < 1 || crashSent["cus_B"] > 3 {
		t.Fatalf("the crashed run sent %v", crashSent)
	}
	// The restart: the page is sent again from the committed carry (none: 0), so the same
	// identifier carries the same value; Stripe deduplicates it, and the rest goes on.
	e.clock.Add(3600)
	x3, _ := e.srv.AddExporter(cfg)
	if err := x3.RunOnce(ctx); err != nil {
		t.Fatal(err)
	}
	_, dups, _ := mb.Stats()
	if int64(dups) != crashSent["cus_B"] || mb.Conflicts() != 0 {
		t.Fatalf("after the restart: %d duplicates (want the %d sent before the crash), %d with another value", dups, crashSent["cus_B"], mb.Conflicts())
	}
	if got, _ := stripeSum(mb); got["cus_A"] != 3 || got["cus_B"] != 3 {
		t.Fatalf("after a crash between send and commit: %v, want 3 cents each", got)
	}
	if c := carryOf("cus_B"); c != "0/1" {
		t.Fatalf("bob's carry: %s", c)
	}

	// credits: the charge (1.2 x the cost, in credits of 1/100 USD) is 0.45 credits an event;
	// 8 events are 3.6 credits: 3 sent, 3/5 carried.
	mc, urlc := newBilling(t, "sk_test_mock")
	cc := cfg
	cc.URL, cc.Meter, cc.Value = urlc, "llm_credits", "credits"
	e.mustAdmin("POST", "/v1/admin/exporters/stripe/reset", map[string]any{"cursor": "0"}, 200)
	xcr, _ := e.srv.AddExporter(cc)
	if err := xcr.RunOnce(ctx); err != nil {
		t.Fatal(err)
	}
	if got, _ := stripeSum(mc); got["cus_A"] != 3 || got["cus_B"] != 3 {
		t.Fatalf("credits: %v, want 3 each", got)
	}
	cs, _ := e.st.Carries(ctx, "stripe", "llm_credits")
	if c := cs["cus_A"]; c.Num+"/"+c.Den != "3/5" {
		t.Fatalf("credits carry: %+v", c)
	}
	t.Logf("PASS meter values from the core: 8 x 3/8 cent = 3 cents sent (5 values of 0 carried), carry 1/2 committed and resumed after a restart, crash between send and commit resent with the same values (deduplicated, 0 conflicts), credits 8 x 0.45 = 3 sent + 3/5 carried")
}

// Metronome: batches of the configured size to /v1/ingest, transaction_id = event id, the
// properties' amounts the ledger's strings; retry after 500; replay deduplicated; totals equal.
func TestExportMetronome(t *testing.T) {
	e := setup(t)
	ctx := context.Background()
	for _, u := range []string{"alice", "bob"} {
		e.mustAdmin("PUT", "/v1/admin/users/"+u, map[string]any{"plan": "pro"}, 201)
	}
	mapCustomers(e, map[string]map[string]any{"alice": {"metronome": "m_A"}, "bob": {"metronome": "m_B"}})
	e.traffic(map[string]int{"alice": 4, "bob": 3})
	mb, url := newBilling(t, "mtr_mock")
	x, _ := e.srv.AddExporter(gateway.ExportConfig{Name: "metronome", URL: url, Key: "mtr_mock", Event: "llm_usage",
		Batch: 3, Backoff: time.Millisecond, MaxBackoff: 5 * time.Millisecond})
	mb.Fail(1, 500)
	if err := x.RunOnce(ctx); err != nil {
		t.Fatal(err)
	}
	_, _, batches := mb.Stats()
	if fmt.Sprint(batches) != "[3 3 1]" {
		t.Fatalf("batches %v", batches)
	}
	ledger := ledgerRows(t, e)
	evs := mb.Metronome()
	if len(evs) != len(ledger) {
		t.Fatalf("%d events for %d ledger rows", len(evs), len(ledger))
	}
	got := map[string]int64{}
	for id, ev := range evs {
		row := ledger[id]
		p := ev["properties"].(map[string]any)
		if ev["event_type"] != "llm_usage" || p["charge_num"] != row[3] || p["charge_den"] != row[4] || p["cost_num"] != row[1] ||
			p["cost_den"] != row[2] || p["tokens"] != row[5] {
			t.Fatalf("event %s: %v vs ledger %v", id, ev, row)
		}
		n, _ := strconv.ParseInt(p["tokens"].(string), 10, 64)
		got[ev["customer_id"].(string)] += n
	}
	want := tokensByUser(t, e)
	if got["m_A"] != want["alice"] || got["m_B"] != want["bob"] {
		t.Fatalf("totals %v vs %v", got, want)
	}
	e.mustAdmin("POST", "/v1/admin/exporters/metronome/reset", nil, 200)
	if err := x.RunOnce(ctx); err != nil {
		t.Fatal(err)
	}
	if _, dups, _ := mb.Stats(); dups != len(ledger) || len(mb.Metronome()) != len(ledger) {
		t.Fatalf("replay: %d duplicates, %d events", dups, len(mb.Metronome()))
	}
	t.Logf("PASS metronome exporter: batches %v, retry after 500, amounts = ledger strings, replay deduplicated, totals = ledger", batches)
}

// Background exporters (Start/Stop) under traffic: run with -race; at the end the provider has
// every mapped ledger event exactly once.
func TestExportConcurrent(t *testing.T) {
	e := setup(t)
	e.mustAdmin("PUT", "/v1/admin/users/alice", map[string]any{"plan": "pro"}, 201)
	mapCustomers(e, map[string]map[string]any{"alice": {"stripe": "cus_A", "metronome": "m_A"}})
	mb, url := newBilling(t, "k")
	xs, _ := e.srv.AddExporter(gateway.ExportConfig{Name: "stripe", URL: url, Key: "k", Meter: "m", Value: "requests",
		Batch: 3, Interval: 20 * time.Millisecond, Backoff: time.Millisecond})
	xm, _ := e.srv.AddExporter(gateway.ExportConfig{Name: "metronome", URL: url, Key: "k", Batch: 4,
		Interval: 20 * time.Millisecond, Backoff: time.Millisecond})
	xs.Start()
	xm.Start()
	done := make(chan struct{})
	go func() {
		defer close(done)
		for i := 0; i < 12; i++ {
			e.chat("alice", "cheap", "concurrent", nil)
			if i%4 == 0 {
				mb.Fail(1, 503)
			}
		}
	}()
	<-done
	deadline := time.Now().Add(10 * time.Second)
	for time.Now().Before(deadline) && (len(mb.Stripe()) < 12 || len(mb.Metronome()) < 12) {
		time.Sleep(20 * time.Millisecond)
	}
	xs.Stop()
	xm.Stop()
	if len(mb.Stripe()) != 12 || len(mb.Metronome()) != 12 {
		t.Fatalf("stripe %d, metronome %d of 12", len(mb.Stripe()), len(mb.Metronome()))
	}
	for _, ev := range mb.Stripe() {
		if ev.Get("payload[value]") != "1" {
			t.Fatalf("requests value %q", ev.Get("payload[value]"))
		}
	}
	t.Logf("PASS exporters in the background under traffic: 12 events each, once")
}

// An exporter's key is never in a log line, /metrics, an admin answer or the database, even when
// the provider refuses it.
func TestExportSecrets(t *testing.T) {
	e := setup(t)
	const secret = "test-key-do-not-leak-0123456789"
	var logs bytes.Buffer
	logTo(t, slog.NewTextHandler(&logs, nil))
	e.mustAdmin("PUT", "/v1/admin/users/alice", map[string]any{"plan": "pro"}, 201)
	mapCustomers(e, map[string]map[string]any{"alice": {"stripe": "cus_A"}})
	e.traffic(map[string]int{"alice": 1})
	_, url := newBilling(t, "another-key") // refuses ours: 401
	x, _ := e.srv.AddExporter(gateway.ExportConfig{Name: "stripe", URL: url, Key: secret, Meter: "m", Value: "tokens",
		Interval: 10 * time.Millisecond, Backoff: time.Millisecond})
	if err := x.RunOnce(context.Background()); err == nil {
		t.Fatal("a refused key should fail the run")
	}
	x.Start()
	time.Sleep(50 * time.Millisecond)
	x.Stop()
	st := e.mustAdmin("GET", "/v1/admin/exporters/stripe", nil, 200)
	if st.Body["last_error"] == nil || !strings.Contains(st.Raw, "401") {
		t.Fatalf("status: %s", st.Raw)
	}
	all := logs.String() + st.Raw + e.mustAdmin("GET", "/v1/admin/exporters", nil, 200).Raw +
		e.mustAdmin("GET", "/metrics", nil, 200).Raw + dumpDB(t, e)
	for _, a := range auditRows(t, e.st) {
		all += string(a.Before) + string(a.After)
	}
	if strings.Contains(all, secret) || strings.Contains(all, "do-not-leak") {
		t.Fatal("the exporter's key leaked")
	}
	t.Logf("PASS exporter secret: not in logs, /metrics, admin answers, audit or the database")
}
