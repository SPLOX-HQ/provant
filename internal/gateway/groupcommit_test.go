package gateway_test

import (
	"context"
	"errors"
	"fmt"
	"sort"
	"strings"
	"sync"
	"sync/atomic"
	"testing"
	"time"

	"github.com/SPLOX-HQ/provant/internal/store"
	"github.com/SPLOX-HQ/provant/internal/testdb"
)

// gcRequest is one chat request of the group-commit tests.
type gcRequest struct{ user, id string }

// gcScenario: two pro users of one account (5h limit 500 credits) and a prepaid user of the same
// account, requests of 60 credits each (cheap route, 5,000,000 input tokens): 8 for gc2 and gcp,
// and for gc1 the same X-Request-Id three times (three answers, three charges) and 6 more. gc1
// crosses its 80% warning and its limit with its 9th, gc2 its warning.
func gcScenario() []gcRequest {
	var rs []gcRequest
	for k := 0; k < 3; k++ {
		rs = append(rs, gcRequest{"gc1", "gc-dup"})
	}
	for i := 0; i < 8; i++ {
		for _, u := range []string{"gc1", "gc2", "gcp"} {
			if u == "gc1" && i >= 6 {
				continue
			}
			rs = append(rs, gcRequest{u, fmt.Sprintf("gc-%s-%d", u, i)})
		}
	}
	return rs
}

func gcUsers(e *env) {
	e.mustAdmin("POST", "/v1/admin/accounts", map[string]any{"id": "gca",
		"limits": []any{map[string]any{"name": "day", "window": map[string]any{"rolling_hours": 24}, "amount": 100000}}}, 201)
	for _, u := range []map[string]any{{"id": "gc1", "plan": "pro", "account": "gca"}, {"id": "gc2", "plan": "pro", "account": "gca"},
		{"id": "gcp", "plan": "prepaid", "account": "gca"}} {
		e.mustAdmin("POST", "/v1/admin/users", u, 201)
	}
	e.mustAdmin("POST", "/v1/admin/balances/account:gca/credit", map[string]any{"op_id": "gc-top", "amount": 485}, 200)
}

func gcSend(e *env, r gcRequest) resp {
	return e.chat(r.user, "cheap", "tokens:5000000 group commit", map[string]string{"X-Request-Id": r.id})
}

// gcState is everything the ledger holds after a scenario: the ledger rows (request id and its
// charge), every counter, the balances and the limit webhooks.
func gcState(t *testing.T, e *env) string {
	t.Helper()
	ctx := context.Background()
	var lines []string
	rows, err := e.st.DB.QueryContext(ctx, `SELECT client_request_id, charge_num, charge_den FROM ledger ORDER BY client_request_id`)
	if err != nil {
		t.Fatal(err)
	}
	for rows.Next() {
		var id, n, d string
		rows.Scan(&id, &n, &d)
		lines = append(lines, "ledger "+id+" "+n+"/"+d)
	}
	rows.Close()
	rows, err = e.st.DB.QueryContext(ctx, `SELECT scope, owner, limit_name, spent_num, spent_den FROM counters ORDER BY scope, owner, limit_name`)
	if err != nil {
		t.Fatal(err)
	}
	for rows.Next() {
		var sc, o, l, n, d string
		rows.Scan(&sc, &o, &l, &n, &d)
		lines = append(lines, "counter "+sc+":"+o+"/"+l+" "+n+"/"+d)
	}
	rows.Close()
	rows, err = e.st.DB.QueryContext(ctx, `SELECT owner, amount_num, amount_den FROM balances ORDER BY owner`)
	if err != nil {
		t.Fatal(err)
	}
	for rows.Next() {
		var o, n, d string
		rows.Scan(&o, &n, &d)
		lines = append(lines, "balance "+o+" "+n+"/"+d)
	}
	rows.Close()
	for _, ev := range []string{"limit.warning", "limit.reached", "balance.low"} {
		for _, h := range e.waitHooks(ev, nil, 0) {
			d, _ := h.Body["data"].(map[string]any)
			if w, ok := d["window"].(map[string]any); ok {
				lines = append(lines, fmt.Sprintf("webhook %s %v %v %v signed=%v", ev, w["scope"], w["owner"], w["limit"], h.SigValid))
			} else {
				lines = append(lines, fmt.Sprintf("webhook %s %v signed=%v", ev, d["owner"], h.SigValid))
			}
		}
	}
	sort.Strings(lines)
	return strings.Join(lines, "\n")
}

// TestGroupCommit (Postgres): the scenario's 25 requests held at the upstream and released at
// once land in group-committed batches (one writer, 5 ms wait: the charges of the same users in
// one batch, stepped one after another on the evolving slice); the ledger rows, counters,
// balances and limit webhooks equal those of the same requests sent one at a time; the client
// request id sent three times is three answers, three ledger rows and three charges.
func TestGroupCommit(t *testing.T) {
	if testdb.Backend() != "postgres" {
		t.Skip("group commit is the Postgres path (PROVANT_TEST_DB=postgres://...)")
	}
	t.Setenv("PROVANT_LEDGER_WRITERS", "1")
	t.Setenv("PROVANT_LEDGER_BATCH_WAIT_MS", "5")
	var mu sync.Mutex
	var sizes []int
	store.SetBatchCommitHook(func(n int) error {
		mu.Lock()
		sizes = append(sizes, n)
		mu.Unlock()
		return nil
	})
	t.Cleanup(func() { store.SetBatchCommitHook(nil) })

	// Batched: all requests at once.
	e := setup(t)
	gcUsers(e)
	reqs := gcScenario()
	gate := make(chan struct{})
	e.gate.Store(&gate)
	out := make([]resp, len(reqs))
	var wg sync.WaitGroup
	for i, r := range reqs {
		wg.Add(1)
		go func() { defer wg.Done(); out[i] = gcSend(e, r) }()
	}
	for k := range reqs {
		select {
		case <-e.entered:
		case <-time.After(20 * time.Second):
			e.gate.Store(nil)
			close(gate)
			wg.Wait()
			for i, r := range out {
				t.Logf("%s: %d %s", reqs[i].id, r.Status, r.Raw)
			}
			t.Fatalf("%d of %d requests reached the upstream", k, len(reqs))
		}
	}
	mu.Lock()
	sizes = nil
	mu.Unlock()
	e.gate.Store(nil)
	close(gate)
	wg.Wait()
	charged, dupFalse := 0, 0
	for i, r := range out {
		if r.Status != 200 || r.Header.Get("X-Provant-Charge-Error") != "" {
			t.Fatalf("%s: %d %q %s", reqs[i].id, r.Status, r.Header.Get("X-Provant-Charge-Error"), r.Raw)
		}
		if r.Header.Get("X-Provant-Charged") == "false" {
			dupFalse++
		} else {
			charged++
		}
	}
	mu.Lock()
	batches := append([]int{}, sizes...)
	mu.Unlock()
	maxBatch := 0
	for _, n := range batches {
		maxBatch = max(maxBatch, n)
	}
	// The client's X-Request-Id is not a ledger key: the 3 requests sharing gc-dup are 3 answers, so
	// 3 charges.
	if n, _ := e.rowsOf("gc-dup"); n != 3 || dupFalse != 0 || charged != len(reqs) {
		t.Fatalf("request id gc-dup: %d rows (want 3); %d answers charged=false (want 0), %d charged (want %d)", n, dupFalse, charged, len(reqs))
	}
	if maxBatch < 10 || len(batches) >= len(reqs) {
		t.Fatalf("batches %v: the charges did not land in shared batches", batches)
	}
	batched := gcState(t, e)

	// Sequential: the same requests one at a time, on a fresh database.
	s := setup(t)
	gcUsers(s)
	for _, r := range reqs {
		if a := gcSend(s, r); a.Status != 200 || a.Header.Get("X-Provant-Charge-Error") != "" {
			t.Fatalf("sequential %s: %d %s", r.id, a.Status, a.Raw)
		}
	}
	sequential := gcState(t, s)
	if batched != sequential {
		t.Fatalf("batched != sequential\n--- batched\n%s\n--- sequential\n%s", batched, sequential)
	}
	if !strings.Contains(batched, "webhook limit.reached user gc1 5h") || !strings.Contains(batched, "webhook limit.warning user gc2 5h") {
		t.Fatalf("expected limit webhooks missing:\n%s", batched)
	}
	t.Logf("PASS group commit: %d requests (3 with one request id) in batches %v (max %d); ledger rows, counters, balances and limit webhooks == the same requests one at a time (%d lines); gc-dup: 3 answers, 3 rows",
		len(reqs), batches, maxBatch, strings.Count(batched, "\n")+1)
}

// TestGroupCommitFailure (Postgres): the first batch's commit fails. None of its requests reports
// a charge (each answers X-Provant-Charge-Error: database, no X-Provant-Charge), none has a
// ledger row and no webhook fires for them; the requests of the other batches are charged and
// their webhooks fire once.
func TestGroupCommitFailure(t *testing.T) {
	if testdb.Backend() != "postgres" {
		t.Skip("group commit is the Postgres path (PROVANT_TEST_DB=postgres://...)")
	}
	t.Setenv("PROVANT_LEDGER_WRITERS", "1")
	t.Setenv("PROVANT_LEDGER_BATCH_WAIT_MS", "5")
	e := setup(t)
	e.mustAdmin("POST", "/v1/admin/users", map[string]any{"id": "gf1", "plan": "pro"}, 201)
	var failed atomic.Int64
	var armed atomic.Bool
	store.SetBatchCommitHook(func(n int) error {
		if armed.CompareAndSwap(true, false) {
			failed.Store(int64(n))
			return errors.New("test: batch commit refused")
		}
		return nil
	})
	t.Cleanup(func() { store.SetBatchCommitHook(nil) })
	send := func(prefix string, n int) []resp {
		gate := make(chan struct{})
		e.gate.Store(&gate)
		out := make([]resp, n)
		var wg sync.WaitGroup
		for i := 0; i < n; i++ {
			wg.Add(1)
			go func() { defer wg.Done(); out[i] = gcSend(e, gcRequest{"gf1", fmt.Sprintf("%s-%d", prefix, i)}) }()
		}
		for i := 0; i < n; i++ {
			<-e.entered
		}
		e.gate.Store(nil)
		close(gate)
		wg.Wait()
		return out
	}
	armed.Store(true)
	first := send("gf-a", 8)
	second := send("gf-b", 8)
	n := int(failed.Load())
	if n == 0 {
		t.Fatal("no batch commit was refused")
	}
	errs, ok := 0, 0
	for i, r := range append(first, second...) {
		id := fmt.Sprintf("gf-a-%d", i)
		if i >= 8 {
			id = fmt.Sprintf("gf-b-%d", i-8)
		}
		rows, _ := e.rowsOf(id)
		// A refused commit is never served uncharged: 503 store_unavailable.
		switch {
		case r.Status == 503 && errCode(r) == "store_unavailable":
			errs++
			if r.Header.Get("X-Provant-Charge") != "" || rows != 0 {
				t.Fatalf("%s: refused but X-Provant-Charge %q, %d ledger rows", id, r.Header.Get("X-Provant-Charge"), rows)
			}
		case r.Status == 200 && r.Header.Get("X-Provant-Charge-Error") == "":
			ok++
			if r.Header.Get("X-Provant-Charge") == "" || rows != 1 {
				t.Fatalf("%s: charged without X-Provant-Charge or with %d ledger rows", id, rows)
			}
		default:
			t.Fatalf("%s: %d %s (charge error %q)", id, r.Status, r.Raw, r.Header.Get("X-Provant-Charge-Error"))
		}
	}
	if errs != n || ok != 16-n {
		t.Fatalf("refused batch of %d: %d charge errors, %d charged", n, errs, ok)
	}
	// 60.0024 credits a charge, 5h limit 500: the warning (400) and the limit (500) fire once
	// each, only when the committed charges reach them.
	spent := ok * 60
	want := map[string]int{"limit.warning": 0, "limit.reached": 0}
	if spent >= 400 {
		want["limit.warning"] = 1
	}
	if spent >= 500 {
		want["limit.reached"] = 1
	}
	for ev, w := range want {
		if got := len(e.waitHooks(ev, func(d map[string]any) bool {
			w, _ := d["window"].(map[string]any)
			return w["owner"] == "gf1" && w["limit"] == "5h"
		}, w)); got != w {
			t.Fatalf("%s for gf1: %d webhooks, want %d (%d committed charges)", ev, got, w, ok)
		}
	}
	t.Logf("PASS group commit failure: the refused batch's %d requests answered 503 store_unavailable, no ledger row, no webhook; the other %d charged once (5h spent %d credits; warning %d, reached %d)",
		n, ok, spent, want["limit.warning"], want["limit.reached"])
}
