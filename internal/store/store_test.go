package store_test

import (
	"context"
	"encoding/json"
	"errors"
	"strconv"
	"sync"
	"testing"

	"github.com/SPLOX-HQ/provant/internal/core"
	"github.com/SPLOX-HQ/provant/internal/store"
	"github.com/SPLOX-HQ/provant/internal/testdb"
)

// The store does no arithmetic: these tests check that the rows ledger_step returns are written
// exactly and read back exactly, that a ledger transaction holds its keys, and the shared tables
// (health, audit). The ledger's arithmetic is the core's and is covered end to end.

func open(t *testing.T) *store.Store {
	t.Helper()
	s, err := store.Open(testdb.URL(t))
	if err != nil {
		t.Fatalf("open: %v", err)
	}
	t.Cleanup(func() { s.Close() })
	t.Logf("backend %s", s.Dialect)
	return s
}

func r(n, d string) core.Rat { return core.Rat{Num: json.Number(n), Den: json.Number(d)} }

func record(id string, w []store.Window) json.RawMessage {
	b, _ := json.Marshal(map[string]any{"request_id": id, "user": "alice", "plan": "free", "account": nil,
		"route": "default", "deployment": "d/x", "model": "m",
		"metered": map[string]any{"tokens": map[string]any{"input": 100, "cache_read": 0, "cache_write": 0, "output": 10, "reasoning": 0},
			"images": 0, "audio_seconds": r("0", "1"), "tool_calls": []any{}},
		"cost": r("3", "500"), "cost_tier": nil, "charge": r("18", "25"), "unit": "usd", "source": "markup",
		"charge_tier": nil, "windows": w, "balance": map[string]any{"scope": "user", "owner": "alice"},
		"labels": [][2]string{{"team", "a"}}})
	return b
}

func TestApplyAndLoad(t *testing.T) {
	s := open(t)
	ctx := context.Background()
	w := store.Window{Scope: "user", Owner: "alice", Limit: "month", Start: 1000, ResetsAt: 2000}
	alice := store.Owner{Scope: "user", ID: "alice"}
	writes := []store.Write{
		{InsertRecord: &store.RecordRow{Record: record("req-1", []store.Window{w}), Time: 1500}},
		{UpsertCounter: &store.Counter{Window: w, Spent: r("18", "25")}},
		{UpsertBalance: &store.BalanceRow{Owner: alice, Amount: r("-232", "25")}},
		{InsertOp: &store.Op{OpID: "op-1", Owner: alice, Amount: r("10", "1")}},
		{InsertMark: &store.Mark{Kind: "reached", Scope: "user", Owner: "alice", Limit: "month", Start: 1000}},
	}
	keys := []string{store.RecordKey("req-1"), store.WindowKey(w), store.BalanceKey(alice), store.OpKey("op-1")}
	if err := s.InLedger(ctx, keys, func(tx *store.Tx) error { return tx.Apply(writes, false, 1500) }); err != nil {
		t.Fatal(err)
	}
	// A second upsert replaces the absolute value.
	if err := s.InLedger(ctx, keys, func(tx *store.Tx) error {
		return tx.Apply([]store.Write{{UpsertCounter: &store.Counter{Window: w, Spent: r("1", "3")}}}, false, 1600)
	}); err != nil {
		t.Fatal(err)
	}
	var sl *store.Slice
	if err := s.InLedger(ctx, keys, func(tx *store.Tx) error {
		sl = store.EmptySlice()
		if err := tx.LoadRecord(sl, "req-1"); err != nil {
			return err
		}
		if err := tx.LoadWindow(sl, w); err != nil {
			return err
		}
		if err := tx.LoadBalance(sl, alice); err != nil {
			return err
		}
		return tx.LoadOp(sl, "op-1")
	}); err != nil {
		t.Fatal(err)
	}
	got, _ := json.Marshal(sl)
	var rec map[string]any
	json.Unmarshal(sl.Records[0].Record, &rec)
	if len(sl.Records) != 1 || sl.Records[0].Time != 1500 || rec["request_id"] != "req-1" {
		t.Fatalf("record: %s", got)
	}
	if len(sl.Counters) != 1 || sl.Counters[0].Spent != r("1", "3") || sl.Counters[0].Window != w {
		t.Fatalf("counter: %s", got)
	}
	if len(sl.Balances) != 1 || sl.Balances[0].Amount != r("-232", "25") {
		t.Fatalf("balance: %s", got)
	}
	if len(sl.Ops) != 1 || sl.Ops[0].Amount != r("10", "1") || sl.Ops[0].Owner != alice {
		t.Fatalf("op: %s", got)
	}
	if len(sl.Marks) != 1 || sl.Marks[0].Kind != "reached" {
		t.Fatalf("marks: %s", got)
	}
	// Absent keys load nothing.
	s.InLedger(ctx, nil, func(tx *store.Tx) error {
		e := store.EmptySlice()
		tx.LoadRecord(e, "nope")
		tx.LoadBalance(e, store.Owner{Scope: "account", ID: "nope"})
		tx.LoadOp(e, "nope")
		if len(e.Records)+len(e.Balances)+len(e.Ops) != 0 {
			t.Fatalf("absent rows loaded: %+v", e)
		}
		return nil
	})
	// Reads without locks.
	cs, _ := s.Counters(ctx, "user", "alice", 1500)
	if len(cs) != 1 || cs[0].Spent != r("1", "3") {
		t.Fatalf("counters %v", cs)
	}
	if cs, _ := s.Counters(ctx, "user", "alice", 2000); len(cs) != 0 {
		t.Fatalf("a reset window is not current: %v", cs)
	}
	if b, ok, _ := s.Balance(ctx, alice); !ok || b != r("-232", "25") {
		t.Fatalf("balance %v", b)
	}
	if n, _ := s.LedgerCount(ctx, "req-1"); n != 1 {
		t.Fatalf("ledger rows %d", n)
	}
	// A second insert of the same request id is refused by the key (ledger_step never asks for one).
	err := s.InLedger(ctx, keys, func(tx *store.Tx) error {
		return tx.Apply(writes[:1], false, 1500)
	})
	if err == nil {
		t.Fatal("duplicate ledger row accepted")
	}
	if n, _ := s.LedgerCount(ctx, "req-1"); n != 1 {
		t.Fatalf("ledger rows after duplicate %d", n)
	}
}

// Transactions on the same key run one after the other: a read-modify-write under InLedger loses
// no update (Postgres: advisory lock + FOR UPDATE; SQLite: one writer).
func TestLedgerSerializes(t *testing.T) {
	s := open(t)
	ctx := context.Background()
	w := store.Window{Scope: "user", Owner: "bob", Limit: "day", Start: 0, ResetsAt: 86400}
	var wg sync.WaitGroup
	for i := 0; i < 40; i++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			err := s.InLedger(ctx, []string{store.WindowKey(w)}, func(tx *store.Tx) error {
				sl := store.EmptySlice()
				if err := tx.LoadWindow(sl, w); err != nil {
					return err
				}
				n := int64(0)
				if len(sl.Counters) > 0 {
					json.Unmarshal([]byte(sl.Counters[0].Spent.Num), &n)
				}
				next, _ := json.Marshal(n + 1) // a counter of requests: the test's own stand-in for ledger_step
				return tx.Apply([]store.Write{{UpsertCounter: &store.Counter{Window: w, Spent: r(string(next), "1")}}}, false, 1)
			})
			if err != nil {
				t.Error(err)
			}
		}()
	}
	wg.Wait()
	sp, ok, _ := s.Counter(ctx, w)
	if !ok || sp != r("40", "1") {
		t.Fatalf("counter %v after 40 serialized increments", sp)
	}
}

func TestHealthTTL(t *testing.T) {
	s := open(t)
	ctx := context.Background()
	s.RecordHealth(ctx, "p/a", 100, true, 30, 5, 60)
	s.RecordHealth(ctx, "p/b", 150, false, 0, 7, 60)
	s.RecordHealth(ctx, "p/a", 200, true, 0, 9, 60) // drops the first (older than 200-60)
	hs, err := s.HealthSince(ctx, 0)
	if err != nil || len(hs) != 2 || hs["p/b"].LatencyMs == nil || *hs["p/b"].LatencyMs != 7 ||
		len(hs["p/a"].Failures) != 1 || hs["p/a"].Failures[0] != 200 || hs["p/a"].PausedUntil != 0 {
		t.Fatalf("health %v %v", hs, err)
	}
}

// TestHealthBounded: the health the core is told per request does not grow with the number of
// successes in the TTL: successes are one row per deployment, failures at most 50.
func TestHealthBounded(t *testing.T) {
	s := open(t)
	ctx := context.Background()
	for i := int64(0); i < 2000; i++ {
		s.RecordHealth(ctx, "p/a", 1000+i/10, false, 0, i, 300)
	}
	for i := int64(0); i < 120; i++ {
		s.RecordHealth(ctx, "p/b", 1100+i, true, 5, 0, 300)
	}
	var events int
	s.DB.QueryRow(`SELECT count(*) FROM health_events`).Scan(&events)
	hs, err := s.HealthSince(ctx, 900)
	if err != nil || events != 120 || *hs["p/a"].LatencyMs != 1999 || len(hs["p/b"].Failures) != 50 ||
		hs["p/b"].Failures[0] != 1100+70 || hs["p/b"].PausedUntil != 1100+119+5 {
		t.Fatalf("health: %d events, %+v %+v %v", events, hs["p/a"], hs["p/b"], err)
	}
	if hs, _ := s.HealthSince(ctx, 1300); hs["p/a"] != nil {
		t.Fatalf("a success older than the TTL: %+v", hs["p/a"])
	}
}

func TestAudit(t *testing.T) {
	s := open(t)
	ctx := context.Background()
	s.Audit(ctx, store.AuditRow{At: 1, Actor: "admin:x", Operation: "create_user", Target: "/v1/admin/users",
		Before: json.RawMessage("null"), After: json.RawMessage(`{"id":"u"}`)})
	s.Audit(ctx, store.AuditRow{At: 2, Actor: "mcp", Operation: "update_user", Target: "/v1/admin/users/u",
		Before: json.RawMessage(`{"id":"u"}`), After: json.RawMessage(`{"id":"u","frozen":true}`)})
	rows, err := s.AuditList(ctx, 10, 0)
	if err != nil || len(rows) != 2 || rows[0].Actor != "mcp" || rows[1].Operation != "create_user" || string(rows[1].Before) != "null" {
		t.Fatalf("audit %+v %v", rows, err)
	}
	var after map[string]any
	json.Unmarshal(rows[0].After, &after)
	if after["frozen"] != true {
		t.Fatalf("after %s", rows[0].After)
	}
	older, _ := s.AuditList(ctx, 10, rows[0].ID)
	if len(older) != 1 {
		t.Fatalf("before= %v", older)
	}
}

func TestMigrationsTwice(t *testing.T) {
	u := testdb.URL(t)
	for i := 0; i < 2; i++ {
		s, err := store.Open(u)
		if err != nil {
			t.Fatal(err)
		}
		s.Close()
	}
}

// TestLedgerBatch: a batch's events run in order on one transaction (an event reads what the
// earlier ones wrote) and commit once; an event that fails is left out and the others commit
// without it; a refused commit fails every event of the batch and writes nothing.
func TestLedgerBatch(t *testing.T) {
	s := open(t)
	ctx := context.Background()
	o := store.Owner{Scope: "user", ID: "lb"}
	// Each event reads the balance and writes it plus one (as text: the store adds nothing; the
	// test's events stand in for the core's step).
	add := func(fail bool) store.BatchEvent {
		return store.BatchEvent{Keys: []string{store.BalanceKey(o)}, Fn: func(tx *store.Tx) error {
			if fail {
				return errFail
			}
			sl := store.EmptySlice()
			if err := tx.LoadBalance(sl, o); err != nil {
				return err
			}
			n := 0
			if len(sl.Balances) == 1 {
				n = atoi(string(sl.Balances[0].Amount.Num))
			}
			return tx.Apply([]store.Write{{UpsertBalance: &store.BalanceRow{Owner: o, Amount: r(itoa(n+1), "1")}}}, false, 0)
		}}
	}
	errs := s.LedgerBatch(ctx, []store.BatchEvent{add(false), add(false), add(true), add(false)})
	if errs[0] != nil || errs[1] != nil || errs[2] != errFail || errs[3] != nil {
		t.Fatalf("errors %v", errs)
	}
	if b, _, _ := s.Balance(ctx, o); string(b.Num) != "3" {
		t.Fatalf("balance %v after 3 committed events, want 3", b.Num)
	}
	store.SetBatchCommitHook(func(int) error { return errFail })
	errs = s.LedgerBatch(ctx, []store.BatchEvent{add(false), add(false)})
	store.SetBatchCommitHook(nil)
	if errs[0] != errFail || errs[1] != errFail {
		t.Fatalf("refused commit: errors %v", errs)
	}
	if b, _, _ := s.Balance(ctx, o); string(b.Num) != "3" {
		t.Fatalf("balance %v after a refused commit, want 3", b.Num)
	}
	t.Logf("PASS ledger batch (%s): 4 events in order, the failing one left out (balance 3); a refused commit writes nothing", s.Dialect)
}

var errFail = errors.New("test: event fails")

func atoi(s string) int { n, _ := strconv.Atoi(s); return n }
func itoa(n int) string { return strconv.Itoa(n) }
