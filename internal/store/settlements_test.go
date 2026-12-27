package store_test

import (
	"bytes"
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"testing"
	"time"

	"github.com/SPLOX-HQ/provant/internal/store"
	"github.com/SPLOX-HQ/provant/internal/testdb"
)

const price = `{"version":"opaque", "amounts":{"retail":{"unit":"u","value":9007199254740993}}}`

func reserveBody(id string) json.RawMessage {
	return json.RawMessage(`{"id":"` + id + `","model":"test"}`)
}
func commitBody(id string) json.RawMessage {
	return json.RawMessage(`{"id":"` + id + `", "book":"retail", "tokens":{"input":100}}`)
}

func settlementOK(t *testing.T, err error) {
	t.Helper()
	if err != nil {
		t.Fatal(err)
	}
}

func conflict(t *testing.T, err error) {
	t.Helper()
	if !errors.Is(err, store.ErrSettlementConflict) {
		t.Fatalf("want conflict, got %v", err)
	}
}

func openSettlementDB(t *testing.T, url string) *store.Store {
	t.Helper()
	s, err := store.Open(url)
	settlementOK(t, err)
	t.Cleanup(func() { s.Close() })
	return s
}

func addRecord(tx *store.Tx, id string) error {
	return tx.Apply([]store.Write{{InsertRecord: &store.RecordRow{Record: record(id, nil), Time: 1500}}}, false, 1500)
}

func priced(ctx context.Context, s *store.Store, id, operation string, payload json.RawMessage) error {
	return s.InLedger(ctx, []string{store.RecordKey(id)}, func(tx *store.Tx) error {
		if err := addRecord(tx, id); err != nil {
			return err
		}
		return tx.RecordPricing(id, json.RawMessage(price), operation, payload)
	})
}

// A charge is priced in the transaction that records it or not at all; the export carries the price
// exactly, and nothing of it for a charge without price books.
func TestPricingRows(t *testing.T) {
	ctx, s := t.Context(), open(t)
	settlementOK(t, s.InLedger(ctx, []string{store.RecordKey("unpriced")}, func(tx *store.Tx) error { return addRecord(tx, "unpriced") }))
	h, err := s.ExportHorizon(ctx)
	settlementOK(t, err)
	settlementOK(t, priced(ctx, s, "local", "", nil))
	for _, id := range []string{"unpriced", "missing"} {
		conflict(t, s.InLedger(ctx, []string{store.RecordKey(id)}, func(tx *store.Tx) error {
			return tx.RecordPricing(id, json.RawMessage(price), "", nil)
		}))
	}
	for _, bad := range []string{"null", "[]", "{", ""} {
		conflict(t, s.InLedger(ctx, []string{store.RecordKey("bad")}, func(tx *store.Tx) error {
			if err := addRecord(tx, "bad"); err != nil {
				return err
			}
			return tx.RecordPricing("bad", json.RawMessage(bad), "", nil)
		}))
	}
	conflict(t, s.PrepareSettlement(ctx, "local", "wallet", reserveBody("local")))
	h2, err := s.ExportHorizon(ctx)
	settlementOK(t, err)
	events, err := s.ExportPage(ctx, 0, h2, 20)
	settlementOK(t, err)
	if len(events) != 2 || events[0].Seq != h || events[0].Pricing != nil || string(events[1].Pricing) != price || events[1].Tokens.Input != 100 || events[1].Charge.Num != "18" {
		t.Fatalf("events: %+v", events)
	}
	b, err := json.Marshal(events)
	settlementOK(t, err)
	if bytes.Count(b, []byte(`"pricing":{`)) != 1 || !bytes.Contains(b, []byte("9007199254740993")) {
		t.Fatalf("export: %s", b)
	}
}

func TestSettlementAtomicReplay(t *testing.T) {
	ctx, s := t.Context(), open(t)
	const id = "req_atomic"
	reserve, actual := reserveBody(id), commitBody(id)
	conflict(t, s.ConfirmSettlement(ctx, id, "retail"))
	conflict(t, s.CancelSettlement(ctx, id))
	for range 2 {
		settlementOK(t, s.PrepareSettlement(ctx, id, "wallet", reserve))
	}
	conflict(t, s.PrepareSettlement(ctx, id, "other", reserve))
	conflict(t, s.PrepareSettlement(ctx, id, "wallet", json.RawMessage(`{"id":"req_atomic","model":"other"}`)))
	conflict(t, s.ReviewSettlement(ctx, id))
	conflict(t, priced(ctx, s, id, "commit", actual))
	for range 2 {
		settlementOK(t, s.ConfirmSettlement(ctx, id, "retail"))
	}
	conflict(t, s.ConfirmSettlement(ctx, id, "other"))
	conflict(t, s.PrepareSettlement(ctx, id, "wallet", reserve))
	conflict(t, priced(ctx, s, id, "", nil))
	conflict(t, priced(ctx, s, id, "release", actual))
	conflict(t, priced(ctx, s, id, "commit", commitBody("wrong")))
	conflict(t, priced(ctx, s, id, "commit", bytes.ReplaceAll(actual, []byte("retail"), []byte("other"))))
	abort := errors.New("abort after pricing")
	err := s.InLedger(ctx, []string{store.RecordKey(id)}, func(tx *store.Tx) error {
		if err := addRecord(tx, id); err != nil {
			return err
		}
		if err := tx.RecordPricing(id, json.RawMessage(price), "commit", actual); err != nil {
			return err
		}
		return abort
	})
	if !errors.Is(err, abort) {
		t.Fatalf("rollback: %v", err)
	}
	n, err := s.LedgerCount(ctx, id)
	settlementOK(t, err)
	p, err := s.PendingSettlements(ctx, "wallet", 10)
	settlementOK(t, err)
	if n != 0 || len(p) != 0 {
		t.Fatal("partial ledger/outbox commit")
	}
	settlementOK(t, priced(ctx, s, id, "commit", actual))
	p, err = s.PendingSettlements(ctx, "wallet", 10)
	settlementOK(t, err)
	if len(p) != 1 || p[0].State != "commit" || p[0].Book != "retail" || !bytes.Equal(p[0].Payload, actual) {
		t.Fatalf("commit: %+v", p)
	}
	replay := func(pricing, op string, payload json.RawMessage) error {
		return s.InLedger(ctx, []string{store.RecordKey(id)}, func(tx *store.Tx) error {
			return tx.RecordPricing(id, json.RawMessage(pricing), op, payload)
		})
	}
	settlementOK(t, replay(price, "commit", actual))
	conflict(t, replay(`{}`, "commit", actual))
	conflict(t, replay(price, "commit", append(actual, ' ')))
	conflict(t, replay(price, "review", actual))
	conflict(t, replay(price, "", nil))
	conflict(t, s.CancelSettlement(ctx, id))
	conflict(t, s.ReviewSettlement(ctx, id))
	conflict(t, s.FinishSettlement(ctx, id, "release"))
	for range 2 {
		settlementOK(t, s.FinishSettlement(ctx, id, "commit"))
	}
	settlementOK(t, replay(price, "commit", actual))
	conflict(t, s.DeferSettlement(ctx, id, time.Now().Unix()+60))
	p, err = s.PendingSettlements(ctx, "wallet", 10)
	settlementOK(t, err)
	if len(p) != 0 {
		t.Fatal("replay reopened settlement")
	}
}

func TestSettlementRecoveryAndRetry(t *testing.T) {
	ctx, url := t.Context(), testdb.URL(t)
	s := openSettlementDB(t, url)
	for _, id := range []string{"a", "b", "held", "manual", "priced", "other"} {
		dest := "wallet"
		if id == "other" {
			dest = "elsewhere"
		}
		settlementOK(t, s.PrepareSettlement(ctx, id, dest, reserveBody(id)))
		if id == "held" || id == "manual" || id == "priced" {
			settlementOK(t, s.ConfirmSettlement(ctx, id, "retail"))
		}
	}
	for range 2 {
		settlementOK(t, s.ReviewSettlement(ctx, "manual"))
	}
	settlementOK(t, priced(ctx, s, "priced", "review", commitBody("priced")))
	settlementOK(t, s.RecoverSettlements(ctx, "wallet", 1))
	p, err := s.PendingSettlements(ctx, "wallet", 1)
	settlementOK(t, err)
	if len(p) != 0 {
		t.Fatal("recovered live rows")
	}
	for range 2 {
		settlementOK(t, s.RecoverSettlements(ctx, "wallet", time.Now().Unix()+60))
	}
	settlementOK(t, s.ConfirmSettlement(ctx, "other", "retail"))
	conflict(t, s.CancelSettlement(ctx, "held"))
	conflict(t, s.ConfirmSettlement(ctx, "a", "retail"))
	conflict(t, s.FinishSettlement(ctx, "priced", "commit"))
	p, err = s.PendingSettlements(ctx, "wallet", 1)
	settlementOK(t, err)
	if len(p) != 1 || p[0].ID != "a" || p[0].State != "release" {
		t.Fatalf("first release: %+v", p)
	}
	settlementOK(t, s.DeferSettlement(ctx, "a", time.Now().Unix()+3600))
	settlementOK(t, s.CancelSettlement(ctx, "a"))
	settlementOK(t, s.Close())
	s = openSettlementDB(t, url)
	p, err = s.PendingSettlements(ctx, "wallet", 10)
	settlementOK(t, err)
	if len(p) != 1 || p[0].ID != "b" {
		t.Fatalf("defer lost or starved next row: %+v", p)
	}
	for range 2 {
		settlementOK(t, s.FinishSettlement(ctx, "b", "release"))
	}
	conflict(t, s.FinishSettlement(ctx, "b", "commit"))
	conflict(t, s.PrepareSettlement(ctx, "b", "wallet", reserveBody("b")))
	p, err = s.ReviewSettlements(ctx, "wallet", "", 2)
	settlementOK(t, err)
	if len(p) != 2 || p[0].ID != "held" || p[1].ID != "manual" || !bytes.Equal(p[0].Payload, reserveBody("held")) {
		t.Fatalf("review: %+v", p)
	}
	p, err = s.ReviewSettlements(ctx, "wallet", p[1].ID, 2)
	settlementOK(t, err)
	if len(p) != 1 || p[0].ID != "priced" || !bytes.Equal(p[0].Payload, commitBody("priced")) {
		t.Fatalf("review body: %+v", p)
	}
}

func TestSettlementRecoverBatches(t *testing.T) {
	s, ctx := open(t), t.Context()
	// More than two full recovery batches. The cutoff is exclusive, including
	// for a fresh confirmation at exactly that second.
	_, err := s.DB.Exec(`WITH RECURSIVE seq(i) AS (SELECT 1 UNION ALL SELECT i+1 FROM seq WHERE i < 515)
		INSERT INTO settlements(request_id, destination, state, payload, updated_at)
		SELECT 'stale-' || i, 'wallet', 'preparing', '{}', i FROM seq`)
	settlementOK(t, err)
	settlementOK(t, s.RecoverSettlements(ctx, "wallet", 515))
	p, err := s.PendingSettlements(ctx, "wallet", 600)
	settlementOK(t, err)
	if len(p) != 514 {
		t.Fatalf("recovered %d, want 514", len(p))
	}
	settlementOK(t, s.ConfirmSettlement(ctx, "stale-515", "retail"))
}

// TestSettlementRecoverBurst: 40,000 intents go stale in a table that the
// connection's statement knows as empty. One pass recovers them all in time.
func TestSettlementRecoverBurst(t *testing.T) {
	s, ctx := open(t), t.Context()
	s.DB.SetMaxOpenConns(1)
	for range 10 {
		settlementOK(t, s.RecoverSettlements(ctx, "wallet", 1))
	}
	_, err := s.DB.Exec(`WITH RECURSIVE seq(i) AS (SELECT 1 UNION ALL SELECT i+1 FROM seq WHERE i < 40000)
		INSERT INTO settlements(request_id, destination, state, payload, updated_at)
		SELECT 'stale-' || i, 'wallet', 'preparing', '{}', i FROM seq`)
	settlementOK(t, err)
	t0 := time.Now()
	settlementOK(t, s.RecoverSettlements(ctx, "wallet", 40001))
	t.Logf("PASS 40,000 stale intents recovered in %v", time.Since(t0).Round(time.Millisecond))
	p, err := s.PendingSettlements(ctx, "wallet", 40001)
	settlementOK(t, err)
	if len(p) != 40000 {
		t.Fatalf("recovered %d, want 40000", len(p))
	}
}

func TestSettlementPricingRace(t *testing.T) {
	ctx, url := t.Context(), testdb.URL(t)
	s, other := openSettlementDB(t, url), openSettlementDB(t, url)
	const id = "competing-prices"
	write := func(db *store.Store, pricing string) error {
		return db.InLedger(ctx, []string{store.RecordKey(id)}, func(tx *store.Tx) error {
			sl := store.EmptySlice()
			if err := tx.LoadRecord(sl, id); err != nil {
				return err
			}
			if len(sl.Records) == 0 {
				if err := addRecord(tx, id); err != nil {
					return err
				}
			}
			return tx.RecordPricing(id, json.RawMessage(pricing), "", nil)
		})
	}
	const alt = `{"version":"other"}`
	result := make(chan error, 1)
	go func() { result <- write(s, price) }()
	err := write(other, alt)
	first := <-result
	winner := price
	if first != nil {
		conflict(t, first)
		settlementOK(t, err)
		winner = alt
	} else {
		conflict(t, err)
	}
	settlementOK(t, write(other, winner))
	h, err := s.ExportHorizon(ctx)
	settlementOK(t, err)
	page, err := s.ExportPage(ctx, 0, h, 5)
	settlementOK(t, err)
	if len(page) != 1 || string(page[0].Pricing) != winner {
		t.Fatalf("price changed: %+v", page)
	}
}

// Separate pools exercise actual concurrent writers even on single-connection SQLite.
func TestSettlementRace(t *testing.T) {
	ctx, url := t.Context(), testdb.URL(t)
	s, other := openSettlementDB(t, url), openSettlementDB(t, url)
	for i := range 12 {
		id := fmt.Sprintf("race-%02d", i)
		settlementOK(t, s.PrepareSettlement(ctx, id, "wallet", reserveBody(id)))
		settlementOK(t, s.ConfirmSettlement(ctx, id, "retail"))
		start := make(chan struct{})
		result := make(chan error, 1)
		go func() { <-start; result <- priced(ctx, s, id, "commit", commitBody(id)) }()
		close(start)
		err := other.CancelSettlement(ctx, id)
		charge := <-result
		if charge == nil {
			conflict(t, err)
		} else {
			conflict(t, charge)
			settlementOK(t, err)
		}
		p, err := s.PendingSettlements(ctx, "wallet", 2)
		settlementOK(t, err)
		n, err := s.LedgerCount(ctx, id)
		settlementOK(t, err)
		if len(p) != 1 || p[0].ID != id || (p[0].State == "commit") != (charge == nil) || (n == 1) != (charge == nil) {
			t.Fatalf("torn transition: rows=%d, pending=%+v", n, p)
		}
		settlementOK(t, s.FinishSettlement(ctx, id, p[0].State))
	}
}
