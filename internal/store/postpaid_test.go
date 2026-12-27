package store_test

import (
	"bytes"
	"encoding/json"
	"errors"
	"sync"
	"sync/atomic"
	"testing"
	"time"

	"github.com/SPLOX-HQ/provant/internal/store"
	"github.com/SPLOX-HQ/provant/internal/testdb"
)

func binding(id string) store.SettlementIdentity {
	return store.SettlementIdentity{ID: id, User: "alice", Account: "org", Model: "default", Version: "rev:hash", Attributes: map[string]string{"scope": "trusted"}}
}

const offers = `{"first":{"unit":"u","value":0},"second":{"unit":"u","value":111}}`
const postPrice = `{"policy":"postpaid","account":"org","pricing_version":"rev:hash","attributes":{"scope":"trusted"},"amounts":` + offers + `}`

func postBody(id string) []byte {
	p, _ := json.Marshal(binding(id))
	return append(p[:len(p)-1], `,"amounts":`+offers+`,"tokens":{"input":100,"cache_read":0,"cache_write":0,"output":10,"reasoning":0}}`...)
}

// Reserved and postpaid calls in one database: after a crash an unconfirmed reserve is released, a
// hold waits for review and a commit for its delivery, and no row can take a state of the other policy.
func TestPoliciesInOneDatabase(t *testing.T) {
	ctx, s := t.Context(), open(t)
	_, err := s.DB.Exec(`INSERT INTO settlements(request_id,destination,state,book,payload,updated_at) VALUES
		('r','dest','preparing','','{"id":"r"}',1), ('h','dest','held','first','{"id":"h"}',1),
		('c','dest','commit','first','{"id":"c","book":"first"}',1)`)
	settlementOK(t, err)
	settlementOK(t, s.RecoverSettlements(ctx, "dest", 2))
	rows, err := s.PendingSettlements(ctx, "dest", 10)
	settlementOK(t, err)
	if len(rows) != 2 || rows[0].ID != "c" || string(rows[0].Payload) != `{"id":"c","book":"first"}` || rows[1].State != "release" {
		t.Fatalf("lost work: %+v", rows)
	}
	rows, err = s.ReviewSettlements(ctx, "dest", "", 10)
	settlementOK(t, err)
	if len(rows) != 1 || rows[0].ID != "h" || rows[0].Book != "first" {
		t.Fatal("lost hold")
	}
	conflict(t, s.AdmitPostpaid(ctx, "new", binding("h")))
	settlementOK(t, s.AdmitPostpaid(ctx, "new", binding("new")))
	for _, q := range []string{`UPDATE settlements SET state='release' WHERE request_id='new'`, `UPDATE settlements SET book='first' WHERE request_id='new'`, `UPDATE settlements SET state='admitted' WHERE request_id='r'`} {
		if _, err := s.DB.Exec(q); err == nil {
			t.Fatal("database allowed cross-policy transition", q)
		}
	}
}

func TestPostpaidAtomicAndReplay(t *testing.T) {
	ctx, s := t.Context(), open(t)
	const id = "req_post"
	p := binding(id)
	settlementOK(t, s.AdmitPostpaid(ctx, "dest", p))
	conflict(t, s.AdmitPostpaid(ctx, "dest", p))
	conflict(t, s.ConfirmSettlement(ctx, id, "first"))
	conflict(t, s.CancelSettlement(ctx, id))
	conflict(t, priced(ctx, s, id, "", nil))
	conflict(t, priced(ctx, s, id, "commit", commitBody(id)))
	abort := errors.New("rollback")
	record := func(body []byte, end string, rollback bool) error {
		return s.InLedger(ctx, []string{store.RecordKey(id)}, func(tx *store.Tx) error {
			tx.StreamEnd = end
			if err := addRecord(tx, id); err != nil {
				return err
			}
			if err := tx.RecordPricing(id, []byte(postPrice), "commit", body); err != nil {
				return err
			}
			if rollback {
				return abort
			}
			return nil
		})
	}
	actual := postBody(id)
	for _, v := range [][2]string{{`"trusted"`, `"untrusted"`}, {`"org"`, `"other"`}, {`"alice"`, `"bob"`}, {`"default"`, `"other"`}, {`"rev:hash"`, `"old"`}, {`"input":100`, `"input":99`}, {`"reasoning":0`, `"reasoning":null`}, {`"amounts":`, `"book":"","amounts":`}, {`"value":111`, `"value":112`}} {
		conflict(t, record(bytes.Replace(actual, []byte(v[0]), []byte(v[1]), 1), "", false))
	}
	conflict(t, record(actual, "cut", false))
	if !errors.Is(record(actual, "", true), abort) {
		t.Fatal("expected rollback")
	}
	n, err := s.LedgerCount(ctx, id)
	settlementOK(t, err)
	rows, err := s.PendingSettlements(ctx, "dest", 5)
	settlementOK(t, err)
	if n != 0 || len(rows) != 0 {
		t.Fatal("partial write")
	}
	settlementOK(t, record(actual, "clean", false))
	rows, err = s.PendingSettlements(ctx, "dest", 5)
	settlementOK(t, err)
	if len(rows) != 1 || rows[0].Book != "" || rows[0].State != "commit" || !bytes.Equal(rows[0].Payload, actual) {
		t.Fatalf("pending: %+v", rows)
	}
	conflict(t, s.CancelPostpaid(ctx, id))
	conflict(t, s.FinishSettlement(ctx, id, "release"))
	settlementOK(t, s.FinishSettlement(ctx, id, "commit"))
	replay := func(b []byte) error {
		return s.InLedger(ctx, []string{store.RecordKey(id)}, func(tx *store.Tx) error { return tx.RecordPricing(id, []byte(postPrice), "commit", b) })
	}
	settlementOK(t, replay(actual))
	conflict(t, replay(append(actual, ' ')))
	conflict(t, s.AdmitPostpaid(ctx, "dest", p))
	rows, err = s.PendingSettlements(ctx, "dest", 5)
	settlementOK(t, err)
	if len(rows) != 0 {
		t.Fatal("replay requeued")
	}
}

func TestPostpaidSingleDispatchAndCrash(t *testing.T) {
	ctx, u := t.Context(), testdb.URL(t)
	s := openSettlementDB(t, u)
	var wg sync.WaitGroup
	var winners atomic.Int32
	for range 12 {
		wg.Go(func() {
			err := s.AdmitPostpaid(ctx, "dest", binding("one"))
			if err == nil {
				winners.Add(1)
			} else if !errors.Is(err, store.ErrSettlementConflict) {
				t.Error(err)
			}
		})
	}
	wg.Wait()
	if winners.Load() != 1 {
		t.Fatalf("dispatches=%d", winners.Load())
	}
	settlementOK(t, s.AdmitPostpaid(ctx, "dest", binding("rejected")))
	settlementOK(t, s.CancelPostpaid(ctx, "rejected"))
	settlementOK(t, s.CancelPostpaid(ctx, "rejected"))
	s.Close()
	s = openSettlementDB(t, u)
	settlementOK(t, s.RecoverSettlements(ctx, "dest", time.Now().Unix()+1))
	rows, err := s.ReviewSettlements(ctx, "dest", "", 5)
	settlementOK(t, err)
	if len(rows) != 1 || rows[0].ID != "one" || rows[0].Book != "" || !bytes.Contains(rows[0].Payload, []byte("rev:hash")) {
		t.Fatalf("review: %+v", rows)
	}
	for _, id := range []string{"one", "rejected"} {
		conflict(t, s.AdmitPostpaid(ctx, "dest", binding(id)))
		conflict(t, s.CancelSettlement(ctx, id))
		conflict(t, s.InLedger(ctx, []string{store.RecordKey(id)}, func(tx *store.Tx) error {
			if err := addRecord(tx, id); err != nil {
				return err
			}
			return tx.RecordPricing(id, []byte(postPrice), "commit", postBody(id))
		}))
	}
	rows, err = s.PendingSettlements(ctx, "dest", 5)
	settlementOK(t, err)
	if len(rows) != 0 {
		t.Fatal("recovery scheduled wallet side effect")
	}
}
