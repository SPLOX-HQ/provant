package store_test

import (
	"bytes"
	"context"
	"errors"
	"fmt"
	"sync"
	"testing"

	"github.com/SPLOX-HQ/provant/internal/store"
	"github.com/SPLOX-HQ/provant/internal/testdb"
)

func turnKey(t *testing.T, seed byte) *store.TurnCipher {
	t.Helper()
	c, err := store.NewTurnCipher(bytes.Repeat([]byte{seed}, 32))
	if err != nil {
		t.Fatal(err)
	}
	return c
}

func addTurn(s *store.Store, c *store.TurnCipher, turn store.Turn) error {
	return s.InLedger(context.Background(), []string{store.RecordKey(turn.RequestID)}, func(tx *store.Tx) error {
		return tx.AppendTurn(c, turn, 100)
	})
}

func storedTurn(id, parent string) store.Turn {
	return store.Turn{Scope: "tenant:user:route", ID: id, Parent: parent, RequestID: "req-" + id, ExpiresAt: 500, Data: []byte("opaque reasoning for " + id)}
}

func TestTurnsBranchRestart(t *testing.T) {
	ctx := context.Background()
	url := testdb.URL(t)
	s, err := store.Open(url)
	if err != nil {
		t.Fatal(err)
	}
	defer func() {
		if s != nil {
			s.Close()
		}
	}()
	c := turnKey(t, 1)
	a := storedTurn("a", "")
	if err := addTurn(s, c, a); err != nil {
		t.Fatal(err)
	}
	if err := addTurn(s, c, a); err == nil {
		t.Fatal("overwrote a committed id")
	}
	var wg sync.WaitGroup
	for _, id := range []string{"b1", "b2"} {
		wg.Add(1)
		go func() {
			defer wg.Done()
			b := storedTurn(id, "a")
			b.ExpiresAt = 900
			if err := addTurn(s, c, b); err != nil {
				t.Error(err)
			}
		}()
	}
	wg.Wait()
	if err := s.Close(); err != nil {
		t.Fatal(err)
	}
	s, err = store.Open(url)
	if err != nil {
		t.Fatal(err)
	}
	c = turnKey(t, 1)
	for _, id := range []string{"b1", "b2"} {
		branch, err := s.LoadTurns(ctx, c, a.Scope, id, 499)
		if err != nil || len(branch) != 2 || branch[0].ID != "a" || !bytes.Equal(branch[0].Data, a.Data) || branch[1].ID != id || branch[1].ExpiresAt != 500 || !bytes.Equal(branch[1].Data, storedTurn(id, "a").Data) {
			t.Fatalf("broken branch %s: len=%d err=%v", id, len(branch), err)
		}
	}
	var payload []byte
	if err := s.DB.QueryRow(`SELECT payload FROM conversation_turns WHERE response_id='a'`).Scan(&payload); err != nil {
		t.Fatal(err)
	}
	if bytes.Contains(payload, a.Data) {
		t.Fatal("plaintext in db")
	}
	for _, tc := range []struct {
		scope string
		key   *store.TurnCipher
		now   int64
	}{{"other", c, 100}, {a.Scope, turnKey(t, 2), 100}, {a.Scope, c, 500}} {
		if got, err := s.LoadTurns(ctx, tc.key, tc.scope, "b1", tc.now); !errors.Is(err, store.ErrTurnUnavailable) || got != nil {
			t.Fatalf("unavailable turn: len=%d err=%v", len(got), err)
		}
	}
	if n, err := s.PurgeTurns(ctx, 499); err != nil || n != 0 {
		t.Fatalf("early purge: %d %v", n, err)
	}
	if n, err := s.PurgeTurns(ctx, 500); err != nil || n != 3 {
		t.Fatalf("expiry: %d %v", n, err)
	}
	if err := addTurn(s, c, storedTurn("orphan", "b2")); !errors.Is(err, store.ErrTurnUnavailable) {
		t.Fatalf("missing parent: %v", err)
	}
}

func TestTurnsRejectTamper(t *testing.T) {
	s := open(t)
	c := turnKey(t, 1)
	for i, stmt := range []string{
		`UPDATE conversation_turns SET parent_id='x' WHERE response_id='b'`,
		`UPDATE conversation_turns SET expires_at=900 WHERE response_id='a'`,
		`UPDATE conversation_turns SET request_id='forged' WHERE response_id='a'`,
		`UPDATE conversation_turns SET payload=(SELECT payload FROM conversation_turns WHERE response_id='x') WHERE response_id='a'`,
		`UPDATE conversation_turns SET chain_bytes=1 WHERE response_id='b'`,
		`DELETE FROM conversation_turns WHERE response_id='a'`,
	} {
		t.Run(fmt.Sprint(i), func(t *testing.T) {
			if _, err := s.DB.Exec(`DELETE FROM conversation_turns`); err != nil {
				t.Fatal(err)
			}
			for _, a := range []store.Turn{storedTurn("a", ""), storedTurn("x", ""), storedTurn("b", "a"), storedTurn("c", "b")} {
				if err := addTurn(s, c, a); err != nil {
					t.Fatal(err)
				}
			}
			if _, err := s.DB.Exec(stmt); err != nil {
				t.Fatal(err)
			}
			got, err := s.LoadTurns(context.Background(), c, storedTurn("a", "").Scope, "c", 200)
			if !errors.Is(err, store.ErrTurnUnavailable) || got != nil {
				t.Fatalf("corrupt branch: len=%d err=%v", len(got), err)
			}
		})
	}
}

func TestTurnsAtomicLedger(t *testing.T) {
	s := open(t)
	c := turnKey(t, 1)
	ctx := context.Background()
	a := storedTurn("a", "")
	aborted := errors.New("abort transaction after both writes")
	apply := func(tx *store.Tx) error {
		if err := tx.Apply([]store.Write{{InsertRecord: &store.RecordRow{Record: record(a.RequestID, nil), Time: 100}}}, false, 100); err != nil {
			return err
		}
		return tx.AppendTurn(c, a, 100)
	}
	keys := []string{store.RecordKey(a.RequestID)}
	if err := s.InLedger(ctx, keys, func(tx *store.Tx) error {
		if err := apply(tx); err != nil {
			return err
		}
		return aborted
	}); !errors.Is(err, aborted) {
		t.Fatal(err)
	}
	if _, err := s.LoadTurns(ctx, c, a.Scope, a.ID, 100); !errors.Is(err, store.ErrTurnUnavailable) {
		t.Fatalf("turn survived rollback: %v", err)
	}
	if err := s.InLedger(ctx, keys, apply); err != nil {
		t.Fatal(err)
	}
	for _, table := range []string{"ledger", "conversation_turns"} {
		var n int
		if err := s.DB.QueryRow(`SELECT count(*) FROM ` + table).Scan(&n); err != nil || n != 1 {
			t.Fatalf("%s: %d %v", table, n, err)
		}
	}
}

func TestTurnsBounded(t *testing.T) {
	if _, err := store.NewTurnCipher([]byte{1}); err == nil {
		t.Fatal("short key accepted")
	}
	s := open(t)
	c := turnKey(t, 1)
	ctx := context.Background()
	// Build the fixture in batches: a request's deadline need not cover 2,048 writes.
	const batch = 128
	var prev string
	for start := 0; start < 2048; start += batch {
		if err := s.InLedger(ctx, []string{"turns"}, func(tx *store.Tx) error {
			parent := prev
			for i := start; i < min(start+batch, 2048); i++ {
				x := storedTurn(fmt.Sprint(i), parent)
				if err := tx.AppendTurn(c, x, 100); err != nil {
					return err
				}
				parent = x.ID
			}
			return nil
		}); err != nil {
			t.Fatalf("setup at turn %d: %v", start, err)
		}
		prev = fmt.Sprint(min(start+batch, 2048) - 1)
	}
	if err := addTurn(s, c, storedTurn("over", prev)); !errors.Is(err, store.ErrTurnLimit) {
		t.Fatalf("depth: %v", err)
	}
	got, err := s.LoadTurns(ctx, c, storedTurn("a", "").Scope, prev, 110)
	if err != nil || len(got) != 2048 {
		t.Fatalf("long branch: len=%d err=%v", len(got), err)
	}
	big := storedTurn("big", "0")
	big.Data = make([]byte, 32<<20)
	if err := addTurn(s, c, big); !errors.Is(err, store.ErrTurnLimit) {
		t.Fatalf("bytes: %v", err)
	}
}
