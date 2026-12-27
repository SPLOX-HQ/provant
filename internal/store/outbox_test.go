package store_test

import (
	"context"
	"errors"
	"fmt"
	"sync"
	"testing"
	"time"

	"github.com/SPLOX-HQ/provant/internal/store"
)

func outboxEvents(prefix string, n int, now int64) []store.OutboxEvent {
	evs := make([]store.OutboxEvent, n)
	for i := range evs {
		id := fmt.Sprintf("%s%04d", prefix, i)
		evs[i] = store.OutboxEvent{ID: id, Group: id, Event: "usage.recorded", Body: `{"id":"` + id + `"}`, SinceMs: now, NextMs: now}
	}
	return evs
}

// TestOutbox is the webhook outbox's storage, on SQLite and on Postgres: events inserted in a
// ledger transaction exist only when it commits; a claim leases due events oldest first, a leased
// event is not claimed again until its lease runs out, a failed attempt schedules the next one and
// is recorded only by the lease's owner, a dead event is listed and made pending again with the
// same id, a delivered one is removed.
func TestOutbox(t *testing.T) {
	s := open(t)
	ctx := context.Background()
	const now = int64(1_800_000_000_000)

	// In the charge's transaction: rolled back with it, committed with it.
	boom := errors.New("boom")
	err := s.InLedger(ctx, []string{"record:x"}, func(tx *store.Tx) error {
		if err := tx.AddOutbox(outboxEvents("rb", 3, now)); err != nil {
			return err
		}
		return boom
	})
	if !errors.Is(err, boom) {
		t.Fatalf("rolled back transaction: %v", err)
	}
	if p, _, _, err := s.OutboxStats(ctx); err != nil || p != 0 {
		t.Fatalf("a rolled-back transaction left %d events (%v)", p, err)
	}
	if err := s.InLedger(ctx, []string{"record:y"}, func(tx *store.Tx) error {
		return tx.AddOutbox(outboxEvents("ev", 3, now))
	}); err != nil {
		t.Fatal(err)
	}
	if p, oldest, d, err := s.OutboxStats(ctx); err != nil || p != 3 || oldest != now || d != 0 {
		t.Fatalf("stats %d %d %d %v, want 3 pending since %d", p, oldest, d, err, now)
	}

	// Claim: oldest first, leased; a leased event is skipped until the lease runs out.
	got, err := s.ClaimOutbox(ctx, "a", now, now+30_000, 2)
	if err != nil || len(got) != 2 || got[0].ID != "ev0000" || got[1].ID != "ev0001" {
		t.Fatalf("claim a: %+v %v", got, err)
	}
	got, err = s.ClaimOutbox(ctx, "b", now+1, now+30_001, 10)
	if err != nil || len(got) != 1 || got[0].ID != "ev0002" {
		t.Fatalf("claim b (leased rows skipped): %+v %v", got, err)
	}
	if got, err = s.ClaimOutbox(ctx, "b", now+2, now+30_002, 10); err != nil || len(got) != 0 {
		t.Fatalf("claim while leased: %+v %v", got, err)
	}
	// a dies: its lease runs out, b takes the rows with the same ids.
	got, err = s.ClaimOutbox(ctx, "b", now+30_000, now+60_000, 10)
	if err != nil || len(got) != 2 || got[0].ID != "ev0000" {
		t.Fatalf("claim after the lease: %+v %v", got, err)
	}
	// a's late failure report does not touch b's lease.
	if err := s.OutboxFailed(ctx, "ev0000", "a", now+31_000, false, "status 500"); err != nil {
		t.Fatal(err)
	}
	if e, _ := s.OutboxGet(ctx, "ev0000"); e == nil || e.Attempts != 0 {
		t.Fatalf("a stale owner recorded an attempt: %+v", e)
	}
	// b's failure: attempts 1, not due before next.
	if err := s.OutboxFailed(ctx, "ev0000", "b", now+40_000, false, "status 500"); err != nil {
		t.Fatal(err)
	}
	// At now+39_999 only ev0002 (b's first lease ran out at now+30_001) is due.
	if got, _ = s.ClaimOutbox(ctx, "c", now+39_999, now+70_000, 10); len(got) != 1 || got[0].ID != "ev0002" {
		t.Fatalf("claim before ev0000's next attempt: %+v", got)
	}
	got, err = s.ClaimOutbox(ctx, "c", now+60_000, now+90_000, 10)
	if err != nil || len(got) != 2 || got[0].ID != "ev0000" || got[0].Attempts != 1 || got[0].LastError != "status 500" || got[1].ID != "ev0001" {
		t.Fatalf("claim after next: %+v %v", got, err)
	}
	// Delivered: removed. Dead: kept, listed, made pending again with the same id.
	if err := s.OutboxDelivered(ctx, "ev0001"); err != nil {
		t.Fatal(err)
	}
	if err := s.OutboxFailed(ctx, "ev0000", "c", now+70_000, true, "connection error"); err != nil {
		t.Fatal(err)
	}
	if p, _, d, _ := s.OutboxStats(ctx); p != 1 || d != 1 {
		t.Fatalf("stats after delivered+dead: pending %d dead %d", p, d)
	}
	dead, err := s.OutboxDead(ctx, 10)
	if err != nil || len(dead) != 1 || dead[0].ID != "ev0000" || dead[0].Attempts != 2 || dead[0].Body != `{"id":"ev0000"}` {
		t.Fatalf("dead: %+v %v", dead, err)
	}
	if err := s.RetryOutbox(ctx, "ev0002", now+80_000); !errors.Is(err, store.ErrNotDead) {
		t.Fatalf("retry of a pending event: %v", err)
	}
	if err := s.RetryOutbox(ctx, "ev0000", now+80_000); err != nil {
		t.Fatal(err)
	}
	if e, _ := s.OutboxGet(ctx, "ev0000"); e == nil || e.State != "pending" || e.Attempts != 0 || e.SinceMs != now+80_000 {
		t.Fatalf("retried: %+v", e)
	}
	// ev0000 again, and ev0002 whose lease (c's, to now+70_000) ran out.
	if got, _ = s.ClaimOutbox(ctx, "d", now+80_000, now+110_000, 10); len(got) != 2 || got[0].ID != "ev0000" || got[1].ID != "ev0002" {
		t.Fatalf("claim after retry: %+v", got)
	}
}

// TestOutboxClaimRace has 2 owners with 4 claimers each take 300 events in small claims at once:
// every event is claimed exactly once (Postgres: FOR UPDATE SKIP LOCKED).
func TestOutboxClaimRace(t *testing.T) {
	s := open(t)
	ctx := context.Background()
	const now = int64(1_800_000_000_000)
	if err := s.AddOutbox(ctx, outboxEvents("r", 300, now)); err != nil {
		t.Fatal(err)
	}
	var mu sync.Mutex
	seen := map[string]string{}
	var dup []string
	var wg sync.WaitGroup
	for o := 0; o < 2; o++ {
		for w := 0; w < 4; w++ {
			owner := fmt.Sprintf("owner%d", o)
			wg.Add(1)
			go func() {
				defer wg.Done()
				for empty := 0; empty < 3; {
					got, err := s.ClaimOutbox(ctx, owner, now, now+30_000, 7)
					if err != nil {
						continue // SQLite busy: claim again
					}
					if len(got) == 0 {
						empty++
						continue
					}
					mu.Lock()
					for _, e := range got {
						if prev, ok := seen[e.ID]; ok {
							dup = append(dup, e.ID+" by "+prev+" and "+owner)
						}
						seen[e.ID] = owner
					}
					mu.Unlock()
				}
			}()
		}
	}
	wg.Wait()
	if len(dup) > 0 || len(seen) != 300 {
		t.Fatalf("claimed %d of 300, twice: %v", len(seen), dup)
	}
}

// TestOutboxGroupOrder: the events of one group (one charge) are claimed one at a time, in order:
// the second only when the first is no longer pending (delivered or dead).
func TestOutboxGroupOrder(t *testing.T) {
	s := open(t)
	ctx := context.Background()
	const now = int64(1_800_000_000_000)
	evs := outboxEvents("g", 3, now)
	for i := range evs {
		evs[i].Group = "g0000"
	}
	evs = append(evs, outboxEvents("solo", 1, now)...)
	if err := s.AddOutbox(ctx, evs); err != nil {
		t.Fatal(err)
	}
	got, err := s.ClaimOutbox(ctx, "a", now, now+30_000, 10)
	if err != nil || len(got) != 2 || got[0].ID != "g0000" || got[1].ID != "solo0000" {
		t.Fatalf("first claim: %+v %v (want g0000 and solo0000)", got, err)
	}
	if got, _ = s.ClaimOutbox(ctx, "b", now+40_000, now+70_000, 10); len(got) != 2 || got[0].ID != "g0000" {
		t.Fatalf("after the lease: %+v (want g0000 and solo0000 again)", got)
	}
	s.OutboxDelivered(ctx, "g0000")
	if got, _ = s.ClaimOutbox(ctx, "b", now+40_001, now+70_001, 10); len(got) != 1 || got[0].ID != "g0001" {
		t.Fatalf("after g0000 delivered: %+v (want g0001)", got)
	}
	s.OutboxFailed(ctx, "g0001", "b", now+40_002, true, "status 500")
	if got, _ = s.ClaimOutbox(ctx, "b", now+40_003, now+70_003, 10); len(got) != 1 || got[0].ID != "g0002" {
		t.Fatalf("after g0001 dead: %+v (want g0002)", got)
	}
}

// TestOutboxClaimBurst: 20,000 events come at once to an outbox that was empty for a while, which the
// connection's statements and the database's statistics know only as empty. Claims stay fast and take
// no more than they ask for.
func TestOutboxClaimBurst(t *testing.T) {
	for _, analyzed := range []string{"with an event in it", "empty"} {
		t.Run("analyzed "+analyzed, func(t *testing.T) {
			s := open(t)
			ctx, cancel := context.WithTimeout(context.Background(), 30*time.Second)
			defer cancel()
			const now = int64(1_800_000_000_000)
			claim := func() []store.OutboxEvent {
				t.Helper()
				t0 := time.Now()
				got, err := s.ClaimOutbox(ctx, "a", now, now+30_000, 8)
				if err != nil {
					t.Fatalf("claim: %v after %v", err, time.Since(t0).Round(time.Millisecond))
				}
				return got
			}
			analyze := func(when string) {
				if when != analyzed {
					return
				}
				if _, err := s.DB.ExecContext(ctx, `ANALYZE webhook_outbox`); err != nil {
					t.Fatal(err)
				}
			}
			for i := range 10 {
				id := fmt.Sprintf("idle%d", i)
				if err := s.AddOutbox(ctx, outboxEvents(id, 1, now)); err != nil {
					t.Fatal(err)
				}
				analyze("with an event in it")
				if got := claim(); len(got) != 1 {
					t.Fatalf("%d events claimed from an outbox of one", len(got))
				}
				if err := s.OutboxDelivered(ctx, id+"0000"); err != nil {
					t.Fatal(err)
				}
				analyze("empty")
			}
			if err := s.AddOutbox(ctx, outboxEvents("burst", 20_000, now)); err != nil {
				t.Fatal(err)
			}
			t0 := time.Now()
			for i := range 10 {
				if got := claim(); len(got) != 8 || got[0].ID != fmt.Sprintf("burst%04d", 8*i) {
					t.Fatalf("claim %d: %d events, the first %+v", i, len(got), got[:min(1, len(got))])
				}
			}
			t.Logf("PASS 10 claims from a burst of 20,000 events in %v", time.Since(t0).Round(time.Millisecond))
		})
	}
}

// TestOutboxClaimPastBlocked: the receiver failed for 5,000 charges, so the first event of each has its
// next attempt later and the second waits for it. They do not hide the events behind them.
func TestOutboxClaimPastBlocked(t *testing.T) {
	s := open(t)
	ctx := context.Background()
	const now = int64(1_800_000_000_000)
	evs := outboxEvents("g", 10_000, now)
	for i := 0; i < len(evs); i += 2 {
		evs[i].NextMs = now + 60_000
		evs[i+1].Group = evs[i].Group
	}
	evs = append(evs, outboxEvents("solo", 3, now)...)
	if err := s.AddOutbox(ctx, evs); err != nil {
		t.Fatal(err)
	}
	t0 := time.Now()
	got, err := s.ClaimOutbox(ctx, "a", now, now+30_000, 8)
	if err != nil || len(got) != 3 || got[0].ID != "solo0000" || got[2].ID != "solo0002" {
		t.Fatalf("claim: %d events, %v (want the 3 at the end)", len(got), err)
	}
	t.Logf("PASS 3 events claimed past 5,000 that wait for another, in %v", time.Since(t0).Round(time.Millisecond))
	if got, err = s.ClaimOutbox(ctx, "a", now, now+30_000, 8); err != nil || len(got) != 0 {
		t.Fatalf("claim with only waiting events left: %+v %v", got, err)
	}
}
