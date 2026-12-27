package store_test

import (
	"fmt"
	"sync"
	"testing"
	"time"

	"github.com/SPLOX-HQ/provant/internal/testdb"
)

func TestLivenessConcurrentAdmission(t *testing.T) {
	ctx, url := t.Context(), testdb.URL(t)
	a, b := openSettlementDB(t, url), openSettlementDB(t, url)
	// Requests disagree on time by more than the TTL. Cleanup runs on a
	// second connection and every claim must still observe the same winner.
	var wg sync.WaitGroup
	winners := make(chan string, 12)
	for i := range cap(winners) {
		wg.Go(func() {
			holder, err := a.AdmitPostpaidWithKey(ctx, "dest", binding(fmt.Sprint("id", i)), "scope", "key", int64(2*i), 1)
			if err != nil {
				t.Error(err)
			}
			winners <- holder
		})
		wg.Go(func() {
			if n, err := b.PurgeIdempotency(ctx, 1000); n != 0 || err != nil {
				t.Errorf("purged %d: %v", n, err)
			}
		})
	}
	wg.Wait()
	close(winners)
	winner := <-winners
	for id := range winners {
		if id != winner {
			t.Fatalf("multiple winners: %s and %s", id, winner)
		}
	}
	var n int
	settlementOK(t, b.DB.QueryRow(`SELECT count(*) FROM settlements`).Scan(&n))
	if n != 1 {
		t.Fatalf("admitted %d requests", n)
	}
	// A failed admission must roll back a new claim as well.
	_, err := b.AdmitPostpaidWithKey(ctx, "dest", binding(winner), "scope", "other", 100, 10)
	conflict(t, err)
	holder, err := a.ClaimIdempotency(ctx, "scope", "other", "fresh", 101, 10)
	settlementOK(t, err)
	if holder != "fresh" {
		t.Fatal("orphan key after rollback")
	}
}

func TestLivenessIdempotencyExpiry(t *testing.T) {
	ctx, url := t.Context(), testdb.URL(t)
	a, b := openSettlementDB(t, url), openSettlementDB(t, url)
	for _, id := range []string{"live", "ambiguous", "crashed", "rejected"} {
		holder, err := a.ClaimIdempotency(ctx, "scope", id, id, 100, 1)
		settlementOK(t, err)
		if holder != id {
			t.Fatal(holder)
		}
		settlementOK(t, a.AdmitPostpaid(ctx, "dest", binding(id)))
	}
	settlementOK(t, a.CancelPostpaid(ctx, "rejected"))
	settlementOK(t, a.ReviewSettlement(ctx, "ambiguous"))
	_, err := a.DB.Exec(`UPDATE settlements SET updated_at=1 WHERE request_id='crashed'`)
	settlementOK(t, err)
	settlementOK(t, b.RecoverStaleSettlements(ctx, "dest", 26*time.Hour))
	rows, err := b.ReviewSettlements(ctx, "dest", "", 10)
	settlementOK(t, err)
	if len(rows) != 2 || rows[0].ID != "ambiguous" || rows[1].ID != "crashed" {
		t.Fatal("expected both ambiguous and crashed admissions in review")
	}
	check := func() {
		t.Helper()
		for _, id := range []string{"live", "ambiguous", "crashed"} {
			holder, err := b.ClaimIdempotency(ctx, "scope", id, "retry", 200, 1)
			settlementOK(t, err)
			if holder != id {
				t.Errorf("expired %s key reclaimed by %s", id, holder)
			}
		}
	}
	check()
	n, err := b.PurgeIdempotency(ctx, 300)
	settlementOK(t, err)
	if n != 1 {
		t.Errorf("purged %d claims, want only definitive rejection", n)
	}
	check()
	settlementOK(t, a.CancelPostpaid(ctx, "live"))
	holder, err := b.ClaimIdempotency(ctx, "scope", "live", "retry", 301, 1)
	settlementOK(t, err)
	if holder != "retry" {
		t.Error("expired key not reusable after cancellation")
	}
}
