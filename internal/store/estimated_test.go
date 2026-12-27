package store_test

import (
	"encoding/json"
	"testing"

	"github.com/SPLOX-HQ/provant/internal/store"
)

// A row charged by the provider's counts reads as not estimated (empty parts in the ledger rows, no
// estimated member in the export), a row with an estimated record reads with the record's parts, in
// its order.
func TestEstimatedParts(t *testing.T) {
	ctx, s := t.Context(), open(t)
	insert := func(id string, rec json.RawMessage) {
		t.Helper()
		if err := s.InLedger(ctx, []string{store.RecordKey(id)}, func(tx *store.Tx) error {
			return tx.Apply([]store.Write{{InsertRecord: &store.RecordRow{Record: rec, Time: 1500}}}, false, 1500)
		}); err != nil {
			t.Fatal(err)
		}
	}
	insert("plain-1", record("plain-1", nil))
	var rec map[string]any
	json.Unmarshal(record("est-1", nil), &rec)
	rec["estimated"], rec["estimated_parts"] = true, []string{"input", "output"}
	est, _ := json.Marshal(rec)
	insert("est-1", est)

	rows, err := s.Ledger(ctx, 0, 1<<40)
	if err != nil {
		t.Fatal(err)
	}
	parts := map[string]string{}
	for _, r := range rows {
		parts[r.RequestID] = r.EstimatedParts
	}
	if len(rows) != 2 || parts["plain-1"] != "" || parts["est-1"] != "input,output" {
		t.Fatalf("ledger rows: %+v", parts)
	}
	h, err := s.ExportHorizon(ctx)
	if err != nil {
		t.Fatal(err)
	}
	evs, err := s.ExportPage(ctx, 0, h, 10)
	if err != nil {
		t.Fatal(err)
	}
	for _, e := range evs {
		b, _ := json.Marshal(e)
		var m map[string]any
		json.Unmarshal(b, &m)
		_, hasEst := m["estimated"]
		_, hasParts := m["estimated_parts"]
		switch e.ID {
		case "plain-1":
			if hasEst || hasParts {
				t.Fatalf("a row with the provider's counts reads as estimated: %s", b)
			}
		case "est-1":
			if !e.Estimated || len(e.EstimatedParts) != 2 || e.EstimatedParts[0] != "input" || e.EstimatedParts[1] != "output" {
				t.Fatalf("estimated row: %s", b)
			}
		}
	}
	if len(evs) != 2 {
		t.Fatalf("export events: %d", len(evs))
	}
	t.Logf("PASS estimated parts on %s: the row with the provider's counts reads as not estimated, the estimated row reads input,output", s.Dialect)
}
