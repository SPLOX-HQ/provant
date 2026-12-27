package store_test

import (
	"encoding/json"
	"testing"

	"github.com/SPLOX-HQ/provant/internal/store"
)

// A streamed row reads with its end, a row that was not streamed with none (no stream_end member in
// the export, "" from NotesOf).
func TestStreamEnd(t *testing.T) {
	ctx, s := t.Context(), open(t)
	insert := func(id, end string) {
		t.Helper()
		if err := s.InLedger(ctx, []string{store.RecordKey(id)}, func(tx *store.Tx) error {
			tx.StreamEnd = end
			return tx.Apply([]store.Write{{InsertRecord: &store.RecordRow{Record: record(id, nil), Time: 1500}}}, end != "", 1500)
		}); err != nil {
			t.Fatal(err)
		}
	}
	insert("big-1", "too_large")
	insert("cut-1", "cut")
	insert("plain-1", "")

	want := map[string]string{"big-1": "too_large", "cut-1": "cut", "plain-1": ""}
	for id, end := range want {
		if _, got, err := s.NotesOf(ctx, id); err != nil || got != end {
			t.Fatalf("NotesOf(%s): %q %v, want %q", id, got, err, end)
		}
	}
	h, err := s.ExportHorizon(ctx)
	if err != nil {
		t.Fatal(err)
	}
	evs, err := s.ExportPage(ctx, 0, h, 10)
	if err != nil {
		t.Fatal(err)
	}
	if len(evs) != len(want) {
		t.Fatalf("export events: %d", len(evs))
	}
	for _, e := range evs {
		b, _ := json.Marshal(e)
		var m map[string]any
		json.Unmarshal(b, &m)
		got, has := m["stream_end"]
		if end := want[e.ID]; (end == "") == has || (has && got != end) {
			t.Fatalf("export event %s: %s, want stream_end %q", e.ID, b, end)
		}
	}
	t.Logf("PASS stream ends on %s: streamed rows read too_large and cut, a row not streamed none", s.Dialect)
}
