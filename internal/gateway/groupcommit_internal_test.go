package gateway

import (
	"context"
	"fmt"
	"runtime"
	"sync"
	"sync/atomic"
	"testing"
	"time"
	"weak"

	"github.com/SPLOX-HQ/provant/internal/store"
	"github.com/SPLOX-HQ/provant/internal/testdb"
)

// TestLedgerWriterLetsGo: a writer keeps nothing of a batch it committed. An event holds its request, and
// the request the configuration it ran on: an event left behind keeps that configuration in memory until
// the writer meets a batch as large again.
func TestLedgerWriterLetsGo(t *testing.T) {
	t.Setenv("PROVANT_LEDGER_WRITERS", "1")
	st, err := store.Open(testdb.URL(t))
	if err != nil {
		t.Fatal(err)
	}
	defer st.Close()
	var largest atomic.Int64
	store.SetBatchCommitHook(func(n int) error {
		largest.Store(max(largest.Load(), int64(n)))
		return nil
	})
	defer store.SetBatchCommitHook(nil)
	w := newLedgerWriter(st)
	defer w.close()

	const events = 40
	type request struct{ body [4 << 10]byte }
	requests := make([]weak.Pointer[request], events)
	var wg sync.WaitGroup
	submit := func(name string, fn func(*store.Tx) error) {
		wg.Go(func() {
			if err := w.do(context.Background(), "one", store.BatchEvent{Keys: []string{"test:" + name}, Fn: fn}); err != nil {
				t.Errorf("event %s: %v", name, err)
			}
		})
	}
	// The first event keeps the writer busy until the others wait: they make one batch.
	busy, queued := make(chan struct{}), make(chan struct{})
	submit("first", func(*store.Tx) error { close(busy); <-queued; return nil })
	<-busy
	for i := range events {
		r := new(request)
		requests[i] = weak.Make(r)
		submit(fmt.Sprint(i), func(*store.Tx) error { r.body[0]++; return nil })
	}
	if !until(5*time.Second, func() bool { return len(w.in[0]) == events }) {
		t.Fatalf("%d of %d events queued", len(w.in[0]), events)
	}
	close(queued)
	wg.Wait()
	if n := largest.Load(); n != events {
		t.Fatalf("largest batch %d, want %d: the test shows nothing", n, events)
	}

	held := func() (n int) {
		runtime.GC()
		for _, r := range requests {
			if r.Value() != nil {
				n++
			}
		}
		return n
	}
	if !until(5*time.Second, func() bool { return held() == 0 }) {
		t.Fatalf("%d of the %d committed events are still held", held(), events)
	}
}

func until(d time.Duration, ok func() bool) bool {
	for end := time.Now().Add(d); time.Now().Before(end); time.Sleep(10 * time.Millisecond) {
		if ok() {
			return true
		}
	}
	return ok()
}
