package gateway

import (
	"context"
	"errors"
	"hash/fnv"
	"sync"
	"sync/atomic"
	"time"

	"github.com/SPLOX-HQ/provant/internal/envint"
	"github.com/SPLOX-HQ/provant/internal/store"
)

// Group commit (Postgres): a charge's ledger transaction is not run by its request. It is handed
// to a ledger writer, which takes it with the other charges waiting (at most ledgerBatchMax, and
// for at most PROVANT_LEDGER_BATCH_WAIT_MS after the first) and runs them in one transaction
// (store.LedgerBatch): the union of their keys locked in sorted order, then one ledger_step_h per
// event in arrival order, each on the slice as the earlier events of the batch left it, then one
// commit. Each request waits for its batch's commit before it sets its headers and sends its
// webhooks. A request id met twice (in one batch or across batches) reads its own row back and
// writes nothing the second time, as with one transaction per charge. SQLite keeps one
// transaction per charge (one writer at a time anyway).
//
// The writers are shards: a charge goes to the writer of its owner (its account when it has one,
// else its user; shardOf), so the charges of one user or account queue on one writer and land in
// its batches in arrival order, and two writers' batches rarely lock the same keys. (With one
// shared queue every full batch would lock some key another writer's batch holds, and the batches
// would run one after another.)

const (
	// ledgerBatchMax bounds a batch: at most this many charge events per transaction.
	ledgerBatchMax = 64
	// ledgerBatchWaitMax bounds PROVANT_LEDGER_BATCH_WAIT_MS.
	ledgerBatchWaitMax = 5 * time.Millisecond
)

// ledgerBatchWait is how long a writer waits for more events after the first of a batch:
// PROVANT_LEDGER_BATCH_WAIT_MS (default 0: it takes what is queued, so a batch forms only while
// the writers are busy; at most 5 ms).
func ledgerBatchWait() time.Duration {
	return min(time.Duration(envint.Get("PROVANT_LEDGER_BATCH_WAIT_MS", 0, 1))*time.Millisecond, ledgerBatchWaitMax)
}

// ledgerWriters is how many batches run at once: PROVANT_LEDGER_WRITERS (default 16).
func ledgerWriters() int {
	return envint.Get("PROVANT_LEDGER_WRITERS", 16, 1)
}

// shardOf is the owner a charge is queued by: the owner of its first account window, else of its
// first window, else its balance, else its request id.
func shardOf(rec store.Record, bo *store.Owner) string {
	for _, w := range rec.Windows {
		if w.Scope == "account" {
			return "account:" + w.Owner
		}
	}
	if len(rec.Windows) > 0 {
		return rec.Windows[0].Scope + ":" + rec.Windows[0].Owner
	}
	if bo != nil {
		return bo.Key()
	}
	return rec.RequestID
}

type ledgerEvent struct {
	ev   store.BatchEvent
	done chan error
	// state is queued (0), taken by its writer (1), or given up by its request (2): a request
	// whose deadline passes while its event is still queued takes it back, and the writer skips
	// it; once taken, its batch's commit (bounded by the store's call deadline) is waited for.
	state atomic.Int32
}

// ledgerWriter is the group-commit writers, each with its queue.
type ledgerWriter struct {
	st   *store.Store
	in   []chan *ledgerEvent
	quit chan struct{}
	wg   sync.WaitGroup
	wait time.Duration
	once sync.Once
}

var errWriterClosed = errors.New("ledger writer closed")

func newLedgerWriter(st *store.Store) *ledgerWriter {
	w := &ledgerWriter{st: st, quit: make(chan struct{}), wait: ledgerBatchWait()}
	for range ledgerWriters() {
		in := make(chan *ledgerEvent, 4*ledgerBatchMax)
		w.in = append(w.in, in)
		w.wg.Add(1)
		go w.run(in)
	}
	return w
}

// do runs one event in a batch of the shard's writer and answers once its batch committed (nil)
// or failed. The wait in the queue has the store's call deadline (PROVANT_DB_TIMEOUT_MS): an
// event still queued when it passes is taken back and never committed, and the request is refused;
// an event its writer took is answered by its batch, whose commit has that deadline.
func (w *ledgerWriter) do(ctx context.Context, shard string, ev store.BatchEvent) error {
	if w.st.CallTimeout > 0 {
		var cancel context.CancelFunc
		ctx, cancel = context.WithTimeout(ctx, w.st.CallTimeout)
		defer cancel()
	}
	e := &ledgerEvent{ev: ev, done: make(chan error, 1)}
	h := fnv.New32a()
	h.Write([]byte(shard))
	select {
	case w.in[int(h.Sum32()%uint32(len(w.in)))] <- e:
	case <-w.quit:
		return errWriterClosed
	case <-ctx.Done():
		return ctx.Err()
	}
	select {
	case err := <-e.done:
		return err
	case <-ctx.Done():
		if e.state.CompareAndSwap(0, 2) {
			return ctx.Err()
		}
		return <-e.done
	}
}

func (w *ledgerWriter) run(in chan *ledgerEvent) {
	defer w.wg.Done()
	batch := make([]*ledgerEvent, 0, ledgerBatchMax)
	for {
		batch = batch[:0]
		select {
		case e := <-in:
			batch = append(batch, e)
		case <-w.quit:
			// Stopping: what is still queued is committed, in batches, before the writer ends;
			// nothing queued is dropped.
			for {
				select {
				case e := <-in:
					batch = append(batch, e)
					if len(batch) < ledgerBatchMax {
						continue
					}
				default:
				}
				if len(batch) == 0 {
					return
				}
				w.commit(batch)
				batch = batch[:0]
			}
		}
		w.collect(in, &batch)
		w.commit(batch)
		clear(batch) // an event left here would hold its request, and the configuration that ran on
	}
}

// commit runs one batch and answers each of its events (an event its request gave up is skipped).
func (w *ledgerWriter) commit(batch []*ledgerEvent) {
	live := batch[:0]
	for _, e := range batch {
		if e.state.CompareAndSwap(0, 1) {
			live = append(live, e)
		}
	}
	batch = live
	if len(batch) == 0 {
		return
	}
	evs := make([]store.BatchEvent, len(batch))
	for i, e := range batch {
		evs[i] = e.ev
	}
	ctx, cancel := context.WithTimeout(context.Background(), 30*time.Second)
	errs := w.st.LedgerBatch(ctx, evs)
	cancel()
	for i, e := range batch {
		e.done <- errs[i]
	}
}

// collect adds to the batch what is queued, up to ledgerBatchMax, waiting up to w.wait after the
// first event for more.
func (w *ledgerWriter) collect(in chan *ledgerEvent, batch *[]*ledgerEvent) {
	var timer <-chan time.Time
	if w.wait > 0 {
		t := time.NewTimer(w.wait)
		defer t.Stop()
		timer = t.C
	}
	for len(*batch) < ledgerBatchMax {
		select {
		case e := <-in:
			*batch = append(*batch, e)
			continue
		default:
		}
		if timer == nil {
			return
		}
		select {
		case e := <-in:
			*batch = append(*batch, e)
		case <-timer:
			return
		}
	}
}

// close stops the writers once the batch in flight and every queued event are committed. A
// request that submits after close gets errWriterClosed (none does: the gateway closes the writer
// once no request is in a handler).
func (w *ledgerWriter) close() {
	w.once.Do(func() {
		close(w.quit)
		w.wg.Wait()
		for _, in := range w.in {
		drain:
			for {
				select {
				case e := <-in:
					e.done <- errWriterClosed
				default:
					break drain
				}
			}
		}
	})
}
