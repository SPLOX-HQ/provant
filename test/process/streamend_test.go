package process

import (
	"bufio"
	"bytes"
	"context"
	"database/sql"
	"encoding/json"
	"net/http"
	"net/http/httptest"
	"sync"
	"syscall"
	"testing"
	"time"

	"github.com/SPLOX-HQ/provant/internal/mock"
	"github.com/SPLOX-HQ/provant/internal/store"
	"github.com/SPLOX-HQ/provant/internal/testdb"
	"github.com/SPLOX-HQ/provant/internal/testproc"
)

// streamSeen is what one streaming client saw: its request id, and whether the terminal event
// came.
type streamSeen struct {
	id   string
	done bool
}

func streamOnce(p *testproc.Proc, user string) streamSeen {
	b, _ := json.Marshal(map[string]any{"model": "cheap", "user": user, "stream": true, "max_tokens": 50,
		"stream_options": map[string]any{"include_usage": true},
		"messages":       []any{map[string]any{"role": "user", "content": "hi"}}})
	req, _ := http.NewRequest("POST", p.URL("/v1/chat/completions"), bytes.NewReader(b))
	req.Header.Set("Authorization", "Bearer "+appKey)
	req.Header.Set("content-type", "application/json")
	resp, err := http.DefaultClient.Do(req)
	if err != nil {
		return streamSeen{}
	}
	defer resp.Body.Close()
	out := streamSeen{id: resp.Header.Get("X-Request-Id")}
	sc := bufio.NewScanner(resp.Body)
	for sc.Scan() {
		if sc.Text() == "data: [DONE]" {
			out.done = true
		}
	}
	return out
}

// lockLedger holds the database's ledger writes from another connection (Postgres: an ACCESS
// EXCLUSIVE lock on the ledger table, as if the database had paused; SQLite: the write lock)
// until the returned function is called.
func lockLedger(t *testing.T, db string) func() {
	t.Helper()
	st, err := store.Open(db)
	if err != nil {
		t.Fatal(err)
	}
	ctx := context.Background()
	var tx *sql.Tx
	if st.Dialect == "postgres" {
		tx, err = st.DB.BeginTx(ctx, nil)
		if err == nil {
			_, err = tx.Exec(`LOCK TABLE ledger IN ACCESS EXCLUSIVE MODE`)
		}
	} else {
		tx, err = st.DB.BeginTx(ctx, nil) // _txlock=immediate: the write lock
		if err == nil {
			_, err = tx.Exec(`DELETE FROM ledger WHERE 1 = 0`)
		}
	}
	if err != nil {
		t.Fatalf("lock the ledger: %v", err)
	}
	var once sync.Once
	release := func() { once.Do(func() { tx.Rollback(); st.Close() }) }
	t.Cleanup(release)
	return release
}

// rowsOfIDs: which of ids have a ledger row.
func rowsOfIDs(t *testing.T, db string, ids []string) map[string]bool {
	st, err := store.Open(db)
	if err != nil {
		t.Fatal(err)
	}
	defer st.Close()
	out := map[string]bool{}
	for _, id := range ids {
		if rec, err := st.RecordOf(context.Background(), id); err == nil && rec != nil {
			out[id] = true
		}
	}
	return out
}

// TestStreamEndKill: 10 streams; 1 s in, the database stops taking ledger writes (the ledger table
// locked from another connection); when the streams' upstream answers have ended, the process is
// killed (-9). No client saw [DONE] without its ledger row: the terminal event is written only after
// the charge committed.
func TestStreamEndKill(t *testing.T) {
	bin := testproc.Build(t)
	up := &mock.Upstream{TTFT: 50 * time.Millisecond, StreamDur: 1500 * time.Millisecond, Chunks: 15}
	us := httptest.NewServer(up)
	defer us.Close()
	dir := t.TempDir()
	db := dbFor(t, dir)
	cfg := testproc.Config(t, dir, us.URL, "")
	p := testproc.Start(t, bin, cfg, testproc.Addr(t, 50), "PROVANT_DB="+db, "PROVANT_ADMIN_TOKEN="+adminTok)
	if st, b := call(t, p, "POST", "/v1/admin/users", adminTok, map[string]any{"id": "killed", "plan": "pro"}); st != 201 {
		t.Fatalf("user: %d %s", st, b)
	}
	out := make([]streamSeen, 10)
	var wg sync.WaitGroup
	for i := range out {
		wg.Add(1)
		go func(i int) { defer wg.Done(); out[i] = streamOnce(p, "killed") }(i)
	}
	time.Sleep(1000 * time.Millisecond)
	release := lockLedger(t, db)
	time.Sleep(1500 * time.Millisecond) // the upstream streams have ended; their charges wait on the lock
	p.Kill()
	p.Wait(10 * time.Second)
	release()
	wg.Wait()
	var ids []string
	for _, o := range out {
		ids = append(ids, o.id)
	}
	rows := rowsOfIDs(t, db, ids)
	sawDone, bad := 0, 0
	for _, o := range out {
		if o.done {
			sawDone++
			if !rows[o.id] {
				bad++
			}
		}
	}
	if bad != 0 {
		t.Fatalf("%d of %d clients saw [DONE] without a ledger row (%d saw [DONE])", bad, len(out), sawDone)
	}
	t.Logf("PASS KILL (%s): ledger writes held 1 s into 10 streams, then kill -9: %d clients saw [DONE], 0 of them without a ledger row", testdb.Backend(), sawDone)
}

// TestStreamEndTerm: the same with SIGTERM instead of kill -9, and the database back 1 s later: all
// 10 streams complete ([DONE]) and are charged, and the process exits 0.
func TestStreamEndTerm(t *testing.T) {
	bin := testproc.Build(t)
	up := &mock.Upstream{TTFT: 50 * time.Millisecond, StreamDur: 1500 * time.Millisecond, Chunks: 15}
	us := httptest.NewServer(up)
	defer us.Close()
	dir := t.TempDir()
	db := dbFor(t, dir)
	cfg := testproc.Config(t, dir, us.URL, "")
	p := testproc.Start(t, bin, cfg, testproc.Addr(t, 51), "PROVANT_DB="+db, "PROVANT_ADMIN_TOKEN="+adminTok)
	if st, b := call(t, p, "POST", "/v1/admin/users", adminTok, map[string]any{"id": "termed", "plan": "pro"}); st != 201 {
		t.Fatalf("user: %d %s", st, b)
	}
	out := make([]streamSeen, 10)
	var wg sync.WaitGroup
	for i := range out {
		wg.Add(1)
		go func(i int) { defer wg.Done(); out[i] = streamOnce(p, "termed") }(i)
	}
	time.Sleep(1000 * time.Millisecond)
	release := lockLedger(t, db)
	time.Sleep(200 * time.Millisecond)
	p.Signal(syscall.SIGTERM)
	time.Sleep(1000 * time.Millisecond)
	release()
	wg.Wait()
	code, ended := p.Wait(60 * time.Second)
	var ids []string
	done := 0
	for _, o := range out {
		ids = append(ids, o.id)
		if o.done {
			done++
		}
	}
	rows := rowsOfIDs(t, db, ids)
	if !ended || code != 0 || done != 10 || len(rows) != 10 {
		t.Fatalf("SIGTERM: exit %d (ended %v), %d of 10 saw [DONE], %d of 10 charged\n%s", code, ended, done, len(rows), p.Log())
	}
	t.Logf("PASS TERM (%s): ledger writes held during SIGTERM: all 10 streams got [DONE] and are charged, exit 0", testdb.Backend())
}
