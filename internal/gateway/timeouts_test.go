package gateway_test

import (
	"bufio"
	"bytes"
	"context"
	"database/sql"
	"encoding/json"
	"net"
	"net/http"
	"strings"
	"testing"
	"time"

	"github.com/SPLOX-HQ/provant/internal/besttime"
)

// The metrics listener's timeouts, and the deadline of every database call on the request path
// (PROVANT_DB_TIMEOUT_MS).

// closedAfter sends first on a new connection to addr, then drip once every 200 ms (nil: nothing),
// reading what comes back; it answers how long the server kept the connection open, or wait when it
// was still open.
func closedAfter(t *testing.T, addr string, first, drip []byte, wait time.Duration) (time.Duration, []byte) {
	t.Helper()
	conn, err := net.Dial("tcp", addr)
	if err != nil {
		t.Fatal(err)
	}
	defer conn.Close()
	if _, err := conn.Write(first); err != nil {
		t.Fatal(err)
	}
	t0 := time.Now()
	var got []byte
	buf := make([]byte, 64<<10)
	for time.Since(t0) < wait {
		if drip != nil {
			if _, err := conn.Write(drip); err != nil {
				return time.Since(t0), got
			}
		}
		conn.SetReadDeadline(time.Now().Add(200 * time.Millisecond))
		n, err := conn.Read(buf)
		got = append(got, buf[:n]...)
		if err != nil {
			if ne, ok := err.(net.Error); ok && ne.Timeout() {
				continue
			}
			return time.Since(t0), got // EOF or reset: the server closed it
		}
	}
	return wait, got
}

func TestMetricsListenerTimeouts(t *testing.T) {
	e := setup(t)
	// Short limits, so that the cut shows fast.
	e.reconfigure(map[string]any{"limits": map[string]any{"read_header_timeout_seconds": 2,
		"read_timeout_seconds": 3, "idle_timeout_seconds": 3}})
	ms := e.srv.MetricsServer("127.0.0.1:0")
	if ms.ReadHeaderTimeout != 2*time.Second || ms.ReadTimeout != 3*time.Second || ms.IdleTimeout != 3*time.Second ||
		ms.WriteTimeout <= 0 || ms.MaxHeaderBytes <= 0 {
		t.Fatalf("metrics listener settings: read-header %v read %v idle %v write %v max header %d",
			ms.ReadHeaderTimeout, ms.ReadTimeout, ms.IdleTimeout, ms.WriteTimeout, ms.MaxHeaderBytes)
	}
	ln, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	go ms.Serve(ln)
	defer ms.Close()
	addr := ln.Addr().String()
	const margin = 1500 * time.Millisecond
	for _, c := range []struct {
		what        string
		first, drip []byte
		limit       time.Duration
	}{
		{"metrics header drip", []byte("GET /metrics HTTP/1.1\r\nHost: x\r\n"), []byte("X"), 2 * time.Second},
		{"metrics body drip", []byte("GET /metrics HTTP/1.1\r\nHost: x\r\nContent-Length: 100000\r\n\r\n"), []byte("x"), 3 * time.Second},
		{"metrics idle keep-alive", []byte("GET /metrics HTTP/1.1\r\nHost: x\r\n\r\n"), nil, 3 * time.Second},
	} {
		besttime.Within(t, c.what+" closed", c.limit+margin, func(run int) time.Duration {
			d, got := closedAfter(t, addr, c.first, c.drip, c.limit+10*time.Second)
			if d >= c.limit+10*time.Second {
				t.Fatalf("%s: still open after %v", c.what, d)
			}
			if c.drip == nil && !bytes.HasPrefix(got, []byte("HTTP/1.1 200")) {
				t.Fatalf("%s: answer %q", c.what, got)
			}
			return d
		})
	}
}

// dbDeadline is the PROVANT_DB_TIMEOUT_MS the deadline tests run with.
const dbDeadline = 500 * time.Millisecond

// stall holds the test's database as a stalled one would: "reads" stalls every call (Postgres:
// ACCESS EXCLUSIVE locks on every table), "writes" every write (SQLite: another connection's
// write transaction, which WAL readers do not wait for; Postgres: an EXCLUSIVE lock on the
// ledger, which reads pass). It answers the release.
func (e *env) stall(what string) func() {
	e.t.Helper()
	ctx := context.Background()
	driver, dsn := "pgx", e.dbURL
	if e.st.Dialect == "sqlite" {
		if what == "reads" {
			e.t.Fatal("a SQLite reader in WAL mode waits for no lock")
		}
		driver, dsn = "sqlite", strings.TrimPrefix(e.dbURL, "sqlite:")
	}
	db, err := sql.Open(driver, dsn)
	if err != nil {
		e.t.Fatal(err)
	}
	conn, err := db.Conn(ctx)
	if err != nil {
		e.t.Fatal(err)
	}
	stmts := []string{"BEGIN IMMEDIATE"}
	if e.st.Dialect == "postgres" {
		stmts = []string{"BEGIN", "LOCK TABLE ledger IN EXCLUSIVE MODE"}
		if what == "reads" {
			var tables []string
			rows, err := conn.QueryContext(ctx, `SELECT tablename FROM pg_tables WHERE schemaname = 'public' ORDER BY tablename`)
			if err != nil {
				e.t.Fatal(err)
			}
			for rows.Next() {
				var n string
				rows.Scan(&n)
				tables = append(tables, n)
			}
			rows.Close()
			stmts = []string{"BEGIN", "LOCK TABLE " + strings.Join(tables, ", ") + " IN ACCESS EXCLUSIVE MODE"}
		}
	}
	for _, s := range stmts {
		if _, err := conn.ExecContext(ctx, s); err != nil {
			e.t.Fatalf("%s: %v", s, err)
		}
	}
	released := false
	release := func() {
		if released {
			return
		}
		released = true
		conn.ExecContext(ctx, "ROLLBACK")
		conn.Close()
		db.Close()
	}
	e.t.Cleanup(release)
	return release
}

// storeUnavailable checks a 503 store_unavailable in OpenAI's error shape that names nothing of
// the database.
func storeUnavailable(t *testing.T, what string, r resp) {
	t.Helper()
	if r.Status != 503 || errCode(r) != "store_unavailable" {
		t.Fatalf("%s: want 503 store_unavailable, got %d %s", what, r.Status, r.Raw)
	}
	er, _ := r.Body["error"].(map[string]any)
	for _, k := range []string{"message", "type", "param", "code"} {
		if _, ok := er[k]; !ok {
			t.Fatalf("%s: error without %s: %s", what, k, r.Raw)
		}
	}
	for _, leak := range []string{"SQLITE", "database is locked", "context deadline", "pgx", "postgres", "lock", "127.0.0.1"} {
		if strings.Contains(strings.ToLower(r.Raw), strings.ToLower(leak)) {
			t.Fatalf("%s: the answer names %q: %s", what, leak, r.Raw)
		}
	}
}

// sseChat sends a streamed chat request and answers its status and whole body.
func (e *env) sseChat(user, text string) (int, string) {
	e.t.Helper()
	b, _ := json.Marshal(chatBody("default", text, map[string]any{"user": user, "stream": true,
		"stream_options": map[string]any{"include_usage": true}}))
	req, _ := http.NewRequest("POST", e.gw.URL+"/v1/chat/completions", bytes.NewReader(b))
	req.Header.Set("Authorization", "Bearer "+appKey)
	r, err := http.DefaultClient.Do(req)
	if err != nil {
		e.t.Fatal(err)
	}
	defer r.Body.Close()
	var out strings.Builder
	sc := bufio.NewScanner(r.Body)
	sc.Buffer(make([]byte, 1<<20), 1<<20)
	for sc.Scan() {
		out.WriteString(sc.Text() + "\n")
	}
	return r.StatusCode, out.String()
}

func TestDBDeadline(t *testing.T) {
	t.Setenv("PROVANT_DB_TIMEOUT_MS", "500")
	e := setup(t)
	if e.st.CallTimeout != dbDeadline {
		t.Fatalf("the store's call deadline is %v, want %v (PROVANT_DB_TIMEOUT_MS)", e.st.CallTimeout, dbDeadline)
	}
	e.mustAdmin("POST", "/v1/admin/users", map[string]any{"id": "alice", "plan": "pro"}, 201)
	if r := e.chat("alice", "default", "warm up", nil); r.Status != 200 {
		t.Fatalf("warm-up: %d %s", r.Status, r.Raw)
	}
	const margin = time.Second

	// A stall before the upstream call: the request is refused within the deadline, and the
	// provider is never called. Postgres: every table locked, as a paused database would hold them.
	// SQLite: the Idempotency-Key claim, a write before the upstream call, under another
	// connection's write transaction.
	besttime.Within(t, "stalled database: refused before the upstream call", dbDeadline+margin, func(run int) time.Duration {
		calls := e.up.Calls.Load()
		var hdr map[string]string
		var release func()
		if e.st.Dialect == "postgres" {
			release = e.stall("reads")
		} else {
			release = e.stall("writes")
			hdr = map[string]string{"Idempotency-Key": "stall-" + string(rune('a'+run))}
		}
		t0 := time.Now()
		r := e.chat("alice", "default", "stalled read", hdr)
		d := time.Since(t0)
		release()
		storeUnavailable(t, "stalled database", r)
		if n := e.up.Calls.Load() - calls; n != 0 {
			t.Fatalf("stalled database: %d upstream calls", n)
		}
		return d
	})

	// A stall at the charge's commit: the answer is not served uncharged. A non-stream request
	// is refused with 503 within the deadline (after the upstream's answer); a stream ends with an
	// error event and no [DONE]. Neither writes a ledger row.
	before := e.ledgerRows()
	besttime.Within(t, "stalled commit: refused", dbDeadline+margin, func(run int) time.Duration {
		release := e.stall("writes")
		calls := e.up.Calls.Load()
		t0 := time.Now()
		r := e.chat("alice", "default", "stalled commit", nil)
		d := time.Since(t0)
		release()
		storeUnavailable(t, "stalled commit", r)
		if n := e.up.Calls.Load() - calls; n != 1 {
			t.Fatalf("stalled commit: %d upstream calls, want 1", n)
		}
		return d
	})
	release := e.stall("writes")
	status, body := e.sseChat("alice", "stalled stream commit")
	release()
	if status != 200 || strings.Contains(body, "[DONE]") || !strings.Contains(body, `"code":"charge_failed"`) {
		t.Fatalf("stalled stream commit: want an error event and no [DONE], got %d %s", status, body)
	}
	if n := e.ledgerRows(); n != before {
		t.Fatalf("stalled commits wrote %d ledger rows", n-before)
	}
	// Released: served and charged again.
	if r := e.chat("alice", "default", "after the stall", nil); r.Status != 200 {
		t.Fatalf("after the stall: %d %s", r.Status, r.Raw)
	}
	if status, body := e.sseChat("alice", "stream after the stall"); status != 200 || !strings.Contains(body, "[DONE]") {
		t.Fatalf("stream after the stall: %d %s", status, body)
	}
	if n := e.ledgerRows(); n != before+2 {
		t.Fatalf("after the stall: %d ledger rows, want %d", n, before+2)
	}
}
