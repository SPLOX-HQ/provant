package process

import (
	"bytes"
	"context"
	"encoding/json"
	"fmt"
	"io"
	"net"
	"net/http"
	"net/http/httptest"
	"path/filepath"
	"strings"
	"sync"
	"syscall"
	"testing"
	"time"

	"github.com/SPLOX-HQ/provant/internal/besttime"
	"github.com/SPLOX-HQ/provant/internal/mock"
	"github.com/SPLOX-HQ/provant/internal/store"
	"github.com/SPLOX-HQ/provant/internal/testdb"
	"github.com/SPLOX-HQ/provant/internal/testproc"
)

// dbFor is a fresh database for one process test: a new Postgres database when PROVANT_TEST_DB
// is a postgres:// URL, else an SQLite file in dir.
func dbFor(t *testing.T, dir string) string {
	if testdb.Backend() == "postgres" {
		return testdb.URL(t)
	}
	return "sqlite:" + filepath.Join(dir, "provant.db")
}

// ledgerRows counts the ledger rows of user in the database (opened after the process ended).
func ledgerRows(t *testing.T, db, user string) int {
	t.Helper()
	st, err := store.Open(db)
	if err != nil {
		t.Fatal(err)
	}
	defer st.Close()
	var n int
	q := `SELECT count(*) FROM ledger WHERE user_id = ?`
	if st.Dialect == "postgres" {
		q = `SELECT count(*) FROM ledger WHERE user_id = $1`
	}
	if err := st.DB.QueryRowContext(context.Background(), q, user).Scan(&n); err != nil {
		t.Fatal(err)
	}
	return n
}

// outcome is what one client got.
type outcome struct {
	stream bool
	status int
	body   string
	err    error
	at     time.Time // when the client had read the whole answer
}

func (o outcome) complete() bool {
	if o.status != 200 || o.err != nil {
		return false
	}
	if o.stream {
		return strings.Contains(o.body, "data: [DONE]")
	}
	return strings.Contains(o.body, `"choices"`) && strings.Contains(o.body, `"usage"`)
}

func ask(p *testproc.Proc, user string, stream bool) outcome {
	b, _ := json.Marshal(map[string]any{"model": "cheap", "user": user, "stream": stream, "max_tokens": 50,
		"messages": []any{map[string]any{"role": "user", "content": "tokens:3000 hi"}}})
	req, _ := http.NewRequest("POST", p.URL("/v1/chat/completions"), bytes.NewReader(b))
	req.Header.Set("Authorization", "Bearer "+appKey)
	req.Header.Set("content-type", "application/json")
	resp, err := http.DefaultClient.Do(req)
	if err != nil {
		return outcome{stream: stream, err: err, at: time.Now()}
	}
	defer resp.Body.Close()
	body, err := io.ReadAll(resp.Body)
	return outcome{stream: stream, status: resp.StatusCode, body: string(body), err: err, at: time.Now()}
}

// TestDrain: SIGTERM (and SIGINT) while requests are in flight. Every request in flight at the
// signal completes for its client ([DONE] for a stream, the whole body otherwise) and has its
// ledger row; on Postgres the charges wait in the group commit (PROVANT_LEDGER_BATCH_WAIT_MS=1500)
// when the signal comes. During the drain /readyz answers 503 on the metrics listener and the main
// listener takes no new connection. The process exits 0, after the last answer.
func TestDrain(t *testing.T) {
	bin := testproc.Build(t)
	up := &mock.Upstream{Latency: 2 * time.Second, TTFT: 100 * time.Millisecond, StreamDur: 3300 * time.Millisecond, Chunks: 30}
	us := httptest.NewServer(up)
	defer us.Close()
	cases := []struct {
		name             string
		sig              syscall.Signal
		streams, nonstrm int
	}{
		{"t05a: 5 streams and 5 non-stream requests, SIGTERM", syscall.SIGTERM, 5, 5},
		{"sigterm_streams: 10 streams, SIGTERM", syscall.SIGTERM, 10, 0},
		{"sigterm_nonstream: 10 non-stream requests, SIGTERM", syscall.SIGTERM, 0, 10},
		{"5 streams and 5 non-stream requests, SIGINT", syscall.SIGINT, 5, 5},
	}
	for i, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			dir := t.TempDir()
			db := dbFor(t, dir)
			cfg := testproc.Config(t, dir, us.URL, "")
			maddr := testproc.Addr(t, 46)
			p := testproc.Start(t, bin, cfg, testproc.Addr(t, 45), "PROVANT_DB="+db, "PROVANT_ADMIN_TOKEN="+adminTok,
				"PROVANT_METRICS_LISTEN="+maddr, "PROVANT_LEDGER_BATCH_WAIT_MS=1500", "PROVANT_LEDGER_WRITERS=1")
			user := fmt.Sprintf("drain%d", i)
			if st, b := call(t, p, "POST", "/v1/admin/users", adminTok, map[string]any{"id": user, "plan": "pro"}); st != 201 {
				t.Fatalf("user: %d %s", st, b)
			}
			n := tc.streams + tc.nonstrm
			out := make([]outcome, n)
			var wg sync.WaitGroup
			for j := 0; j < n; j++ {
				wg.Add(1)
				go func(j int) { defer wg.Done(); out[j] = ask(p, user, j < tc.streams) }(j)
			}
			time.Sleep(800 * time.Millisecond)
			p.Signal(tc.sig)
			t0 := time.Now()
			// While draining: /readyz 503 on the metrics listener, no new connection on the main one
			// (checked below, after the money).
			time.Sleep(300 * time.Millisecond)
			readyz := "unreachable"
			if r, err := http.Get("http://" + maddr + "/readyz"); err == nil {
				rb, _ := io.ReadAll(r.Body)
				r.Body.Close()
				readyz = fmt.Sprintf("%d %s", r.StatusCode, bytes.TrimSpace(rb))
			}
			accepts := false
			if c, err := net.DialTimeout("tcp", p.Addr, time.Second); err == nil {
				c.Close()
				accepts = true
			}
			wg.Wait()
			code, ended := p.Wait(60 * time.Second)
			if !ended {
				t.Fatalf("still running 60 s after %v", tc.sig)
			}
			exitAt := time.Now()
			last := t0
			for j, o := range out {
				if !o.complete() {
					t.Fatalf("request %d (stream %v): incomplete: status %d err %v body %.200q\n%s", j, o.stream, o.status, o.err, o.body, p.Log())
				}
				if o.at.After(last) {
					last = o.at
				}
			}
			if code != 0 {
				t.Fatalf("exit code %d after %v (want 0)\n%s", code, tc.sig, p.Log())
			}
			if exitAt.Before(last) {
				t.Fatalf("the process ended before its last answer")
			}
			if rows := ledgerRows(t, db, user); rows != n {
				t.Fatalf("ledger rows %d for %d complete answers", rows, n)
			}
			if !strings.HasPrefix(readyz, "503 ") || !strings.Contains(readyz, "draining") {
				t.Fatalf("metrics listener /readyz during the drain: %s (want 503 draining)", readyz)
			}
			if accepts {
				t.Fatal("the main listener still accepted connections during the drain")
			}
			t.Logf("PASS %s (%s): %d in flight at the signal, all complete for their clients, %d ledger rows, /readyz 503 and no new connection during the drain, exit 0 %.1f s after the signal",
				tc.name, testdb.Backend(), n, n, exitAt.Sub(t0).Seconds())
		})
	}
}

// ledgerParts is the estimated_parts of every ledger row of user (opened after the process ended).
func ledgerParts(t *testing.T, db, user string) []string {
	t.Helper()
	st, err := store.Open(db)
	if err != nil {
		t.Fatal(err)
	}
	defer st.Close()
	q := `SELECT estimated_parts FROM ledger WHERE user_id = ?`
	if st.Dialect == "postgres" {
		q = `SELECT estimated_parts FROM ledger WHERE user_id = $1`
	}
	rs, err := st.DB.QueryContext(context.Background(), q, user)
	if err != nil {
		t.Fatal(err)
	}
	defer rs.Close()
	var out []string
	for rs.Next() {
		var p string
		rs.Scan(&p)
		out = append(out, p)
	}
	return out
}

// TestDrainTimeout: with PROVANT_SHUTDOWN_TIMEOUT_S=2 and a 30 s stream in flight, the process
// exits 0 within the timeout plus the flush; the stream cut at the deadline ends without [DONE]
// and is charged once at its end: it sent content and the provider had reported no usage yet, so
// its one ledger row is the core's estimate (estimated_parts input,output).
func TestDrainTimeout(t *testing.T) {
	bin := testproc.Build(t)
	var o outcome
	var rows int
	var parts []string
	took := besttime.Within(t, "exit after SIGTERM with a 30 s stream in flight (timeout 2 s, plus the flush)", 12*time.Second, func(run int) time.Duration {
		up := &mock.Upstream{TTFT: 100 * time.Millisecond, StreamDur: 30 * time.Second, Chunks: 60}
		us := httptest.NewServer(up)
		defer us.Close()
		dir := t.TempDir()
		db := dbFor(t, dir)
		cfg := testproc.Config(t, dir, us.URL, "")
		p := testproc.Start(t, bin, cfg, testproc.Addr(t, 47), "PROVANT_DB="+db, "PROVANT_ADMIN_TOKEN="+adminTok,
			"PROVANT_SHUT"+"DOWN_TIMEOUT_S=2")
		if st, b := call(t, p, "POST", "/v1/admin/users", adminTok, map[string]any{"id": "long", "plan": "pro"}); st != 201 {
			t.Fatalf("user: %d %s", st, b)
		}
		got := make(chan outcome, 1)
		go func() { got <- ask(p, "long", true) }()
		// wait until the stream is under way
		time.Sleep(1500 * time.Millisecond)
		t0 := time.Now()
		p.Signal(syscall.SIGTERM)
		code, ended := p.Wait(30 * time.Second)
		took := time.Since(t0)
		if !ended || code != 0 {
			t.Fatalf("exit %d after %.1f s (ended %v): want 0\n%s", code, took.Seconds(), ended, p.Log())
		}
		o = <-got
		if strings.Contains(o.body, "[DONE]") {
			t.Fatal("the cut stream ended with [DONE]")
		}
		if !strings.Contains(o.body, "data: ") {
			t.Fatalf("the stream had not started: %d %.200q", o.status, o.body)
		}
		rows = ledgerRows(t, db, "long")
		parts = ledgerParts(t, db, "long")
		if rows != 1 || len(parts) != 1 || parts[0] != "input,output" {
			t.Fatalf("the stream cut at the drain deadline: %d ledger rows, estimated_parts %q (want one row, input,output)", rows, parts)
		}
		return took
	})
	t.Logf("PASS PROVANT_SHUTDOWN_TIMEOUT_S=2 with a 30 s stream: exit 0 %.1f s after SIGTERM (fastest run); the cut stream ended without [DONE] (%d content events) and was charged once by estimate: ledger rows %d, estimated_parts %q",
		took.Seconds(), strings.Count(o.body, "data: "), rows, parts)
}
