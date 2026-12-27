package gateway_test

import (
	"bytes"
	"context"
	"crypto/sha256"
	"fmt"
	"os"
	"os/exec"
	"strconv"
	"strings"
	"testing"
	"time"

	"github.com/SPLOX-HQ/provant/internal/envint"
	"github.com/SPLOX-HQ/provant/internal/gateway"
	"github.com/SPLOX-HQ/provant/internal/store"
)

// TestReportScale measures the spend report end to end on a large ledger: PROVANT_REPORT_SCALE
// rows (e.g. 600000; skipped when unset) written to the test database, then the report by user
// read from the database and summed by the core, once per chunk size of
// PROVANT_REPORT_SCALE_CHUNKS (default "0,200000,100000,50000,20000,5000"; 0 is one core call
// over every row, which the gateway's own cap does not allow). Each chunking runs in a fresh child
// process: its wall time and its peak RSS (VmHWM) are its own, and a crash is that chunking's.
// Every chunking must give the same report. reportChunkDefault and reportChunkMax (admin.go) are
// chosen from its numbers.
func TestReportScale(t *testing.T) {
	if os.Getenv("PROVANT_REPORT_SCALE_CHILD") != "" {
		return
	}
	n := envint.Get("PROVANT_REPORT_SCALE", 0, 1)
	if n == 0 {
		t.Skip("set PROVANT_REPORT_SCALE=<rows> to measure the spend report at scale")
	}
	chunks := os.Getenv("PROVANT_REPORT_SCALE_CHUNKS")
	if chunks == "" {
		chunks = "0,200000,100000,50000,20000,5000"
	}
	e := setup(t)
	ctx := context.Background()
	const T = 1796000000
	t0 := time.Now()
	const batch = 5000
	for i := 0; i < n; i += batch {
		var ws []store.Write
		rows := make([]store.RecordRow, 0, batch)
		for j := i; j < min(i+batch, n); j++ {
			u := fmt.Sprintf("soak-%04d", j%2000)
			acc := ""
			if j%5 == 0 {
				acc = fmt.Sprintf("acct-%02d", j%40)
			}
			var unit any = "usd"
			if j%3 == 0 {
				unit = map[string]any{"credits": map[string]any{"num": 1, "den": 100}}
			}
			rows = append(rows, store.RecordRow{Record: fixtureRecord(fmt.Sprintf("scale-%07d", j), u, acc, "pro",
				[]string{"big", "small"}[j%2], [2]int64{int64(1000 + j%9000), 1000000}, [2]int64{int64(1200 + j%9000), 1000000},
				unit, [][2]string{{"team", []string{"core", "edge", "lab"}[j%3]}}), Time: T + int64(j)})
		}
		for k := range rows {
			ws = append(ws, store.Write{InsertRecord: &rows[k]})
		}
		if err := e.st.InLedger(ctx, nil, func(tx *store.Tx) error { return tx.Apply(ws, false, T) }); err != nil {
			t.Fatal(err)
		}
	}
	t.Logf("%d ledger rows written on %s in %s", n, e.st.Dialect, time.Since(t0).Round(time.Second))
	var table strings.Builder
	fmt.Fprintf(&table, "| chunk | core report calls | report_merge calls | time | peak RSS | result |\n|---|---:|---:|---:|---:|---|\n")
	var first string
	for _, c := range strings.Split(chunks, ",") {
		chunk, _ := strconv.Atoi(strings.TrimSpace(c))
		cmd := exec.Command(os.Args[0], "-test.run", "^TestReportScaleChild$", "-test.count=1", "-test.timeout=30m")
		cmd.Env = append(os.Environ(), "PROVANT_REPORT_SCALE_CHILD="+strconv.Itoa(chunk), "PROVANT_SCALE_DB="+e.dbURL,
			"PROVANT_SCALE_CFG="+e.cfg, fmt.Sprintf("PROVANT_SCALE_TO=%d", T+n))
		var out bytes.Buffer
		cmd.Stdout, cmd.Stderr = &out, &out
		err := cmd.Run()
		line, ok := findResult(out.String())
		label := strconv.Itoa(chunk)
		if chunk == 0 {
			label = fmt.Sprintf("one call (%d rows)", n)
		}
		if err != nil || !ok {
			fmt.Fprintf(&table, "| %s | | | | | CRASH or error: %v |\n", label, err)
			t.Errorf("chunk %s: %v\n%s", label, err, tail(out.String(), 30))
			continue
		}
		f := strings.Fields(line) // chunks merges seconds hwmMiB sha
		fmt.Fprintf(&table, "| %s | %s | %s | %s s | %s MiB | ok |\n", label, f[0], f[1], f[2], f[3])
		if first == "" {
			first = f[4]
		} else if f[4] != first {
			t.Errorf("chunk %s: a different report (sha %s, first %s)", label, f[4], first)
		}
	}
	t.Logf("spend report by user over %d rows (%d users), each chunking in a fresh process:\n%s", n, 2000, table.String())
	if p := os.Getenv("PROVANT_REPORT_SCALE_TABLE"); p != "" {
		os.WriteFile(p, []byte(table.String()), 0o644)
	}
}

func findResult(s string) (string, bool) {
	for _, l := range strings.Split(s, "\n") {
		if strings.HasPrefix(l, "SCALE-RESULT ") {
			return strings.TrimPrefix(l, "SCALE-RESULT "), true
		}
	}
	return "", false
}

func tail(s string, k int) string {
	ls := strings.Split(strings.TrimRight(s, "\n"), "\n")
	if len(ls) > k {
		ls = ls[len(ls)-k:]
	}
	return strings.Join(ls, "\n")
}

// TestReportScaleChild runs only as TestReportScale's child: one report on the parent's database.
func TestReportScaleChild(t *testing.T) {
	c := os.Getenv("PROVANT_REPORT_SCALE_CHILD")
	if c == "" {
		t.Skip("run by TestReportScale")
	}
	chunk, _ := strconv.Atoi(c)
	to, _ := strconv.ParseInt(os.Getenv("PROVANT_SCALE_TO"), 10, 64)
	t.Setenv("PROVANT_REPORT_TIMEOUT", "1800")
	st, err := store.Open(os.Getenv("PROVANT_SCALE_DB"))
	if err != nil {
		t.Fatal(err)
	}
	defer st.Close()
	srv, err := gateway.New(os.Getenv("PROVANT_SCALE_CFG"), st, adminToken, time.Now)
	if err != nil {
		t.Fatal(err)
	}
	defer srv.Close()
	t0 := time.Now()
	raw, chunks, merges, err := srv.SpendChunk(context.Background(), 0, to, "user", "user", chunk)
	if err != nil {
		t.Fatal(err)
	}
	took := time.Since(t0)
	fmt.Printf("SCALE-RESULT %d %d %.1f %.0f %x\n", chunks, merges, took.Seconds(), procMiB("VmHWM"), sha(raw))
}

func procMiB(key string) float64 {
	b, _ := os.ReadFile("/proc/self/status")
	for _, l := range strings.Split(string(b), "\n") {
		if strings.HasPrefix(l, key+":") {
			kb, _ := strconv.Atoi(strings.Fields(l)[1])
			return float64(kb) / 1024
		}
	}
	return 0
}

func sha(b []byte) []byte {
	h := sha256.Sum256(b)
	return h[:8]
}
