// Package replicas runs two provant processes on one Postgres and checks that the ledger stays
// exact under concurrent charges for one user, that each limit webhook is sent once, and that one
// replica sees the deployment failures another recorded.
//
//	PROVANT_TEST_DB=postgres://... go test ./test/replicas/
package replicas

import (
	"bytes"
	"context"
	"database/sql"
	"encoding/json"
	"fmt"
	"io"
	"net"
	"net/http"
	"net/http/httptest"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"sync"
	"testing"
	"time"

	_ "github.com/jackc/pgx/v5/stdlib"

	"github.com/SPLOX-HQ/provant/internal/core"
	"github.com/SPLOX-HQ/provant/internal/gateway"
	"github.com/SPLOX-HQ/provant/internal/mock"
	"github.com/SPLOX-HQ/provant/internal/testdb"
	"github.com/SPLOX-HQ/provant/internal/testproc"
)

const (
	adminToken = "replica-admin"
	appKey     = "sk-app-e2e"
	hookSecret = "e2e-hook-secret"
)

type receiver struct {
	mu     sync.Mutex
	events map[string]int // type + window key -> deliveries
	ids    map[string]int // webhook id -> deliveries
	bad    int
}

func (h *receiver) ServeHTTP(w http.ResponseWriter, r *http.Request) {
	b, _ := io.ReadAll(r.Body)
	ok := gateway.Verify(hookSecret, r.Header.Get("X-Provant-Timestamp"), r.Header.Get("X-Provant-Signature"), b)
	var m struct {
		ID   string `json:"id"`
		Data struct {
			Window map[string]any `json:"window"`
		} `json:"data"`
	}
	json.Unmarshal(b, &m)
	h.mu.Lock()
	defer h.mu.Unlock()
	if !ok {
		h.bad++
	}
	ev := r.Header.Get("X-Provant-Event")
	if m.Data.Window != nil {
		ev += fmt.Sprintf(" %v/%v/%v/%v", m.Data.Window["scope"], m.Data.Window["owner"], m.Data.Window["limit"], m.Data.Window["start"])
	}
	h.events[ev]++
	h.ids[m.ID]++
}

// freePort is a free port of ACCEPT_PORT_BASE+83 .. +89: the rest of the tests' range is
// test/process's, which may run at the same time (scripts/ports.sh).
func freePort(t *testing.T) string {
	lo := testproc.Base() + 83
	for p := lo; p < lo+7; p++ {
		l, err := net.Listen("tcp", fmt.Sprintf("127.0.0.1:%d", p))
		if err == nil {
			l.Close()
			return fmt.Sprintf("127.0.0.1:%d", p)
		}
	}
	t.Fatalf("no free port in %d-%d", lo, lo+6)
	return ""
}

type replica struct {
	addr string
	cmd  *exec.Cmd
	log  *bytes.Buffer
}

func start(t *testing.T, bin, cfg, db string) *replica {
	addr := freePort(t)
	cmd := exec.Command(bin, cfg)
	cmd.Env = append(os.Environ(), "PROVANT_DB="+db, "PROVANT_LISTEN="+addr, "PROVANT_ADMIN_TOKEN="+adminToken,
		"PROVANT_CORE=lib", "PROVANT_ALLOW_EXAMPLE_KEYS=1") // sk-app-e2e on loopback
	lb := &bytes.Buffer{}
	cmd.Stdout, cmd.Stderr = lb, lb
	if err := cmd.Start(); err != nil {
		t.Fatal(err)
	}
	r := &replica{addr: addr, cmd: cmd, log: lb}
	t.Cleanup(func() {
		cmd.Process.Signal(os.Interrupt)
		done := make(chan struct{})
		go func() { cmd.Wait(); close(done) }()
		select {
		case <-done:
		case <-time.After(10 * time.Second):
			cmd.Process.Kill()
			<-done
		}
		// A replica built with -race (PROVANT_TESTPROC_RACE=1) reports a data race in its log.
		if strings.Contains(lb.String(), "WARNING: DATA RACE") {
			t.Errorf("replica %s: data race:\n%s", addr, lb.String())
		}
	})
	for i := 0; i < 100; i++ {
		if resp, err := http.Get("http://" + addr + "/healthz"); err == nil {
			resp.Body.Close()
			return r
		}
		time.Sleep(100 * time.Millisecond)
	}
	t.Fatalf("replica %s did not start: %s", addr, lb.String())
	return nil
}

func post(url, auth string, body any) (int, http.Header, []byte, error) {
	b, _ := json.Marshal(body)
	req, _ := http.NewRequest("POST", url, bytes.NewReader(b))
	req.Header.Set("Authorization", "Bearer "+auth)
	req.Header.Set("content-type", "application/json")
	resp, err := http.DefaultClient.Do(req)
	if err != nil {
		return 0, nil, nil, err
	}
	defer resp.Body.Close()
	rb, _ := io.ReadAll(resp.Body)
	return resp.StatusCode, resp.Header, rb, nil
}

// ratOf reads a stored numerator/denominator pair (Postgres NUMERIC may print a scale), in lowest
// terms for comparison. Reading only: the sums come from the core's report.
func ratOf(num, den string) core.Rat {
	return core.Rat{Num: json.Number(strings.Split(num, ".")[0]), Den: json.Number(strings.Split(den, ".")[0])}.Lowest()
}

// spendOf is the charge of one user in the core's report by user (GET /v1/admin/reports/spend),
// and the report's request count for it.
func spendOf(t *testing.T, addr, user string) (core.Rat, int) {
	req, _ := http.NewRequest("GET", "http://"+addr+"/v1/admin/reports/spend?by=user", nil)
	req.Header.Set("Authorization", "Bearer "+adminToken)
	resp, err := http.DefaultClient.Do(req)
	if err != nil {
		t.Fatal(err)
	}
	defer resp.Body.Close()
	var rep struct {
		Rows []struct {
			Key         *string  `json:"key"`
			Requests    int      `json:"requests"`
			ChargeExact core.Rat `json:"charge_exact"`
		} `json:"rows"`
	}
	if err := json.NewDecoder(resp.Body).Decode(&rep); err != nil || resp.StatusCode != 200 {
		t.Fatalf("report: %d %v", resp.StatusCode, err)
	}
	for _, r := range rep.Rows {
		if r.Key != nil && *r.Key == user {
			return r.ChargeExact, r.Requests
		}
	}
	return core.Rat{Num: "0", Den: "1"}, 0
}

func TestTwoReplicas(t *testing.T) {
	if testdb.Backend() != "postgres" {
		t.Skip("needs PROVANT_TEST_DB=postgres://...")
	}
	dbURL := testdb.URL(t)
	dir := t.TempDir()
	bin := filepath.Join(dir, "provant")
	build := exec.Command("go", append(testproc.RaceFlag(), "-o", bin, "github.com/SPLOX-HQ/provant/cmd/provant")...)
	if out, err := build.CombinedOutput(); err != nil {
		t.Fatalf("build: %v %s", err, out)
	}
	up := &mock.Upstream{}
	us := httptest.NewServer(up)
	defer us.Close()
	rcv := &receiver{events: map[string]int{}, ids: map[string]int{}}
	hs := httptest.NewServer(rcv)
	defer hs.Close()
	keyFile := filepath.Join(dir, "mock.key")
	os.WriteFile(keyFile, []byte("mock-provider-key\n"), 0600)
	raw, err := os.ReadFile("../../internal/gateway/testdata/e2e.json")
	if err != nil {
		t.Fatal(err)
	}
	// Edited as text: the core reads the config as written (a decode/encode round trip through Go
	// maps would reorder it).
	text := strings.NewReplacer("MOCK_URL", us.URL, "HOOK_URL", hs.URL, "MOCK_KEY_FILE", keyFile,
		`"plans": {`, `"plans": {"team": {"limits": [{"name": "day", "window": "calendar_day", "amount": 100}]}, `).Replace(string(raw))
	if !strings.Contains(text, `"team"`) || !strings.Contains(text, hookSecret) {
		t.Fatal("e2e.json changed shape: plans or webhook secret not found")
	}
	cb := []byte(text)
	cfg := filepath.Join(dir, "provant.json")
	os.WriteFile(cfg, cb, 0600)

	a := start(t, bin, cfg, dbURL)
	b := start(t, bin, cfg, dbURL)
	if st, _, body, err := post("http://"+a.addr+"/v1/admin/users", adminToken, map[string]any{"id": "carol", "plan": "team"}); err != nil || st != 201 {
		t.Fatalf("create user: %d %s %v", st, body, err)
	}
	if st, _, body, err := post("http://"+b.addr+"/v1/admin/users", adminToken, map[string]any{"id": "carol2", "plan": "pro"}); err != nil || st != 201 {
		t.Fatalf("create user: %d %s %v", st, body, err)
	}

	// 200 parallel requests for carol, split across both replicas. Each charges 1.2024 credits
	// (100k input tokens on the cheap route), so the day's limit of 100 is reached part way.
	const n = 200
	var wg sync.WaitGroup
	var mu sync.Mutex
	status := map[int]int{}
	for i := 0; i < n; i++ {
		wg.Add(1)
		go func(i int) {
			defer wg.Done()
			addr := a.addr
			if i%2 == 1 {
				addr = b.addr
			}
			st, _, body, err := post("http://"+addr+"/v1/chat/completions", appKey, map[string]any{
				"model": "cheap", "user": "carol", "max_tokens": 50,
				"messages": []any{map[string]any{"role": "user", "content": "tokens:100000 go"}}})
			mu.Lock()
			defer mu.Unlock()
			if err != nil {
				status[-1]++
				return
			}
			status[st]++
			if st != 200 && st != 402 {
				t.Errorf("request %d: %d %s", i, st, body)
			}
		}(i)
	}
	wg.Wait()

	db, err := sql.Open("pgx", dbURL)
	if err != nil {
		t.Fatal(err)
	}
	defer db.Close()
	ctx := context.Background()
	// Ledger: one row per request id; the counter equals the sum of the ledger's charges.
	var rows, ids int
	db.QueryRowContext(ctx, `SELECT COUNT(*), COUNT(DISTINCT request_id) FROM ledger WHERE user_id = 'carol'`).Scan(&rows, &ids)
	// The ledger's sum is the core's report (through replica b), not Go arithmetic.
	sum, reported := spendOf(t, b.addr, "carol")
	var cnum, cden string
	var counters int
	db.QueryRowContext(ctx, `SELECT COUNT(*) FROM counters WHERE owner = 'carol'`).Scan(&counters)
	db.QueryRowContext(ctx, `SELECT spent_num::text, spent_den::text FROM counters WHERE owner = 'carol' AND limit_name = 'day'`).Scan(&cnum, &cden)
	counter := ratOf(cnum, cden)
	if rows != status[200] || ids != rows || reported != rows {
		t.Errorf("ledger rows %d, distinct request ids %d, 200 answers %d, rows in the report %d", rows, ids, status[200], reported)
	}
	if counter != sum.Lowest() {
		t.Errorf("counter %s/%s != ledger sum (core report) %s/%s", counter.Num, counter.Den, sum.Num, sum.Den)
	}
	// Webhooks: each limit event once per window (the receiver may get a retry only on failure).
	deadline := time.Now().Add(10 * time.Second)
	for time.Now().Before(deadline) {
		rcv.mu.Lock()
		got := len(rcv.events)
		rcv.mu.Unlock()
		if got >= 2 {
			break
		}
		time.Sleep(100 * time.Millisecond)
	}
	time.Sleep(time.Second)
	rcv.mu.Lock()
	var warn, reached int
	for ev, k := range rcv.events {
		switch {
		case strings.HasPrefix(ev, "limit.warning user/carol/day"):
			warn += k
		case strings.HasPrefix(ev, "limit.reached user/carol/day"):
			reached += k
		}
	}
	dupIDs := 0
	for _, k := range rcv.ids {
		if k > 1 {
			dupIDs++
		}
	}
	events := fmt.Sprint(rcv.events)
	bad := rcv.bad
	rcv.mu.Unlock()
	if warn != 1 || reached != 1 || dupIDs != 0 || bad != 0 {
		t.Errorf("webhooks: limit.warning %d, limit.reached %d (want 1 each), duplicate ids %d, bad signatures %d: %s",
			warn, reached, dupIDs, bad, events)
	}
	var marks int
	db.QueryRowContext(ctx, `SELECT COUNT(*) FROM webhook_marks WHERE owner = 'carol'`).Scan(&marks)
	fmt.Printf("two replicas, %d parallel requests for one user: %d answered 200, %d answered 402; ledger rows %d (distinct request ids %d); counter day = %s/%s = ledger sum from the core's report %s/%s (%s credits); limit.warning sent %d, limit.reached sent %d; marks %d\n",
		n, status[200], status[402], rows, ids, counter.Num, counter.Den, sum.Num, sum.Den, counter.Decimal(), warn, reached, marks)

	// Once the burst is charged, either replica refuses the next request: admission reads the
	// counters the other replica wrote.
	for _, r := range []*replica{a, b} {
		st, _, body, _ := post("http://"+r.addr+"/v1/chat/completions", appKey, map[string]any{
			"model": "cheap", "user": "carol", "max_tokens": 50,
			"messages": []any{map[string]any{"role": "user", "content": "one more"}}})
		if st != 402 {
			t.Errorf("after the burst, replica %s answered %d %s (want 402)", r.addr, st, body)
		}
	}
	fmt.Printf("after the burst both replicas refuse carol with 402 (limit 100, spent %s): the overshoot was the requests in flight at once\n", counter.Decimal())

	// Health: failures recorded by replica a are seen by replica b within 100 ms, with the health
	// cache on (the default): b drops its kept table at a's notification.
	before := up.Fails.Load()
	for i := 0; i < 6; i++ {
		post("http://"+a.addr+"/v1/chat/completions", appKey, map[string]any{"model": "fallback", "user": "carol2",
			"max_tokens": 50, "messages": []any{map[string]any{"role": "user", "content": "hi"}}})
	}
	afterA := up.Fails.Load()
	// The documented bound: b sees a's health within 100 ms (its kept table is dropped at a's
	// provant_health notification; the cache is on, default 1000 ms).
	time.Sleep(100 * time.Millisecond)
	for i := 0; i < 3; i++ {
		st, h, body, _ := post("http://"+b.addr+"/v1/chat/completions", appKey, map[string]any{"model": "fallback",
			"user": "carol2", "max_tokens": 50, "messages": []any{map[string]any{"role": "user", "content": "hi"}}})
		if st != 200 || h.Get("X-Provant-Deployment") != "mockanth/claude-big" {
			t.Errorf("replica b fallback: %d %s %s", st, h.Get("X-Provant-Deployment"), body)
		}
	}
	afterB := up.Fails.Load()
	if afterA-before < 1 || afterB != afterA {
		t.Errorf("health not shared: failing deployment called %d times through a, then %d more through b (want 0)",
			afterA-before, afterB-afterA)
	}
	fmt.Printf("health shared: fail-small failed %d times through replica a, then replica b sent it 0 requests (paused by a's failures)\n", afterA-before)
	if t.Failed() {
		t.Logf("replica a log:\n%s\nreplica b log:\n%s", a.log, b.log)
	}
}
