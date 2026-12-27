package process

import (
	"context"
	"encoding/json"
	"fmt"
	"net/http"
	"net/http/httptest"
	"strings"
	"sync"
	"sync/atomic"
	"syscall"
	"testing"
	"time"

	"github.com/SPLOX-HQ/provant/internal/besttime"
	"github.com/SPLOX-HQ/provant/internal/mock"
	"github.com/SPLOX-HQ/provant/internal/store"
	"github.com/SPLOX-HQ/provant/internal/testdb"
	"github.com/SPLOX-HQ/provant/internal/testproc"
)

// A replica whose config file lacks a plan that users in the database are on.

// withWh2 are the replacements that add plan wh2 to the e2e config (replica r1's newer file).
var withWh2 = []string{`"prepaid": {"prepaid": true}`,
	`"prepaid": {"prepaid": true}, "wh2": {"limits": [{"name": "month", "window": "calendar_month", "amount": 1000}]}`}

func chatCode(t *testing.T, p *testproc.Proc, bearer, user string) int {
	body := map[string]any{"model": "default", "max_tokens": 20, "messages": []any{map[string]any{"role": "user", "content": "hi"}}}
	if user != "" {
		body["user"] = user
	}
	st, _ := call(t, p, "POST", "/v1/chat/completions", bearer, body)
	return st
}

// throughput sends requests of the users for d from 16 clients: answers per second, and the
// statuses that were not 200.
func throughput(p *testproc.Proc, users []string, d time.Duration) (float64, map[int]int) {
	var n atomic.Int64
	var mu sync.Mutex
	bad := map[int]int{}
	stop := time.Now().Add(d)
	cl := &http.Client{Timeout: 30 * time.Second}
	var wg sync.WaitGroup
	for g := 0; g < 16; g++ {
		wg.Add(1)
		go func(g int) {
			defer wg.Done()
			for i := g; time.Now().Before(stop); i += 16 {
				b, _ := json.Marshal(map[string]any{"model": "default", "max_tokens": 20, "user": users[i%len(users)],
					"messages": []any{map[string]any{"role": "user", "content": "hi"}}})
				req, _ := http.NewRequest("POST", p.URL("/v1/chat/completions"), strings.NewReader(string(b)))
				req.Header.Set("Authorization", "Bearer "+appKey)
				req.Header.Set("content-type", "application/json")
				st := 0
				if resp, err := cl.Do(req); err == nil {
					st = resp.StatusCode
					resp.Body.Close()
				}
				if st != 200 {
					mu.Lock()
					bad[st]++
					mu.Unlock()
				}
				n.Add(1)
			}
		}(g)
	}
	t0 := time.Now()
	wg.Wait()
	return float64(n.Load()) / time.Since(t0).Seconds(), bad
}

// TestPlanRollout (Postgres): replica r1 runs the newer file (plan wh2), r2 the older one. With
// 2,000 users in the database, an admin puts a user on wh2 through r1, then revokes dave's key,
// freezes carol and limits bob to 0. r2 applies all of it (dave 401, carol 403, bob 402) and refuses
// the wh2 user with 403 plan_unknown; it logs the user once, and keeps at least 80% of its
// throughput.
func TestPlanRollout(t *testing.T) {
	if testdb.Backend() != "postgres" {
		t.Skip("replicas share a Postgres database (PROVANT_TEST_DB=postgres://...)")
	}
	bin := testproc.Build(t)
	us := httptest.NewServer(&mock.Upstream{})
	defer us.Close()
	dirA, dirB := t.TempDir(), t.TempDir()
	db := dbFor(t, dirA)
	env := []string{"PROVANT_DB=" + db, "PROVANT_ADMIN_TOKEN=" + adminTok, "PROVANT_LOG_LEVEL=warn"}
	r1 := testproc.Start(t, bin, testproc.Config(t, dirA, us.URL, "", withWh2...), testproc.Addr(t, 60), env...)
	r2 := testproc.Start(t, bin, testproc.Config(t, dirB, us.URL, ""), testproc.Addr(t, 61), env...)

	// 2,000 users, written as r1's admin API writes them (one revision).
	st, err := store.Open(db)
	if err != nil {
		t.Fatal(err)
	}
	ctx := context.Background()
	users := make([]string, 2000)
	for i := range users {
		users[i] = fmt.Sprintf("load%04d", i)
		if err := st.PutDoc(ctx, "users", users[i], json.RawMessage(`{"plan":"pro"}`), time.Now().Unix()); err != nil {
			t.Fatal(err)
		}
	}
	if _, err := st.BumpBillingRev(ctx); err != nil {
		t.Fatal(err)
	}
	st.Close()
	for _, u := range []string{"bob", "dave", "carol"} {
		mkUser(t, r1, u, "pro")
	}
	code, out := call(t, r1, "POST", "/v1/admin/keys", adminTok, map[string]any{"user": "dave", "name": "k"})
	var key struct{ ID, Key string }
	json.Unmarshal(out, &key)
	if code != 201 || key.Key == "" {
		t.Fatalf("key: %d", code)
	}
	if a, b, c, d := chatCode(t, r2, appKey, "bob"), chatCode(t, r2, appKey, "carol"), chatCode(t, r2, key.Key, ""), chatCode(t, r1, appKey, "bob"); a != 200 || b != 200 || c != 200 || d != 200 {
		t.Fatalf("before: r2 bob %d carol %d dave's key %d, r1 bob %d", a, b, c, d)
	}
	before, bad := throughput(r2, users, 6*time.Second)
	if len(bad) > 0 {
		t.Fatalf("r2 before: not 200: %v", bad)
	}

	mkUser(t, r1, "newplan-user", "wh2")
	if code, _ := call(t, r1, "DELETE", "/v1/admin/keys/"+key.ID, adminTok, nil); code != 200 {
		t.Fatalf("revoke on r1: %d", code)
	}
	if code, _ := call(t, r1, "PATCH", "/v1/admin/users/carol", adminTok, map[string]any{"frozen": true}); code != 200 {
		t.Fatalf("freeze on r1: %d", code)
	}
	if code, _ := call(t, r1, "PATCH", "/v1/admin/users/bob", adminTok, map[string]any{"limits": []any{
		map[string]any{"name": "m", "window": "calendar_month", "amount": 0}}}); code != 200 {
		t.Fatalf("limit on r1: %d", code)
	}
	d, c, b := chatCode(t, r2, key.Key, ""), chatCode(t, r2, appKey, "carol"), chatCode(t, r2, appKey, "bob")
	st2, body := call(t, r2, "POST", "/v1/chat/completions", appKey, map[string]any{"model": "default", "user": "newplan-user",
		"messages": []any{map[string]any{"role": "user", "content": "hi"}}})
	if d != 401 || c != 403 || b != 402 || st2 != 403 || !strings.Contains(string(body), `"code":"plan_unknown"`) || !strings.Contains(string(body), `\"wh2\"`) {
		t.Fatalf("r2 after: dave's revoked key %d, frozen carol %d, bob with limit 0 %d, newplan-user %d %s", d, c, b, st2, body)
	}
	if st1 := chatCode(t, r1, appKey, "newplan-user"); st1 != 200 {
		t.Fatalf("r1 newplan-user: %d", st1)
	}
	after := before * besttime.AtLeast(t, fmt.Sprintf("r2 throughput with 2,000 users after the plan change / before (%.0f requests/s)", before), 0.8,
		func(run int) float64 {
			rate, bad := throughput(r2, users, 6*time.Second)
			if len(bad) > 0 {
				t.Fatalf("r2 after: not 200: %v", bad)
			}
			return rate / before
		})
	if code, out := call(t, r2, "GET", "/readyz", "", nil); code != 200 {
		t.Fatalf("r2 /readyz: %d %s", code, out)
	}
	if code, out := call(t, r2, "GET", "/v1/admin/billing/status", adminTok, nil); code != 200 || !strings.Contains(string(out), `{"plan":"wh2","user":"newplan-user"}`) {
		t.Fatalf("r2 billing_status: %d %s", code, out)
	}
	log := r2.Log()
	if n := strings.Count(log, "users on plans this configuration lacks"); n != 1 || strings.Contains(log, "billing revision refused") {
		t.Fatalf("r2 logged the unknown plan %d times (want 1):\n%s", n, log)
	}
	t.Logf("PASS r2 without wh2: dave's revoked key 401, frozen carol 403, bob (limit 0) 402, newplan-user 403 plan_unknown; ready; logged once; throughput %.0f -> %.0f requests/s with 2,000 users", before, after)
}

// TestPlanRemoved: wh2 is removed from the file while user pr-user is on it. A restart on that file
// starts and is ready: pr-user gets 403 plan_unknown, pr-other 200. A reload with wh2 back serves
// pr-user, and a reload with it removed again is taken (not refused) with the same answers as the
// restart.
func TestPlanRemoved(t *testing.T) {
	bin := testproc.Build(t)
	us := httptest.NewServer(&mock.Upstream{})
	defer us.Close()
	dir := t.TempDir()
	db := dbFor(t, dir)
	env := []string{"PROVANT_DB=" + db, "PROVANT_ADMIN_TOKEN=" + adminTok, "PROVANT_LOG_LEVEL=warn"}
	cfg := testproc.Config(t, dir, us.URL, "", withWh2...)
	p := testproc.Start(t, bin, cfg, testproc.Addr(t, 62), env...)
	mkUser(t, p, "pr-user", "wh2")
	mkUser(t, p, "pr-other", "free")
	if a, b := chatCode(t, p, appKey, "pr-user"), chatCode(t, p, appKey, "pr-other"); a != 200 || b != 200 {
		t.Fatalf("before: pr-user %d pr-other %d", a, b)
	}
	p.Signal(syscall.SIGTERM)
	if code, ok := p.Wait(30 * time.Second); !ok || code != 0 {
		t.Fatalf("stop: %v %d", ok, code)
	}
	testproc.Config(t, dir, us.URL, "") // the same path, without wh2
	p = testproc.StartNoWait(t, bin, cfg, testproc.Addr(t, 62), env...)
	if !p.WaitHealthy(30 * time.Second) {
		code, _ := p.Wait(time.Second)
		t.Fatalf("the restart with wh2 removed did not start (exit code %d): a crash loop under a restart policy\n%s", code, p.Log())
	}
	if code, out := call(t, p, "GET", "/readyz", "", nil); code != 200 {
		t.Fatalf("/readyz after the restart: %d %s", code, out)
	}
	check := func(when string) {
		st, body := call(t, p, "POST", "/v1/chat/completions", appKey, map[string]any{"model": "default", "user": "pr-user",
			"messages": []any{map[string]any{"role": "user", "content": "hi"}}})
		if st != 403 || !strings.Contains(string(body), `"code":"plan_unknown"`) || !strings.Contains(string(body), `\"wh2\"`) {
			t.Fatalf("%s: pr-user %d %s", when, st, body)
		}
		if st := chatCode(t, p, appKey, "pr-other"); st != 200 {
			t.Fatalf("%s: pr-other %d", when, st)
		}
	}
	check("after the restart")
	reload := func() {
		code, out := call(t, p, "POST", "/v1/admin/reload", adminTok, nil)
		if code != 200 || !strings.Contains(string(out), `"reloaded":true`) {
			t.Fatalf("reload: %d %s", code, out)
		}
	}
	testproc.Config(t, dir, us.URL, "", withWh2...)
	reload()
	if st := chatCode(t, p, appKey, "pr-user"); st != 200 {
		t.Fatalf("pr-user with wh2 back: %d", st)
	}
	testproc.Config(t, dir, us.URL, "")
	reload()
	check("after a reload with wh2 removed again")
	t.Log("PASS wh2 removed with pr-user on it: the restart starts and is ready, a reload takes the file; pr-user 403 plan_unknown, pr-other 200; with wh2 back pr-user is served")
}
