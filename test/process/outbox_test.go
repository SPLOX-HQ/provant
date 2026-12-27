package process

import (
	"context"
	"encoding/json"
	"fmt"
	"io"
	"net"
	"net/http"
	"net/http/httptest"
	"sort"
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

// Webhooks are delivered at least once from the outbox: through a receiver outage, under load,
// across kill -9, SIGTERM and two replicas.

// hookAttempt is one POST the receiver got.
type hookAttempt struct {
	id, event, user, reqID string
	status                 int
}

// hookRecv is a webhook receiver: status (0: 204) and delay are what it answers; firstDelay
// holds only the first attempt of each delivery id.
type hookRecv struct {
	mu         sync.Mutex
	attempts   []hookAttempt
	seen       map[string]int
	status     atomic.Int32
	delay      atomic.Int64 // ms
	firstDelay atomic.Int64 // ms
}

func newHookRecv() *hookRecv { return &hookRecv{seen: map[string]int{}} }

func (h *hookRecv) ServeHTTP(w http.ResponseWriter, r *http.Request) {
	b, _ := io.ReadAll(r.Body)
	var m struct {
		ID    string         `json:"id"`
		Event string         `json:"event"`
		Data  map[string]any `json:"data"`
	}
	json.Unmarshal(b, &m)
	id := r.Header.Get("X-Provant-Delivery")
	h.mu.Lock()
	h.seen[id]++
	first := h.seen[id] == 1
	h.mu.Unlock()
	if d := h.firstDelay.Load(); d > 0 && first {
		time.Sleep(time.Duration(d) * time.Millisecond)
	}
	if d := h.delay.Load(); d > 0 {
		time.Sleep(time.Duration(d) * time.Millisecond)
	}
	status := int(h.status.Load())
	if status == 0 {
		status = 204
	}
	a := hookAttempt{id: id, event: r.Header.Get("X-Provant-Event"), status: status}
	if m.ID != id {
		a.event = "BODY-ID-MISMATCH " + m.ID
	}
	data := m.Data
	if rec, ok := data["record"].(map[string]any); ok { // usage.recorded: the record row
		data = rec
	}
	if u, ok := data["user"].(string); ok {
		a.user = u
	} else if w, ok := data["window"].(map[string]any); ok {
		a.user, _ = w["owner"].(string)
	}
	a.reqID, _ = data["request_id"].(string)
	h.mu.Lock()
	h.attempts = append(h.attempts, a)
	h.mu.Unlock()
	w.WriteHeader(status)
}

func (h *hookRecv) all() []hookAttempt {
	h.mu.Lock()
	defer h.mu.Unlock()
	return append([]hookAttempt{}, h.attempts...)
}

// delivered: per delivery id, its 2xx attempts.
func (h *hookRecv) delivered() map[string][]hookAttempt {
	out := map[string][]hookAttempt{}
	for _, a := range h.all() {
		if a.status < 300 {
			out[a.id] = append(out[a.id], a)
		}
	}
	return out
}

// outboxGateway starts provant on offset with the e2e config, webhooks to hook (usage.recorded
// on when usage), on db.
func outboxGateway(t *testing.T, bin, dir, upstream, hook, db string, offset int, usage bool, env ...string) *testproc.Proc {
	t.Helper()
	var repl []string
	if usage {
		repl = []string{`"usage_recorded": false`, `"usage_recorded": true`}
	}
	cfg := testproc.Config(t, dir, upstream, hook, repl...)
	env = append([]string{"PROVANT_DB=" + db, "PROVANT_ADMIN_TOKEN=" + adminTok, "PROVANT_LOG_LEVEL=warn"}, env...)
	return testproc.Start(t, bin, cfg, testproc.Addr(t, offset), env...)
}

func mkUser(t *testing.T, p *testproc.Proc, id, plan string) {
	t.Helper()
	if st, b := call(t, p, "POST", "/v1/admin/users", adminTok, map[string]any{"id": id, "plan": plan}); st != 201 {
		t.Fatalf("user %s: %d %s", id, st, b)
	}
}

func chatAs(t *testing.T, p *testproc.Proc, user, route, text string) (int, string) {
	st, b, _ := chatAsID(t, p, user, route, text)
	return st, string(b)
}

func chatAsID(t *testing.T, p *testproc.Proc, user, route, text string) (int, []byte, string) {
	t.Helper()
	return callWithID(t, p, "POST", "/v1/chat/completions", appKey, map[string]any{"model": route, "user": user,
		"max_tokens": 20, "messages": []any{map[string]any{"role": "user", "content": text}}})
}

// outboxCount is the number of rows in the outbox (-1: there is no outbox table).
func outboxCount(t *testing.T, db string) int {
	t.Helper()
	st, err := store.Open(db)
	if err != nil {
		t.Fatal(err)
	}
	defer st.Close()
	var n int
	if err := st.DB.QueryRowContext(context.Background(), `SELECT count(*) FROM webhook_outbox`).Scan(&n); err != nil {
		return -1
	}
	return n
}

// allDelivered: every ledger row's usage.recorded was delivered (2xx), and the outbox is empty.
func allDelivered(t *testing.T, rc *hookRecv, db string) bool {
	got := map[string]bool{}
	for _, a := range rc.all() {
		if a.event == "usage.recorded" && a.status < 300 {
			got[a.reqID] = true
		}
	}
	for id := range ledgerIDs(t, db) {
		if !got[id] {
			return false
		}
	}
	return outboxCount(t, db) <= 0
}

// ledgerIDs are the request ids of the ledger rows.
func ledgerIDs(t *testing.T, db string) map[string]bool {
	t.Helper()
	st, err := store.Open(db)
	if err != nil {
		t.Fatal(err)
	}
	defer st.Close()
	rows, err := st.DB.QueryContext(context.Background(), `SELECT request_id FROM ledger`)
	if err != nil {
		t.Fatal(err)
	}
	defer rows.Close()
	out := map[string]bool{}
	for rows.Next() {
		var id string
		rows.Scan(&id)
		out[id] = true
	}
	return out
}

func waitUntil(d time.Duration, ok func() bool) bool {
	end := time.Now().Add(d)
	for time.Now().Before(end) {
		if ok() {
			return true
		}
		time.Sleep(200 * time.Millisecond)
	}
	return ok()
}

// usageCheck compares the delivered usage.recorded events with the ledger: every row's event
// delivered (2xx) at least once, under one delivery id; it answers the ids delivered more than once.
func usageCheck(t *testing.T, rc *hookRecv, db string) (rows int, redelivered []string) {
	t.Helper()
	ids := ledgerIDs(t, db)
	byReq := map[string]map[string]bool{} // request id -> delivery ids seen (any attempt)
	got := map[string]bool{}              // request ids delivered
	for _, a := range rc.all() {
		if a.event != "usage.recorded" {
			continue
		}
		if byReq[a.reqID] == nil {
			byReq[a.reqID] = map[string]bool{}
		}
		byReq[a.reqID][a.id] = true
		if a.status < 300 {
			got[a.reqID] = true
		}
	}
	var missing []string
	for id := range ids {
		if !got[id] {
			missing = append(missing, id)
		}
		if len(byReq[id]) > 1 {
			t.Fatalf("request %s's usage.recorded came with %d delivery ids", id, len(byReq[id]))
		}
	}
	if len(missing) > 0 {
		t.Fatalf("%d of %d ledger rows have no delivered usage.recorded (e.g. %s)", len(missing), len(ids), missing[0])
	}
	for id, as := range rc.delivered() {
		if len(as) > 1 {
			redelivered = append(redelivered, id)
		}
	}
	sort.Strings(redelivered)
	return len(ids), redelivered
}

// TestOutboxReceiverDown: 10 users cross 80% and 100% of a limit while the receiver answers 500,
// then is down (connection refused), 60 s in all. After it recovers, all 20 limit events are
// delivered, each once, each under one delivery id on every attempt.
func TestOutboxReceiverDown(t *testing.T) {
	bin := testproc.Build(t)
	us := httptest.NewServer(&mock.Upstream{})
	defer us.Close()
	rc := newHookRecv()
	rc.status.Store(500)
	hookAddr := testproc.Addr(t, 56)
	serve := func() (*http.Server, net.Listener) {
		l, err := net.Listen("tcp", hookAddr)
		if err != nil {
			t.Fatal(err)
		}
		srv := &http.Server{Handler: rc}
		go srv.Serve(l)
		return srv, l
	}
	hs, _ := serve()
	dir := t.TempDir()
	db := dbFor(t, dir)
	p := outboxGateway(t, bin, dir, us.URL, "http://"+hookAddr, db, 55, false, "PROVANT_WEBHOOK_RETRY_MAX_S=5")
	t0 := time.Now()
	for i := 0; i < 10; i++ {
		mkUser(t, p, fmt.Sprintf("down%d", i), "free")
	}
	for i := 0; i < 10; i++ {
		for j := 0; j < 2; j++ { // 60 credits each; the free month is 100: the second crosses 80% and 100%
			if st, b := chatAs(t, p, fmt.Sprintf("down%d", i), "cheap", "tokens:5000000 outage"); st != 200 {
				t.Fatalf("chat: %d %s", st, b)
			}
		}
	}
	time.Sleep(time.Until(t0.Add(30 * time.Second)))
	hs.Close() // down: connection refused
	time.Sleep(time.Until(t0.Add(60 * time.Second)))
	failed := len(rc.all())
	rc.status.Store(0)
	hs, _ = serve()
	defer hs.Close()
	limit := func() map[string][]hookAttempt {
		out := map[string][]hookAttempt{}
		for _, as := range rc.delivered() {
			if a := as[0]; a.event == "limit.warning" || a.event == "limit.reached" {
				out[a.user+" "+a.event] = append(out[a.user+" "+a.event], as...)
			}
		}
		return out
	}
	if !waitUntil(30*time.Second, func() bool { return len(limit()) == 20 }) {
		t.Fatalf("after the outage %d of 20 limit events delivered", len(limit()))
	}
	time.Sleep(time.Second)
	ids := map[string]map[string]bool{}
	for _, a := range rc.all() {
		k := a.user + " " + a.event
		if ids[k] == nil {
			ids[k] = map[string]bool{}
		}
		ids[k][a.id] = true
	}
	for k, as := range limit() {
		if len(as) != 1 || len(ids[k]) != 1 {
			t.Fatalf("%s: %d deliveries, %d delivery ids", k, len(as), len(ids[k]))
		}
	}
	if !waitUntil(10*time.Second, func() bool { return outboxCount(t, db) == 0 }) {
		t.Fatalf("outbox not empty: %d (-1: no outbox)", outboxCount(t, db))
	}
	t.Logf("PASS receiver 500 for 30 s then down for 30 s: %d failed attempts, then all 20 limit events delivered once, one delivery id each, outbox empty", failed)
}

// TestOutboxLoad: 10 s of load with usage.recorded on and a receiver taking 20 ms per delivery.
// Every ledger row's event is delivered, none twice, and the outbox empties.
func TestOutboxLoad(t *testing.T) {
	bin := testproc.Build(t)
	us := httptest.NewServer(&mock.Upstream{})
	defer us.Close()
	rc := newHookRecv()
	rc.delay.Store(20)
	hs := httptest.NewServer(rc)
	defer hs.Close()
	dir := t.TempDir()
	db := dbFor(t, dir)
	p := outboxGateway(t, bin, dir, us.URL, hs.URL, db, 55, true)
	for i := 0; i < 50; i++ {
		mkUser(t, p, fmt.Sprintf("load%d", i), "pro")
	}
	var n, bad atomic.Int64
	stop := time.Now().Add(10 * time.Second)
	var wg sync.WaitGroup
	for g := 0; g < 16; g++ {
		wg.Add(1)
		go func(g int) {
			defer wg.Done()
			for i := 0; time.Now().Before(stop); i++ {
				if st, _ := chatAs(t, p, fmt.Sprintf("load%d", (g*7+i)%50), "default", "hi"); st != 200 {
					bad.Add(1)
				}
				n.Add(1)
			}
		}(g)
	}
	wg.Wait()
	if bad.Load() > 0 {
		t.Fatalf("%d of %d requests failed", bad.Load(), n.Load())
	}
	waitUntil(120*time.Second, func() bool { return allDelivered(t, rc, db) })
	rows, again := usageCheck(t, rc, db)
	if n := outboxCount(t, db); n != 0 {
		t.Fatalf("outbox still holds %d events 120 s after the load", n)
	}
	if len(again) > 0 {
		t.Fatalf("%d events delivered twice without a kill (e.g. %s)", len(again), again[0])
	}
	t.Logf("PASS 10 s of load: %d requests, %d ledger rows, every usage.recorded delivered once, 0 dropped, outbox empty", n.Load(), rows)
}

// TestOutboxKill: kill -9 with events pending, 8 of them in flight at the receiver. After a restart
// every ledger row's event is delivered; the ones in flight at the kill are delivered again with the
// same delivery id (at least once; receivers deduplicate by it).
func TestOutboxKill(t *testing.T) {
	bin := testproc.Build(t)
	us := httptest.NewServer(&mock.Upstream{})
	defer us.Close()
	rc := newHookRecv()
	rc.firstDelay.Store(3000)
	hs := httptest.NewServer(rc)
	defer hs.Close()
	dir := t.TempDir()
	db := dbFor(t, dir)
	p := outboxGateway(t, bin, dir, us.URL, hs.URL, db, 55, true)
	mkUser(t, p, "kill", "pro")
	for i := 0; i < 30; i++ {
		if st, b := chatAs(t, p, "kill", "default", "hi"); st != 200 {
			t.Fatalf("chat: %d %s", st, b)
		}
	}
	time.Sleep(500 * time.Millisecond) // the first 8 are at the receiver, held 3 s
	p.Kill()
	p.Wait(10 * time.Second)
	pending := outboxCount(t, db)
	time.Sleep(3 * time.Second) // the held attempts end (their answers go nowhere)
	rc.firstDelay.Store(0)
	outboxGateway(t, bin, dir, us.URL, hs.URL, db, 55, true)
	waitUntil(60*time.Second, func() bool { return allDelivered(t, rc, db) })
	rows, again := usageCheck(t, rc, db)
	if n := outboxCount(t, db); n != 0 {
		t.Fatalf("outbox still holds %d events after the restart", n)
	}
	if rows != 30 || pending != 30 || len(again) == 0 {
		t.Fatalf("ledger rows %d (want 30), pending at the kill %d (want 30), delivered again %d (want the ones in flight)", rows, pending, len(again))
	}
	t.Logf("PASS kill -9 with 30 events pending (%d in flight): after the restart all 30 delivered; %d delivered again, each with its first delivery id", len(again), len(again))
}

// TestOutboxTerm: SIGTERM with 60 events waiting and a receiver taking 1 s per delivery. The process
// exits 0 promptly, the deliveries in flight recorded; after a restart every one of the 60 is
// delivered, none twice.
func TestOutboxTerm(t *testing.T) {
	bin := testproc.Build(t)
	var left int
	took := besttime.Within(t, "exit after SIGTERM with 60 webhook events waiting (receiver 1 s per delivery)", 15*time.Second, func(run int) time.Duration {
		us := httptest.NewServer(&mock.Upstream{})
		defer us.Close()
		rc := newHookRecv()
		rc.delay.Store(1000)
		hs := httptest.NewServer(rc)
		defer hs.Close()
		dir := t.TempDir()
		db := dbFor(t, dir)
		p := outboxGateway(t, bin, dir, us.URL, hs.URL, db, 55, true)
		for i := 0; i < 5; i++ {
			mkUser(t, p, fmt.Sprintf("term%d", i), "pro")
		}
		for i := 0; i < 60; i++ {
			if st, b := chatAs(t, p, fmt.Sprintf("term%d", i%5), "default", "hi"); st != 200 {
				t.Fatalf("chat: %d %s", st, b)
			}
		}
		t0 := time.Now()
		p.Signal(syscall.SIGTERM)
		code, ok := p.Wait(30 * time.Second)
		took := time.Since(t0)
		if !ok || code != 0 {
			t.Fatalf("after SIGTERM: exited %v code %d in %v\n%s", ok, code, took, p.Log())
		}
		left = outboxCount(t, db)
		rc.delay.Store(0)
		outboxGateway(t, bin, dir, us.URL, hs.URL, db, 55, true)
		waitUntil(60*time.Second, func() bool { return allDelivered(t, rc, db) })
		rows, again := usageCheck(t, rc, db)
		if n := outboxCount(t, db); n != 0 {
			t.Fatalf("outbox still holds %d events after the restart", n)
		}
		if rows != 60 || len(again) > 0 {
			t.Fatalf("ledger rows %d (want 60), delivered twice %v (want none)", rows, again)
		}
		return took
	})
	t.Logf("PASS SIGTERM with 60 events: exit 0 in %v (fastest run) with %d left in the outbox; after the restart all 60 delivered once", took.Round(time.Millisecond), left)
}

// TestOutboxReplicas (Postgres): two processes on one database share the outbox. 40 parallel
// requests of one user crossing 80% and 100% and 200 of 20 others, split between them: every
// usage.recorded and request.refused event is delivered, limit.warning and limit.reached once each,
// and no delivery id twice (no double claim).
func TestOutboxReplicas(t *testing.T) {
	if testdb.Backend() != "postgres" {
		t.Skip("replicas share a Postgres database (PROVANT_TEST_DB=postgres://...)")
	}
	bin := testproc.Build(t)
	us := httptest.NewServer(&mock.Upstream{})
	defer us.Close()
	rc := newHookRecv()
	rc.delay.Store(10)
	hs := httptest.NewServer(rc)
	defer hs.Close()
	dir := t.TempDir()
	db := dbFor(t, dir)
	a := outboxGateway(t, bin, dir, us.URL, hs.URL, db, 55, true)
	b := outboxGateway(t, bin, t.TempDir(), us.URL, hs.URL, db, 57, true)
	mkUser(t, a, "rep", "pro")
	for i := 0; i < 20; i++ {
		mkUser(t, a, fmt.Sprintf("rep%d", i), "pro")
	}
	// A transport or database error is not an admission refusal. Match every
	// accepted or refused request to its own event, not just to a total.
	type expectation struct{ user, event string }
	want := make(map[string]expectation)
	var mu sync.Mutex
	var refused int
	send := func(p *testproc.Proc, user, route, text string, over bool) {
		t.Helper()
		status, body, id := chatAsID(t, p, user, route, text)
		event := "usage.recorded"
		if status != http.StatusOK || over {
			var reply struct{ Error struct{ Code string } }
			if json.Unmarshal(body, &reply) != nil || user != "rep" || status != http.StatusPaymentRequired || reply.Error.Code != "limit_reached" {
				t.Errorf("unexpected response: user=%s status=%d code=%q request=%q after burst=%t", user, status, reply.Error.Code, id, over)
				return
			}
			event = "request.refused"
		}
		mu.Lock()
		defer mu.Unlock()
		if _, exists := want[id]; id == "" || exists {
			t.Errorf("missing or repeated request ID %q", id)
			return
		}
		want[id] = expectation{user, event}
		if event == "request.refused" {
			refused++
		}
	}
	var wg sync.WaitGroup
	const burst = 240
	for i := range burst {
		wg.Go(func() {
			p := a
			if i%2 == 1 {
				p = b
			}
			if i < 40 {
				send(p, "rep", "cheap", "tokens:5000000 replicas", false) // 60 credits; the 5h limit is 500
			} else {
				send(p, fmt.Sprintf("rep%d", i%20), "default", "hi", false)
			}
		})
	}
	wg.Wait()
	// The whole burst can be admitted before the first charge commits.
	// Now each replica must refuse and produce a distinct request.refused.
	send(a, "rep", "cheap", "after", true)
	send(b, "rep", "cheap", "after", true)
	if !waitUntil(60*time.Second, func() bool { return allDelivered(t, rc, db) }) {
		t.Fatal("timed out waiting for the webhook outbox to drain")
	}
	time.Sleep(time.Second)
	rows, again := usageCheck(t, rc, db)
	if n := outboxCount(t, db); n != 0 {
		t.Fatalf("outbox still holds %d events", n)
	}
	if len(again) > 0 {
		t.Fatalf("delivered by both replicas (or twice): %v", again)
	}
	if rows+refused != burst+2 {
		t.Fatalf("%d ledger rows + %d refusals, want %d requests", rows, refused, burst+2)
	}
	count := map[string]int{}
	for _, as := range rc.delivered() {
		x := as[0]
		if x.event == "limit.warning" || x.event == "limit.reached" {
			if x.user != "rep" || want[x.reqID] != (expectation{"rep", "usage.recorded"}) {
				t.Fatalf("%s not tied to a charge for rep: request %q", x.event, x.reqID)
			}
			count[x.event]++
			continue
		}
		if e, ok := want[x.reqID]; !ok || e != (expectation{x.user, x.event}) {
			t.Fatalf("unexpected webhook for request %q: user=%q event=%q", x.reqID, x.user, x.event)
		}
		count[x.reqID]++
	}
	for id, e := range want {
		if count[id] != 1 {
			t.Fatalf("request %q for %s: got %d %s events, want one", id, e.user, count[id], e.event)
		}
	}
	if count["limit.warning"] != 1 || count["limit.reached"] != 1 {
		t.Fatalf("user rep: warnings=%d reached=%d, want one each", count["limit.warning"], count["limit.reached"])
	}
	t.Logf("PASS two replicas: %d ledger rows, %d refusals; every event delivered once, limit.warning and limit.reached once, no delivery id twice", rows, refused)
}
