package gateway_test

import (
	"context"
	"encoding/json"
	"fmt"
	"math/rand/v2"
	"net/http"
	"net/http/httptest"
	"strings"
	"sync"
	"testing"
	"time"

	"github.com/SPLOX-HQ/provant/internal/gateway"
	"github.com/SPLOX-HQ/provant/internal/store"
	"github.com/SPLOX-HQ/provant/internal/testdb"
)

func waitFor(d time.Duration, ok func() bool) bool {
	end := time.Now().Add(d)
	for time.Now().Before(end) {
		if ok() {
			return true
		}
		time.Sleep(50 * time.Millisecond)
	}
	return ok()
}

// TestOutboxRetries: while the receiver answers 500, a user's limit crossing (limit.warning and
// limit.reached of one charge) waits in the outbox, retried with the same delivery ids; when the
// receiver answers 2xx again both are delivered, warning first, and the outbox is empty.
func TestOutboxRetries(t *testing.T) {
	t.Setenv("PROVANT_WEBHOOK_RETRY_MAX_S", "1")
	e := setup(t)
	e.mustAdmin("POST", "/v1/admin/users", map[string]any{"id": "obx", "plan": "free"}, 201)
	e.hooks.status.Store(500)
	for i := 0; i < 2; i++ { // 60 credits each, the free plan's month is 100: the second crosses 80% and 100%
		if r := e.chat("obx", "cheap", "tokens:5000000 outbox", nil); r.Status != 200 {
			t.Fatalf("chat %d: %d %s", i, r.Status, r.Raw)
		}
	}
	failedTwice := func() bool {
		n := map[string]int{}
		for _, a := range e.hooks.tries() {
			if a.Status == 500 {
				n[a.Event]++
			}
		}
		return n["limit.warning"] >= 2
	}
	if !waitFor(10*time.Second, failedTwice) {
		t.Fatalf("no retried attempt: %+v", e.hooks.tries())
	}
	if p, _, _, err := e.st.OutboxStats(context.Background()); err != nil || p != 2 {
		t.Fatalf("outbox pending %d (%v), want 2 while the receiver fails", p, err)
	}
	e.hooks.status.Store(0)
	obx := func(d map[string]any) bool { w, _ := d["window"].(map[string]any); return w["owner"] == "obx" }
	warn, reached := e.waitHooks("limit.warning", obx, 1), e.waitHooks("limit.reached", obx, 1)
	if len(warn) != 1 || len(reached) != 1 {
		t.Fatalf("delivered: warning %d, reached %d (want 1 each)", len(warn), len(reached))
	}
	ids := map[string]map[string]bool{}
	for _, a := range e.hooks.tries() {
		if ids[a.Event] == nil {
			ids[a.Event] = map[string]bool{}
		}
		ids[a.Event][a.Delivery] = true
	}
	if len(ids["limit.warning"]) != 1 || !ids["limit.warning"][warn[0].Delivery] || len(ids["limit.reached"]) != 1 {
		t.Fatalf("delivery ids across attempts: %v (want one per event)", ids)
	}
	if !waitFor(5*time.Second, func() bool { p, _, _, _ := e.st.OutboxStats(context.Background()); return p == 0 }) {
		t.Fatal("the outbox is not empty after the deliveries")
	}
	// The events of one charge go out in the core's order: the warning before the reached.
	if first := e.firstDelivered("limit.warning", "limit.reached"); first != "limit.warning" {
		t.Fatalf("limit.reached was delivered before limit.warning: %+v", e.hooks.tries())
	}
	t.Logf("PASS receiver answering 500: both limit events kept, retried with one delivery id each (%d attempts), delivered in order after it recovered, outbox empty", len(e.hooks.tries()))
}

// TestOutboxBacklog: 1,500 events wait behind 30,000 that another replica holds, so that a claim takes
// longer than a delivery. The delivered ones leave the outbox while the rest still waits (one that stays
// past its lease is sent again), a stop does not wait for the end of the backlog, and what it left is
// delivered afterwards, nothing twice.
func TestOutboxBacklog(t *testing.T) {
	const held, events = 30000, 1500
	ctx := context.Background()
	st, err := store.Open(testdb.URL(t))
	if err != nil {
		t.Fatal(err)
	}
	defer st.Close()
	now := time.Now().UnixMilli()
	add := func(name string, n int) {
		evs := make([]store.OutboxEvent, n)
		for i := range evs {
			id := fmt.Sprintf("%s%05d", name, i)
			evs[i] = store.OutboxEvent{ID: id, Group: id, Event: "usage.recorded", Body: "{}", SinceMs: now, NextMs: now}
		}
		if err := st.AddOutbox(ctx, evs); err != nil {
			t.Fatal(err)
		}
	}
	add("held", held)
	if evs, err := st.ClaimOutbox(ctx, "another replica", now, now+3600_000, held); err != nil || len(evs) != held {
		t.Fatalf("%d events held (%v), want %d", len(evs), err, held)
	}
	add("backlog", events)
	var mu sync.Mutex
	got, sent := map[string]int{}, 0
	recv := httptest.NewServer(http.HandlerFunc(func(_ http.ResponseWriter, r *http.Request) {
		time.Sleep(time.Duration(rand.IntN(4)) * time.Millisecond)
		mu.Lock()
		defer mu.Unlock()
		got[r.Header.Get("X-Provant-Delivery")]++
		sent++
	}))
	defer recv.Close()
	delivered := func() int { mu.Lock(); defer mu.Unlock(); return sent }
	waiting := func() int {
		n, _, _, err := st.OutboxStats(ctx)
		if err != nil {
			t.Fatal(err)
		}
		return int(n) - held
	}
	target := func() (string, string) { return recv.URL, "s" }

	o := gateway.NewOutbox(st, target)
	if !waitFor(60*time.Second, func() bool { return delivered() >= events/3 }) {
		t.Fatalf("%d of %d events delivered in a minute", delivered(), events)
	}
	if n, still := delivered(), waiting(); still > events-n+100 {
		t.Errorf("%d events delivered and %d of %d still in the outbox", n, still, events)
	}
	o.Close(10 * time.Second)
	left := waiting()
	if left == 0 {
		t.Error("the stop waited for the whole backlog")
	}
	if n := delivered(); left != events-n {
		t.Errorf("%d events delivered at the stop and %d left, want %d", n, left, events-n)
	}

	o = gateway.NewOutbox(st, target)
	defer o.Close(10 * time.Second)
	if !waitFor(60*time.Second, func() bool { return waiting() == 0 }) {
		t.Fatalf("%d events still wait a minute later", waiting())
	}
	mu.Lock()
	defer mu.Unlock()
	if len(got) != events || sent != events {
		t.Fatalf("%d events in %d deliveries, want %d once each", len(got), sent, events)
	}
	t.Logf("PASS a backlog of %d events: %d left at the stop, every event delivered once", events, left)
}

// outboxIdle waits (up to 15 s) until the outbox holds no pending event, so that every webhook
// produced so far has reached the sink (deliveries are asynchronous, and slower under -race).
func (e *env) outboxIdle() {
	for end := time.Now().Add(15 * time.Second); time.Now().Before(end); time.Sleep(50 * time.Millisecond) {
		if p, _, _, err := e.st.OutboxStats(context.Background()); err == nil && p == 0 {
			return
		}
	}
}

// hooksAll is every delivered event in arrival order.
func (e *env) hooksAll() []hookEvent {
	e.hooks.mu.Lock()
	defer e.hooks.mu.Unlock()
	return append([]hookEvent{}, e.hooks.events...)
}

// firstDelivered is whichever of the events was delivered first.
func (e *env) firstDelivered(names ...string) string {
	for _, ev := range e.hooksAll() {
		for _, n := range names {
			if ev.Event == n {
				return n
			}
		}
	}
	return ""
}

// TestOutboxDeadRetry: an event still failing after PROVANT_WEBHOOK_MAX_AGE_H is dead;
// list_dead_webhooks lists it (REST and MCP), the metric counts it, retry_dead_webhook is refused to
// a read-only token (403), answers 404 for an id that is not dead, and for the admin makes it
// pending again: it is delivered with the same delivery id, and the retry is an audit row.
func TestOutboxDeadRetry(t *testing.T) {
	e := setup(t)
	e.hooks.status.Store(500)
	if r := e.chat("ghost", "default", "hi", nil); r.Status != 403 {
		t.Fatalf("unknown user: %d %s", r.Status, r.Raw)
	}
	if !waitFor(10*time.Second, func() bool { return len(e.hooks.tries()) >= 1 }) {
		t.Fatal("the request.refused event was never attempted")
	}
	// As if it had been failing for 73 hours: the next failed attempt (1 s later) makes it dead.
	if _, err := e.st.DB.Exec(`UPDATE webhook_outbox SET since_ms = since_ms - 73*3600*1000`); err != nil {
		t.Fatal(err)
	}
	var dead []store.OutboxEvent
	if !waitFor(10*time.Second, func() bool { dead, _ = e.st.OutboxDead(context.Background(), 10); return len(dead) == 1 }) {
		t.Fatalf("no dead event: %+v", e.hooks.tries())
	}
	id := dead[0].ID
	r := e.mustAdmin("GET", "/v1/admin/webhooks/dead", nil, 200)
	data, _ := r.Body["data"].([]any)
	if len(data) != 1 {
		t.Fatalf("list_dead_webhooks: %s", r.Raw)
	}
	d0, _ := data[0].(map[string]any)
	if d0["id"] != id || d0["event"] != "request.refused" || d0["state"] != "dead" || d0["last_error"] != "status 500" || d0["attempts"].(float64) < 2 {
		t.Fatalf("dead event: %s", r.Raw)
	}
	if st, b := mcpCall(e, adminToken, `{"jsonrpc":"2.0","id":1,"method":"tools/call","params":{"name":"list_dead_webhooks","arguments":{}}}`); st != 200 || !strings.Contains(b, id) {
		t.Fatalf("MCP list_dead_webhooks: %d %s", st, b)
	}
	if !waitFor(8*time.Second, func() bool {
		return strings.Contains(e.admin("GET", "/metrics", nil).Raw, "provant_webhook_outbox_dead 1")
	}) {
		t.Fatal("provant_webhook_outbox_dead is not 1")
	}
	e.reconfigure(map[string]any{"admin_tokens": []any{
		map[string]any{"id": "ops-read", "scopes": []any{"read"}, "token": "read-token-abcdef"},
		map[string]any{"id": "ops", "scopes": []any{"read", "write"}, "token": adminToken},
	}})
	if r := e.as("read-token-abcdef", "POST", "/v1/admin/webhooks/dead/"+id+"/retry", nil); r.Status != 403 {
		t.Fatalf("read-only retry: %d %s", r.Status, r.Raw)
	}
	if r := e.as("read-token-abcdef", "GET", "/v1/admin/webhooks/dead", nil); r.Status != 200 {
		t.Fatalf("read-only list: %d %s", r.Status, r.Raw)
	}
	if r := e.admin("POST", "/v1/admin/webhooks/dead/nope/retry", nil); r.Status != 404 {
		t.Fatalf("retry of an unknown id: %d %s", r.Status, r.Raw)
	}
	e.hooks.status.Store(0)
	e.mustAdmin("POST", "/v1/admin/webhooks/dead/"+id+"/retry", nil, 200)
	if got := e.waitHooks("request.refused", nil, 1); len(got) != 1 || got[0].Delivery != id || got[0].Body["id"] != id {
		t.Fatalf("after the retry: %+v (want one delivery with id %s)", got, id)
	}
	found := false
	for _, a := range auditRows(t, e.st) {
		var before struct{ ID, State string }
		json.Unmarshal(a.Before, &before)
		if a.Operation == "retry_dead_webhook" && before.ID == id && before.State == "dead" {
			found = true
		}
	}
	if !found {
		t.Fatal("no audit row for retry_dead_webhook")
	}
	if !waitFor(8*time.Second, func() bool {
		m := e.admin("GET", "/metrics", nil).Raw
		return strings.Contains(m, "provant_webhook_outbox_dead 0") && strings.Contains(m, "provant_webhook_outbox_pending 0")
	}) {
		t.Fatal("the outbox gauges did not return to 0")
	}
	t.Logf("PASS dead event %s: listed (REST, MCP, metric), retry 403 read-only, 404 unknown, delivered again with its delivery id, audited", id)
}
