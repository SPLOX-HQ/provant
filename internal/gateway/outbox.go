package gateway

import (
	"context"
	"encoding/json"
	"errors"
	"io"
	"log/slog"
	"net"
	"net/http"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"
	"time"

	"github.com/SPLOX-HQ/provant/internal/envint"
	"github.com/SPLOX-HQ/provant/internal/metrics"
	"github.com/SPLOX-HQ/provant/internal/outbound"
	"github.com/SPLOX-HQ/provant/internal/store"
)

// Webhooks are delivered at least once from the outbox. The events of a charge are rows of
// webhook_outbox inserted in the charge's transaction (with its ledger row and its webhook_marks
// rows), a refusal's event is inserted on its own; nothing waits in memory. Each replica runs one
// Outbox: it leases due rows (at most outboxSlots at once), POSTs each with the row's id as
// X-Provant-Delivery, deletes the row on a 2xx answer, and otherwise schedules the next attempt with
// exponential backoff (1 s, 2 s, 4 s ... at most PROVANT_WEBHOOK_RETRY_MAX_S apart). The events of
// one charge go out one after another in the core's order (usage.recorded, then each window's
// warning before its reached); different charges' events in any order. A 3xx is never followed: it
// is a failed attempt like a 4xx, a 5xx, a timeout or a refused connection. An event still not
// delivered PROVANT_WEBHOOK_MAX_AGE_H hours after it was recorded is dead: kept, listed and retried
// by the admin ops list_dead_webhooks and retry_dead_webhook. A replica that dies with events leased
// leaves them to the next claim after the lease (outboxLease); a delivery that succeeded just before
// the death is sent again with the same delivery id, which receivers deduplicate by.

const (
	outboxSlots = 8
	outboxLease = 30 * time.Second
	outboxPoll  = 500 * time.Millisecond
	outboxStats = 5 * time.Second
)

// Outbox delivers the webhook events of the outbox table.
type Outbox struct {
	st         *store.Store
	target     func() (url, secret string)
	owner      string
	maxAge     time.Duration
	backoffMax time.Duration
	client     *http.Client
	slots      chan struct{}
	wake       chan struct{}
	quit       chan struct{}
	done       chan struct{}
	ctx        context.Context
	cancel     context.CancelFunc
	wg         sync.WaitGroup
	closeOnce  sync.Once
	lastErr    atomic.Int64
	// acks are the delivered events not yet removed: one DELETE for all of them (fewer writes).
	ackMu sync.Mutex
	acks  []string

	// Delivered and Failed count this replica's 2xx answers and failed attempts (tests).
	Delivered atomic.Int64
	Failed    atomic.Int64
}

// NewOutbox starts delivering the outbox of st to target, read at each attempt (a reload may
// change the URL or the secret; with no URL nothing is claimed).
func NewOutbox(st *store.Store, target func() (url, secret string)) *Outbox {
	o := &Outbox{st: st, target: target, owner: randomID()[4:],
		maxAge:     time.Duration(envint.Get("PROVANT_WEBHOOK_MAX_AGE_H", 72, 1)) * time.Hour,
		backoffMax: time.Duration(envint.Get("PROVANT_WEBHOOK_RETRY_MAX_S", 300, 1)) * time.Second,
		client:     outbound.Client(10 * time.Second),
		slots:      make(chan struct{}, outboxSlots), wake: make(chan struct{}, 1),
		quit: make(chan struct{}), done: make(chan struct{})}
	o.ctx, o.cancel = context.WithCancel(context.Background())
	go o.run()
	return o
}

// Wake makes the outbox look for due events now (after a commit that recorded some).
func (o *Outbox) Wake() {
	select {
	case o.wake <- struct{}{}:
	default:
	}
}

// Close stops claiming, waits up to d for the deliveries in flight, then cuts the ones left; every
// attempt's outcome is recorded before it returns. Undelivered events stay in the outbox.
func (o *Outbox) Close(d time.Duration) {
	o.closeOnce.Do(func() {
		close(o.quit)
		<-o.done
		idle := make(chan struct{})
		go func() { o.wg.Wait(); close(idle) }()
		select {
		case <-idle:
		case <-time.After(d):
			o.cancel()
			<-idle
		}
		o.cancel()
		o.flushAcks()
	})
}

func (o *Outbox) run() {
	defer close(o.done)
	poll := time.NewTicker(outboxPoll)
	defer poll.Stop()
	stats := time.NewTicker(outboxStats)
	defer stats.Stop()
	o.refresh()
	for {
		select { // a stop first: of several ready cases the select below takes any
		case <-o.quit:
			return
		default:
		}
		o.flushAcks()
		o.claim()
		select {
		case <-o.quit:
		case <-o.wake:
		case <-poll.C:
		case <-stats.C:
			o.refresh()
		}
	}
}

// claim leases due events into the free delivery slots and starts their deliveries. While deliveries
// run it waits for half the slots to be free: fewer, larger claims (each is a write). It claims once:
// the end of a delivery wakes run, which removes the delivered events before the next claim. A claim
// slower than the deliveries would otherwise keep them past their lease, to be sent again.
func (o *Outbox) claim() {
	free := cap(o.slots) - len(o.slots)
	if url, _ := o.target(); url == "" || free == 0 || (free < cap(o.slots)/2 && len(o.slots) > 0) {
		return
	}
	ctx, cancel := context.WithTimeout(o.ctx, 10*time.Second)
	defer cancel()
	now := time.Now()
	evs, err := o.st.ClaimOutbox(ctx, o.owner, now.UnixMilli(), now.Add(outboxLease).UnixMilli(), free)
	if err != nil {
		o.logErr("webhook outbox: claim", err)
		return
	}
	for _, ev := range evs {
		o.slots <- struct{}{}
		o.wg.Add(1)
		go o.deliver(ev)
	}
}

// flushAcks removes the delivered events from the outbox. Rows it cannot remove stay leased and
// are sent again after the lease, with the same delivery ids (at least once).
func (o *Outbox) flushAcks() {
	o.ackMu.Lock()
	ids := o.acks
	o.acks = nil
	o.ackMu.Unlock()
	if len(ids) == 0 {
		return
	}
	ctx, cancel := context.WithTimeout(context.Background(), 10*time.Second)
	defer cancel()
	if err := o.st.OutboxDelivered(ctx, ids...); err != nil {
		slog.Error("webhooks delivered but not removed from the outbox", "events", len(ids), "err", err)
	}
}

// refresh sets the outbox gauges (the same database-wide values on every replica).
func (o *Outbox) refresh() {
	ctx, cancel := context.WithTimeout(o.ctx, 5*time.Second)
	defer cancel()
	pending, oldest, dead, err := o.st.OutboxStats(ctx)
	if err != nil {
		o.logErr("webhook outbox: stats", err)
		return
	}
	age := 0.0
	if pending > 0 {
		age = max(0, float64(time.Now().UnixMilli()-oldest)/1000)
	}
	metrics.WebhookPending.Set(float64(pending))
	metrics.WebhookOldestAge.Set(age)
	metrics.WebhookDead.Set(float64(dead))
}

// logErr logs a database error of the outbox at most once a minute.
func (o *Outbox) logErr(msg string, err error) {
	now := time.Now().Unix()
	if last := o.lastErr.Load(); now-last >= 60 && o.lastErr.CompareAndSwap(last, now) {
		slog.Error(msg, "err", err)
	}
}

// backoff is the wait after the n-th failed attempt: 1 s doubled each time, at most limit.
func backoff(n int, limit time.Duration) time.Duration {
	d := time.Second
	for i := 1; i < n && d < limit; i++ {
		d *= 2
	}
	return min(d, limit)
}

func (o *Outbox) deliver(ev store.OutboxEvent) {
	defer func() {
		<-o.slots
		o.wg.Done()
		o.Wake()
	}()
	url, secret := o.target()
	status, reason := o.post(url, secret, ev)
	ctx, cancel := context.WithTimeout(context.Background(), 10*time.Second)
	defer cancel()
	if status >= 200 && status < 300 {
		metrics.WebhookAttempts.WithLabelValues("ok").Inc()
		metrics.Webhooks.WithLabelValues(ev.Event, "delivered").Inc()
		o.Delivered.Add(1)
		o.ackMu.Lock()
		o.acks = append(o.acks, ev.ID)
		o.ackMu.Unlock()
		return
	}
	metrics.WebhookAttempts.WithLabelValues("error").Inc()
	o.Failed.Add(1)
	now := time.Now()
	n := ev.Attempts + 1
	dead := now.Sub(time.UnixMilli(ev.SinceMs)) >= o.maxAge
	if err := o.st.OutboxFailed(ctx, ev.ID, o.owner, now.Add(backoff(n, o.backoffMax)).UnixMilli(), dead, reason); err != nil {
		slog.Error("webhook attempt not recorded", "event", ev.Event, "delivery", ev.ID, "err", err)
		return
	}
	if dead {
		metrics.Webhooks.WithLabelValues(ev.Event, "dead").Inc()
		slog.Error("webhook dead: not delivered within PROVANT_WEBHOOK_MAX_AGE_H", "event", ev.Event,
			"delivery", ev.ID, "attempts", n, "last_error", reason)
		return
	}
	slog.Debug("webhook attempt failed", "event", ev.Event, "delivery", ev.ID, "attempt", n, "reason", reason)
}

// post makes one attempt: the receiver's status (0: none), and the reason of a failed attempt in
// words that never carry the URL.
func (o *Outbox) post(url, secret string, ev store.OutboxEvent) (int, string) {
	if url == "" {
		return 0, "no webhooks.url"
	}
	ts := strconv.FormatInt(time.Now().Unix(), 10)
	req, err := http.NewRequestWithContext(o.ctx, "POST", url, strings.NewReader(ev.Body))
	if err != nil {
		return 0, "bad webhooks.url"
	}
	req.Header.Set("content-type", "application/json")
	req.Header.Set("X-Provant-Event", ev.Event)
	req.Header.Set("X-Provant-Delivery", ev.ID)
	req.Header.Set("X-Provant-Timestamp", ts)
	req.Header.Set("X-Provant-Signature", Sign(secret, ts, []byte(ev.Body)))
	resp, err := o.client.Do(req)
	if err != nil {
		var ne net.Error
		switch {
		case errors.Is(err, context.Canceled):
			return 0, "cut at stop"
		case errors.As(err, &ne) && ne.Timeout():
			return 0, "timeout"
		}
		return 0, "connection error"
	}
	io.Copy(io.Discard, io.LimitReader(resp.Body, 64<<10))
	resp.Body.Close()
	switch {
	case resp.StatusCode >= 200 && resp.StatusCode < 300:
		return resp.StatusCode, ""
	case outbound.IsRedirect(resp.StatusCode):
		return resp.StatusCode, "redirect " + strconv.Itoa(resp.StatusCode) + " (not followed)"
	}
	return resp.StatusCode, "status " + strconv.Itoa(resp.StatusCode)
}

// hookRows are the outbox rows of the webhooks a ledger_step returned, in its order: none when no
// URL is configured. Each gets its delivery id and its body now; they share a group, so they are
// delivered in that order.
func (s *Server) hookRows(ns *state, hs []webhook) []store.OutboxEvent {
	if len(hs) == 0 || ns.file.Webhooks.URL == "" {
		return nil
	}
	now := time.Now().UnixMilli()
	out := make([]store.OutboxEvent, 0, len(hs))
	group := ""
	for i, h := range hs {
		id := randomID()[4:]
		if i == 0 {
			group = id // the group is the first event's id
		}
		body, _ := json.Marshal(map[string]any{"id": id, "event": h.Type, "created_at": s.Now().Unix(), "data": h.Data})
		out = append(out, store.OutboxEvent{ID: id, Group: group, Event: h.Type, Body: string(body), SinceMs: now, NextMs: now})
	}
	return out
}

// ---------------------------------------------------------------- admin ops

// deadWebhooks lists the dead events (list_dead_webhooks).
func (s *Server) deadWebhooks(w http.ResponseWriter, r *http.Request) {
	limit := 100
	if v := r.URL.Query().Get("limit"); v != "" {
		n, err := strconv.Atoi(v)
		if err != nil || n < 1 || n > 1000 {
			jsonErr(w, 400, "invalid_request", "limit: an integer from 1 to 1000")
			return
		}
		limit = n
	}
	evs, err := s.Store.OutboxDead(r.Context(), limit)
	if err != nil {
		s.dbErr(w, err)
		return
	}
	data := make([]any, 0, len(evs))
	for _, e := range evs {
		data = append(data, deadView(e))
	}
	writeJSON(w, 200, map[string]any{"data": data})
}

func deadView(e store.OutboxEvent) map[string]any {
	return map[string]any{"id": e.ID, "event": e.Event, "state": e.State, "since": e.SinceMs / 1000,
		"attempts": e.Attempts, "last_error": e.LastError, "body": json.RawMessage(e.Body)}
}

// retryDeadWebhook makes a dead event pending again with the same delivery id
// (retry_dead_webhook).
func (s *Server) retryDeadWebhook(w http.ResponseWriter, r *http.Request) {
	id := r.PathValue("id")
	if err := s.Store.RetryOutbox(r.Context(), id, time.Now().UnixMilli()); err != nil {
		if errors.Is(err, store.ErrNotDead) {
			jsonErr(w, 404, "not_found", err.Error())
			return
		}
		s.dbErr(w, err)
		return
	}
	s.outbox.Wake()
	writeJSON(w, 200, map[string]any{"id": id, "state": "pending"})
}

// webhookSnapshot is an event's state before and after a retry, for the audit row.
func (s *Server) webhookSnapshot(r *http.Request) any {
	e, err := s.Store.OutboxGet(r.Context(), r.PathValue("id"))
	if err != nil || e == nil {
		return nil
	}
	return map[string]any{"id": e.ID, "event": e.Event, "state": e.State, "attempts": e.Attempts}
}
