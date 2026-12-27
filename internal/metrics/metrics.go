// Package metrics is provant's Prometheus registry: every family the gateway exports, in one
// place (docs/OPERATIONS.md lists them, deploy/ dashboards and alerts read them). Labels are only
// ever names from the configuration (routes, deployments, commands, reasons) or fixed words:
// never a user id, a key, a token or anything a client sent that the config does not name.
package metrics

import (
	"database/sql"
	"net/http"
	"sync"
	"time"

	"github.com/prometheus/client_golang/prometheus"
	"github.com/prometheus/client_golang/prometheus/collectors"
	"github.com/prometheus/client_golang/prometheus/promhttp"
)

// Registry holds every family below plus the Go runtime and process collectors.
var Registry = prometheus.NewRegistry()

// Latency buckets: 1 ms .. 60 s.
var latencyBuckets = []float64{.001, .0025, .005, .01, .025, .05, .1, .25, .5, 1, 2.5, 5, 10, 30, 60}

// Core calls are fast: 10 us .. 1 s.
var coreBuckets = []float64{.00001, .000025, .00005, .0001, .00025, .0005, .001, .0025, .005, .01, .025, .05, .1, .25, 1}

var (
	// Requests is one count per answered request of /v1/chat/completions, /v1/responses and
	// /v1/embeddings: the route (a config route name, else "other"), the deployment that answered
	// ("" when none did) and the HTTP status.
	Requests = prometheus.NewCounterVec(prometheus.CounterOpts{Name: "provant_requests_total",
		Help: "Chat completions, Responses and embeddings requests answered, by route, deployment and HTTP status."}, []string{"route", "deployment", "status"})
	// Overhead is the gateway's own time of a request: total minus the time spent waiting on
	// upstreams (provider attempts and classifier calls).
	Overhead = prometheus.NewHistogramVec(prometheus.HistogramOpts{Name: "provant_gateway_overhead_seconds",
		Help: "Gateway time of a request (total minus upstream time).", Buckets: latencyBuckets}, []string{"stream"})
	// Upstream is the time of one provider attempt: until the whole answer was read (non-stream) or
	// until the stream ended (stream).
	Upstream = prometheus.NewHistogramVec(prometheus.HistogramOpts{Name: "provant_upstream_latency_seconds",
		Help: "Provider attempt latency, by deployment, kind (stream|nonstream) and outcome (ok|error).", Buckets: latencyBuckets},
		[]string{"deployment", "kind", "outcome"})
	// UpstreamErrors counts failed provider attempts by deployment and error class.
	UpstreamErrors = prometheus.NewCounterVec(prometheus.CounterOpts{Name: "provant_upstream_errors_total",
		Help: "Failed provider attempts, by deployment and error class."}, []string{"deployment", "class"})
	StreamsActive = prometheus.NewGauge(prometheus.GaugeOpts{Name: "provant_streams_active",
		Help: "Streams being answered now."})
	Streams = prometheus.NewCounterVec(prometheus.CounterOpts{Name: "provant_streams_total",
		Help: "Streams started, by end (clean|cut|too_large|failed|refused); too_large: cut by PROVANT_MAX_STREAM_CONTENT_MB."}, []string{"end"})
	// CoreCalls is the latency of one core call, by command (admit_h, charge_h, ledger_step_h,
	// load, stream_step, ...).
	CoreCalls = prometheus.NewHistogramVec(prometheus.HistogramOpts{Name: "provant_core_call_seconds",
		Help: "Core call latency, by command.", Buckets: coreBuckets}, []string{"command"})
	CoreErrors = prometheus.NewCounterVec(prometheus.CounterOpts{Name: "provant_core_call_errors_total",
		Help: "Core calls that failed, by command."}, []string{"command"})
	// Refusals counts admit refusals by the core's reason code (limit_reached, unknown_user, ...)
	// and the gateway's own (too_many_streams).
	Refusals = prometheus.NewCounterVec(prometheus.CounterOpts{Name: "provant_admit_refusals_total",
		Help: "Requests refused before any upstream call, by reason."}, []string{"reason"})
	LedgerTx = prometheus.NewHistogramVec(prometheus.HistogramOpts{Name: "provant_ledger_tx_seconds",
		Help: "Ledger transaction duration (lock, read, compute, write), by event and result.", Buckets: latencyBuckets},
		[]string{"event", "result"})
	LedgerBatchSize = prometheus.NewHistogram(prometheus.HistogramOpts{Name: "provant_ledger_batch_events",
		Help: "Charge events per group-committed ledger transaction (Postgres).", Buckets: []float64{1, 2, 4, 8, 16, 32, 64}})
	// Export is one count per ledger event a billing exporter handled: exported (the provider
	// accepted it), skipped (not sendable: no customer mapping, a value not a whole number, refused
	// by the provider; listed by the exporter status op) or failed (a delivery attempt that will be
	// retried).
	Export = prometheus.NewCounterVec(prometheus.CounterOpts{Name: "provant_export_events_total",
		Help: "Ledger events handled by a billing exporter, by exporter and result (exported, skipped, failed)."}, []string{"exporter", "result"})
	// ExportLag is how many ledger sequence numbers an exporter's cursor is behind the committed ledger.
	ExportLag = prometheus.NewGaugeVec(prometheus.GaugeOpts{Name: "provant_export_lag_events",
		Help: "Ledger sequence numbers between an exporter's cursor and the committed ledger."}, []string{"exporter"})
	// ExportLeaseLost counts runs that stopped because another replica held the lease at a renewal.
	ExportLeaseLost = prometheus.NewCounterVec(prometheus.CounterOpts{Name: "provant_export_lease_lost_total",
		Help: "Exporter runs that stopped because another replica took the lease (a run longer than the lease without a renewal)."}, []string{"exporter"})
	// ExportLastSuccess is the unix time of an exporter's last cursor commit.
	ExportLastSuccess = prometheus.NewGaugeVec(prometheus.GaugeOpts{Name: "provant_export_last_success_timestamp_seconds",
		Help: "Unix time of an exporter's last successful cursor commit."}, []string{"exporter"})
	LedgerConflicts = prometheus.NewCounter(prometheus.CounterOpts{Name: "provant_ledger_tx_conflicts_total",
		Help: "Ledger transactions retried after a deadlock, serialization failure or busy database."})
	// The outbox gauges are database-wide: every replica reports the same values.
	WebhookPending = prometheus.NewGauge(prometheus.GaugeOpts{Name: "provant_webhook_outbox_pending",
		Help: "Webhook events in the outbox not yet delivered (database-wide)."})
	WebhookOldestAge = prometheus.NewGauge(prometheus.GaugeOpts{Name: "provant_webhook_outbox_oldest_age_seconds",
		Help: "Age of the oldest pending webhook event in the outbox (0: none pending)."})
	WebhookDead = prometheus.NewGauge(prometheus.GaugeOpts{Name: "provant_webhook_outbox_dead",
		Help: "Webhook events given up after PROVANT_WEBHOOK_MAX_AGE_H (database-wide; retry_dead_webhook)."})
	PlanUnknownUsers = prometheus.NewGauge(prometheus.GaugeOpts{Name: "provant_plan_unknown_users",
		Help: "Users in the database on a plan this replica's configuration lacks: refused with 403 plan_unknown."})
	BillingRevRefused = prometheus.NewGauge(prometheus.GaugeOpts{Name: "provant_billing_revision_refused",
		Help: "1 while the database's latest users and accounts are refused (the previous ones stay in use), else 0."})
	Webhooks = prometheus.NewCounterVec(prometheus.CounterOpts{Name: "provant_webhook_deliveries_total",
		Help: "Webhook events by event type and result (delivered|dead), by this replica."}, []string{"event", "result"})
	WebhookAttempts = prometheus.NewCounterVec(prometheus.CounterOpts{Name: "provant_webhook_attempts_total",
		Help: "Webhook POST attempts by result (ok|error)."}, []string{"result"})
	HandleLoads = prometheus.NewCounterVec(prometheus.CounterOpts{Name: "provant_handle_loads_total",
		Help: "Configurations loaded into the core, by cause (start|reload|admin|refresh), and refused loads (result=refused)."},
		[]string{"cause", "result"})
	HandlesLive = prometheus.NewGauge(prometheus.GaugeOpts{Name: "provant_handles_live",
		Help: "Configurations loaded into the core and not yet unloaded."})
	HandleUnloads = prometheus.NewCounter(prometheus.CounterOpts{Name: "provant_handle_unloads_total",
		Help: "Configurations unloaded from the core."})
	Reloads = prometheus.NewCounterVec(prometheus.CounterOpts{Name: "provant_config_reloads_total",
		Help: "Config reloads (SIGHUP or POST /v1/admin/reload), by result (ok|refused)."}, []string{"result"})
	AdminRequests = prometheus.NewCounterVec(prometheus.CounterOpts{Name: "provant_admin_requests_total",
		Help: "Admin API calls, by operation and HTTP status."}, []string{"op", "status"})
	AuthFailures = prometheus.NewCounterVec(prometheus.CounterOpts{Name: "provant_auth_failures_total",
		Help: "Failed authentications, by surface (admin|metrics|mcp|client|virtual_key)."}, []string{"surface"})
	RateLimited = prometheus.NewCounterVec(prometheus.CounterOpts{Name: "provant_rate_limited_total",
		Help: "Requests refused by the gateway's own limits, by limit (admin_rate|auth_failures|streams_user|streams_global|body|headers)."},
		[]string{"limit"})
	BuildInfo = prometheus.NewGaugeVec(prometheus.GaugeOpts{Name: "provant_build_info",
		Help: "Always 1; the labels are the core mode (lib|exec) and the database (sqlite|postgres)."}, []string{"core", "storage"})
)

// Unbilled counts answers whose content reached the client and that were not charged, by
// reason: charge_failed (the charge did not commit: a stream then ends with the charge_failed
// error event instead of its terminal event) and charge_refused (the core refused the charge).
// A charge by estimate is a charge: it is never counted here.
var Unbilled = prometheus.NewCounterVec(prometheus.CounterOpts{Name: "provant_unbilled_total",
	Help: "Answers whose content reached the client and that were not charged, by reason (charge_failed, charge_refused)."}, []string{"reason"})

// EstimatedCharges counts committed charges with a part the core estimated because the provider
// did not report it, once per estimated part (input, output).
var EstimatedCharges = prometheus.NewCounterVec(prometheus.CounterOpts{Name: "provant_estimated_charges_total",
	Help: "Committed charges with an estimated part (the provider did not report it), by part (input, output)."}, []string{"part"})

// coreSlots is what the core's slots report (lib mode; SetCoreSlots): their number and the bytes
// of their stacks given back after deep calls. Zeros in exec mode.
var coreSlots struct {
	sync.Mutex
	stats func() (slots int, releasedBytes uint64)
}

// SetCoreSlots is called by the core when its slots are reserved.
func SetCoreSlots(stats func() (slots int, releasedBytes uint64)) {
	coreSlots.Lock()
	coreSlots.stats = stats
	coreSlots.Unlock()
}

func coreSlotStats() (int, uint64) {
	coreSlots.Lock()
	f := coreSlots.stats
	coreSlots.Unlock()
	if f == nil {
		return 0, 0
	}
	return f()
}

var (
	// CoreSlots is the number of core slots (lib mode): every call into the core runs on the
	// calling thread on the stack of one.
	CoreSlots = prometheus.NewGaugeFunc(prometheus.GaugeOpts{Name: "provant_core_slots",
		Help: "Core slots (lib mode): how many core calls can run at once (PROVANT_CORE_CONCURRENCY)."},
		func() float64 { n, _ := coreSlotStats(); return float64(n) })
	// CoreStackReleased is the bytes of slots' stacks given back to the kernel after calls that
	// used more than 16 MiB of stack.
	CoreStackReleased = prometheus.NewCounterFunc(prometheus.CounterOpts{Name: "provant_core_stack_released_bytes_total",
		Help: "Bytes of the core slots' stack memory given back to the system after calls that used more than 16 MiB of it."},
		func() float64 { _, b := coreSlotStats(); return float64(b) })
)

func init() {
	Registry.MustRegister(collectors.NewGoCollector(), collectors.NewProcessCollector(collectors.ProcessCollectorOpts{}),
		CoreSlots, CoreStackReleased, Unbilled, EstimatedCharges,
		Requests, Overhead, Upstream, UpstreamErrors, StreamsActive, Streams, CoreCalls, CoreErrors, Refusals,
		LedgerTx, LedgerBatchSize, LedgerConflicts, WebhookPending, WebhookOldestAge, WebhookDead, PlanUnknownUsers, BillingRevRefused, Webhooks, WebhookAttempts, HandleLoads, HandlesLive, HandleUnloads,
		Reloads, AdminRequests, AuthFailures, RateLimited, BuildInfo, Export, ExportLag, ExportLastSuccess, ExportLeaseLost)
	// Every family is in the first scrape, before any traffic (dashboards and alerts see zeros).
	for _, ev := range []string{"limit.warning", "limit.reached", "balance.low", "request.refused", "usage.recorded"} {
		for _, r := range []string{"delivered", "dead"} {
			Webhooks.WithLabelValues(ev, r)
		}
	}
	for _, r := range []string{"ok", "error"} {
		WebhookAttempts.WithLabelValues(r)
	}
	for _, r := range []string{"charge_failed", "charge_refused"} {
		Unbilled.WithLabelValues(r)
	}
	for _, p := range []string{"input", "output"} {
		EstimatedCharges.WithLabelValues(p)
	}
	for _, x := range []string{"stripe", "metronome"} {
		for _, r := range []string{"exported", "skipped", "failed"} {
			Export.WithLabelValues(x, r)
		}
	}
	for _, r := range []string{"ok", "refused"} {
		Reloads.WithLabelValues(r)
	}
	for _, e := range []string{"clean", "cut", "too_large", "failed", "refused"} {
		Streams.WithLabelValues(e)
	}
	for _, sf := range []string{"admin", "metrics", "mcp", "client", "virtual_key"} {
		AuthFailures.WithLabelValues(sf)
	}
	for _, l := range []string{"admin_rate", "auth_failures", "streams_user", "streams_global", "body"} {
		RateLimited.WithLabelValues(l)
	}
}

// RegisterDB exports the database pool's stats (go_sql_* with db_name="provant"): open, in use,
// idle connections, waits and their duration.
func RegisterDB(db *sql.DB) {
	Registry.Register(collectors.NewDBStatsCollector(db, "provant"))
}

// Handler serves the registry in the Prometheus text format.
func Handler() http.Handler {
	return promhttp.HandlerFor(Registry, promhttp.HandlerOpts{})
}

// Since observes the seconds since t0 on h.
func Since(h prometheus.Observer, t0 time.Time) { h.Observe(time.Since(t0).Seconds()) }

// Events counts n events on a counter, one Inc each (event counts, never amounts).
func Events(c prometheus.Counter, n int) {
	for i := 0; i < n; i++ {
		c.Inc()
	}
}
