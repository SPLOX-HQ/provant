package gateway

import (
	"bytes"
	"context"
	"crypto/rand"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"log/slog"
	"net/http"
	"net/url"
	"os"
	"sort"
	"strconv"
	"strings"
	"sync"
	"time"

	"github.com/SPLOX-HQ/provant/internal/envint"
	"github.com/SPLOX-HQ/provant/internal/metrics"
	"github.com/SPLOX-HQ/provant/internal/outbound"
	"github.com/SPLOX-HQ/provant/internal/store"
)

// Billing export (docs/EXPORT.md). The ledger is read in seq order (store/export.go); an event is
// a ledger row with its amounts as the ledger stores them: the core's strings, verbatim. The
// exporters (Stripe Billing Meters, Metronome) send pages of events and then commit a durable
// cursor per exporter: at least once, the provider deduplicating by the ledger event id (Stripe's
// identifier, Metronome's transaction_id), so a crash between a send and its cursor commit sends
// the page again and counts nothing twice. A value an exporter sends is a whole number taken from
// an integer ledger field (tokens, requests) or from the core's meter_value (a cost in cents, a
// charge in credits: the whole part of the exact amount plus the customer's carry, the remainder
// carried to the customer's next event on that meter and committed with the cursor). An event
// whose value is 0 is carried, not sent; an event whose user has no customer mapping is skipped
// (recorded with its reason, never counted as sent).

const exportPageMax = 1000

// parseCursor reads an export cursor: "" (the start) or a non-negative decimal seq.
func parseCursor(s string) (int64, bool) {
	if s == "" {
		return 0, true
	}
	n, err := strconv.ParseInt(s, 10, 64)
	if err != nil || n < 0 || strconv.FormatInt(n, 10) != s {
		return 0, false
	}
	return n, true
}

// usageExport answers GET /v1/admin/usage/export?since=<cursor>&limit=<n>: the committed ledger
// events after the cursor, in seq order, and the cursor to continue from.
func (s *Server) usageExport(w http.ResponseWriter, r *http.Request) {
	q := r.URL.Query()
	since, ok := parseCursor(q.Get("since"))
	if !ok {
		jsonErr(w, 400, "invalid_request", "since: a cursor from a previous page (a non-negative integer), or empty for the start")
		return
	}
	limit := 100
	if v := q.Get("limit"); v != "" {
		n, err := strconv.Atoi(v)
		if err != nil || n < 1 || n > exportPageMax {
			jsonErr(w, 400, "invalid_request", fmt.Sprintf("limit: 1 to %d", exportPageMax))
			return
		}
		limit = n
	}
	ctx := r.Context()
	h, err := s.Store.ExportHorizon(ctx)
	if err != nil {
		s.dbErr(w, err)
		return
	}
	evs, err := s.Store.ExportPage(ctx, since, h, limit)
	if err != nil {
		s.dbErr(w, err)
		return
	}
	next := since
	if len(evs) > 0 {
		next = evs[len(evs)-1].Seq
	}
	writeJSON(w, 200, map[string]any{"object": "list", "data": evs, "next_cursor": strconv.FormatInt(next, 10),
		"has_more": len(evs) == limit})
}

// ---------------------------------------------------------------- customer mapping (admin)

var exporterNames = []string{"stripe", "metronome"}

func (s *Server) getBillingCustomers(w http.ResponseWriter, r *http.Request) {
	m, err := s.Store.Customers(r.Context(), r.PathValue("id"))
	if err != nil {
		s.dbErr(w, err)
		return
	}
	writeJSON(w, 200, map[string]any{"user": r.PathValue("id"), "customers": m})
}

// putBillingCustomers sets a user's customer ids: {"stripe": "cus_…", "metronome": "…"}; an
// exporter left out keeps its mapping, null or "" removes it.
func (s *Server) putBillingCustomers(w http.ResponseWriter, r *http.Request) {
	body, err := readBody(r)
	if err != nil {
		jsonErr(w, 400, "invalid_request", err.Error())
		return
	}
	user := r.PathValue("id")
	if strings.HasPrefix(user, keyUserPrefix) {
		jsonErr(w, 400, "invalid_request", "not a user id")
		return
	}
	for k, v := range body {
		known := false
		for _, n := range exporterNames {
			known = known || n == k
		}
		c, isStr := v.(string)
		if !known || (v != nil && !isStr) || len(c) > 255 {
			jsonErr(w, 400, "invalid_request", "body: {\"stripe\": customer id, \"metronome\": customer id} (strings or null)")
			return
		}
	}
	for k, v := range body {
		c, _ := v.(string)
		if err := s.Store.SetCustomer(r.Context(), user, k, c); err != nil {
			s.dbErr(w, err)
			return
		}
	}
	s.getBillingCustomers(w, r)
}

// ---------------------------------------------------------------- exporters

// ExportConfig is one billing exporter.
type ExportConfig struct {
	Name     string // "stripe" | "metronome"
	URL      string // the API base (default the provider's; tests point it at a mock)
	Key      string // the API secret: sent as a bearer token, never logged, shown or stored
	Meter    string // stripe: the meter's event_name
	Value    string // stripe: tokens | requests | cost_cents | credits
	Event    string // metronome: event_type
	Batch    int    // events per page (default 100; Metronome: per ingest call)
	Interval time.Duration
	Backoff  time.Duration // the first retry's wait (doubles, up to MaxBackoff)
	// MaxBackoff caps one wait between retries.
	MaxBackoff time.Duration
	// Retries is how many times a call is retried in one run before the run stops.
	Retries int
	// Concurrency is how many Stripe calls are in flight at once (default 16,
	// PROVANT_EXPORT_STRIPE_CONCURRENCY).
	Concurrency int
	// AfterSend, when set (tests), runs before each cursor commit, after its events were
	// delivered (Stripe: later events may be in flight too); an error stops the run there, as a
	// crash would, once the calls already in flight have ended, so that the receiver holds
	// everything the crashed run sent when the run returns.
	AfterSend func() error
}

// ExportersFromEnv reads the exporters the environment turns on (off unless their key is set):
// PROVANT_EXPORT_STRIPE_KEY (+ _METER, _VALUE, _URL, _CONCURRENCY), PROVANT_EXPORT_METRONOME_KEY (+
// _EVENT_TYPE, _URL), PROVANT_EXPORT_INTERVAL_SECONDS, PROVANT_EXPORT_BATCH. A key may be given
// as a file (PROVANT_EXPORT_STRIPE_KEY_FILE, PROVANT_EXPORT_METRONOME_KEY_FILE).
func ExportersFromEnv() ([]ExportConfig, error) {
	interval := time.Duration(envint.Get("PROVANT_EXPORT_INTERVAL_SECONDS", 10, 1)) * time.Second
	batch := envint.Get("PROVANT_EXPORT_BATCH", 100, 1)
	var out []ExportConfig
	key := func(name string) (string, error) {
		if v := os.Getenv(name); v != "" {
			return v, nil
		}
		if p := os.Getenv(name + "_FILE"); p != "" {
			return readSecretFile(p)
		}
		return "", nil
	}
	sk, err := key("PROVANT_EXPORT_STRIPE_KEY")
	if err != nil {
		return nil, fmt.Errorf("PROVANT_EXPORT_STRIPE_KEY_FILE: %w", errors.Unwrap(err))
	}
	if sk != "" {
		c := ExportConfig{Name: "stripe", URL: envOr("PROVANT_EXPORT_STRIPE_URL", "https://api.stripe.com"), Key: sk,
			Meter: os.Getenv("PROVANT_EXPORT_STRIPE_METER"), Value: envOr("PROVANT_EXPORT_STRIPE_VALUE", "tokens"),
			Batch: batch, Interval: interval, Concurrency: envint.Get("PROVANT_EXPORT_STRIPE_CONCURRENCY", 16, 1)}
		if c.Meter == "" {
			return nil, errors.New("PROVANT_EXPORT_STRIPE_METER (the meter's event_name) is required with PROVANT_EXPORT_STRIPE_KEY")
		}
		switch c.Value {
		case "tokens", "requests", "cost_cents", "credits":
		default:
			return nil, errors.New("PROVANT_EXPORT_STRIPE_VALUE: tokens, requests, cost_cents or credits")
		}
		out = append(out, c)
	}
	mk, err := key("PROVANT_EXPORT_METRONOME_KEY")
	if err != nil {
		return nil, fmt.Errorf("PROVANT_EXPORT_METRONOME_KEY_FILE: %w", errors.Unwrap(err))
	}
	if mk != "" {
		out = append(out, ExportConfig{Name: "metronome", URL: envOr("PROVANT_EXPORT_METRONOME_URL", "https://api.metronome.com"),
			Key: mk, Event: envOr("PROVANT_EXPORT_METRONOME_EVENT_TYPE", "provant_usage"), Batch: min(batch, 100), Interval: interval})
	}
	return out, nil
}

func envOr(name, def string) string {
	if v := os.Getenv(name); v != "" {
		return v
	}
	return def
}

// Exporter delivers the ledger to one billing system.
type Exporter struct {
	cfg    ExportConfig
	s      *Server
	client *http.Client
	owner  string // this process, for the lease

	mu      sync.Mutex
	stop    chan struct{}
	done    chan struct{}
	running bool
}

// AddExporter makes an exporter of the server (Start runs it in the background).
func (s *Server) AddExporter(cfg ExportConfig) (*Exporter, error) {
	if ns := s.state(); ns != nil && ns.wallet != nil {
		return nil, errors.New("external settlement cannot be combined with a second billing exporter")
	}
	switch cfg.Name {
	case "stripe":
		if cfg.Meter == "" {
			return nil, errors.New("stripe exporter: a meter event_name is required")
		}
	case "metronome":
		if cfg.Event == "" {
			cfg.Event = "provant_usage"
		}
		cfg.Batch = min(max(cfg.Batch, 1), 100)
	default:
		return nil, fmt.Errorf("unknown exporter %q (stripe, metronome)", cfg.Name)
	}
	if cfg.Batch <= 0 {
		cfg.Batch = 100
	}
	if cfg.Interval <= 0 {
		cfg.Interval = 10 * time.Second
	}
	if cfg.Backoff <= 0 {
		cfg.Backoff = 500 * time.Millisecond
	}
	if cfg.MaxBackoff <= 0 {
		cfg.MaxBackoff = 60 * time.Second
	}
	if cfg.Retries <= 0 {
		cfg.Retries = 6
	}
	if cfg.Concurrency <= 0 {
		cfg.Concurrency = 16
	}
	var b [6]byte
	rand.Read(b[:])
	host, _ := os.Hostname()
	client := outbound.Client(30 * time.Second)
	tr := http.DefaultTransport.(*http.Transport).Clone()
	tr.MaxIdleConnsPerHost = max(cfg.Concurrency, 2) // keep a connection per call in flight
	client.Transport = tr
	x := &Exporter{cfg: cfg, s: s, client: client, owner: host + "/" + hex.EncodeToString(b[:])}
	s.expMu.Lock()
	if s.exporters == nil {
		s.exporters = map[string]*Exporter{}
	}
	s.exporters[cfg.Name] = x
	s.expMu.Unlock()
	return x, nil
}

// Start runs the exporter every Interval until Stop.
func (x *Exporter) Start() {
	x.mu.Lock()
	defer x.mu.Unlock()
	if x.running {
		return
	}
	x.running = true
	x.stop, x.done = make(chan struct{}), make(chan struct{})
	go x.loop(x.stop, x.done)
}

// Stop ends the background run and waits for it.
func (x *Exporter) Stop() {
	x.mu.Lock()
	if !x.running {
		x.mu.Unlock()
		return
	}
	x.running = false
	close(x.stop)
	done := x.done
	x.mu.Unlock()
	<-done
}

func (x *Exporter) loop(stop, done chan struct{}) {
	defer close(done)
	ctx, cancel := context.WithCancel(context.Background())
	defer cancel()
	go func() {
		<-stop
		cancel()
	}()
	wait := time.Duration(0)
	for {
		select {
		case <-stop:
			return
		case <-time.After(wait):
		}
		if err := x.RunOnce(ctx); err != nil && ctx.Err() == nil {
			slog.Warn("billing export run failed", "exporter", x.cfg.Name, "err", err)
		}
		wait = x.cfg.Interval
	}
}

// RunOnce delivers every committed ledger event after the cursor and returns at the end of the
// ledger, at the first event whose delivery still fails after the retries (the cursor stays
// before it), or when another replica took the lease. Stripe: up to cfg.Concurrency calls at once
// (stream). Metronome: a page per ingest call, the cursor committed after each page. The lease is
// renewed after each commit; a renewal that finds it taken stops the run without sending more.
func (x *Exporter) RunOnce(ctx context.Context) error {
	st := x.s.Store
	name := x.cfg.Name
	now := x.s.Now().Unix()
	lease := int64(3*x.cfg.Interval/time.Second) + 60
	ok, err := st.TakeLease(ctx, name, x.owner, now, now+lease)
	if err != nil || !ok {
		return err // another replica exports now
	}
	if x.cfg.AfterSend == nil {
		// A run that ends (well or not) frees the lease; a process that dies keeps it until its
		// time, and the next replica then resumes from the cursor. (The test hook simulates that.)
		defer func() {
			if err := st.ReleaseLease(context.WithoutCancel(ctx), name, x.owner); err != nil {
				slog.Warn("export lease not released", "exporter", name, "err", err)
			}
		}()
	}
	h, err := st.ExportHorizon(ctx)
	if err != nil {
		return err
	}
	if name == "stripe" {
		return x.stream(ctx, h, lease)
	}
	for {
		cur, err := st.Cursor(ctx, name)
		if err != nil {
			return err
		}
		metrics.ExportLag.WithLabelValues(name).Set(float64(max(h-cur.Cursor, 0)))
		evs, err := st.ExportPage(ctx, cur.Cursor, h, x.cfg.Batch)
		if err != nil || len(evs) == 0 {
			return err
		}
		items, err := x.prepItems(ctx, evs, map[string]string{}, nil)
		if err != nil {
			return err
		}
		var sendable []outEvent
		for _, it := range items {
			if it.out != nil {
				sendable = append(sendable, *it.out)
			}
		}
		if len(sendable) > 0 {
			refused, err := x.sendRetry(ctx, sendable)
			if err != nil {
				metrics.Events(metrics.Export.WithLabelValues(name, "failed"), len(sendable))
				x.failed(ctx, err)
				return err
			}
			for _, it := range items {
				if it.out != nil {
					if refused != "" {
						it.skip = &store.ExportSkip{EventID: it.ev.ID, Seq: it.ev.Seq, Reason: "refused: " + refused}
					} else {
						it.sent = true
					}
				}
			}
		}
		if x.cfg.AfterSend != nil {
			if err := x.cfg.AfterSend(); err != nil {
				return err
			}
		}
		if _, err := x.commit(context.WithoutCancel(ctx), cur.Cursor, h, items); err != nil {
			if errors.Is(err, store.ErrCursorMoved) {
				continue // a reset or another replica moved it: read it again
			}
			return err
		}
		if !x.renew(ctx, lease) {
			return nil
		}
	}
}

// failed records a delivery that still failed after its retries (the cursor does not move).
func (x *Exporter) failed(ctx context.Context, err error) {
	if e := x.s.Store.CursorFailed(context.WithoutCancel(ctx), x.cfg.Name, err.Error(), x.s.Now().Unix()); e != nil {
		slog.Warn("export status not recorded", "exporter", x.cfg.Name, "err", e)
	}
}

// renew extends this run's lease after a commit: false when it is not this run's any more (another
// replica took it after it ran out) or cannot be confirmed; the run then stops without sending
// more.
func (x *Exporter) renew(ctx context.Context, lease int64) bool {
	ok, err := x.s.Store.RenewLease(context.WithoutCancel(ctx), x.cfg.Name, x.owner, x.s.Now().Unix()+lease)
	switch {
	case err != nil:
		slog.Warn("export lease not renewed: this run stops", "exporter", x.cfg.Name, "err", err)
	case !ok:
		metrics.ExportLeaseLost.WithLabelValues(x.cfg.Name).Inc()
		slog.Warn("export lease taken by another replica: this run stops", "exporter", x.cfg.Name)
	}
	return err == nil && ok
}

// commit moves the cursor from `from` over items (the done events at the start of what was read,
// in ledger order), with their skips and, per customer, the carry after its last one of them.
func (x *Exporter) commit(ctx context.Context, from, h int64, items []*sItem) (int64, error) {
	name := x.cfg.Name
	to := items[len(items)-1].ev.Seq
	var skips []store.ExportSkip
	var exported int64
	last := map[string]store.ExportCarry{}
	for _, it := range items {
		if it.skip != nil {
			skips = append(skips, *it.skip)
		}
		if it.sent {
			exported++
		}
		if it.carry != nil {
			last[it.carry.Customer] = *it.carry
		}
	}
	carries := make([]store.ExportCarry, 0, len(last))
	for _, c := range last {
		carries = append(carries, c)
	}
	sort.Slice(carries, func(i, j int) bool { return carries[i].Customer < carries[j].Customer })
	if err := x.s.Store.AdvanceCursor(ctx, name, from, to, exported, skips, carries, x.s.Now().Unix()); err != nil {
		return from, err
	}
	metrics.Events(metrics.Export.WithLabelValues(name, "exported"), int(exported))
	metrics.Events(metrics.Export.WithLabelValues(name, "skipped"), len(skips))
	metrics.ExportLastSuccess.WithLabelValues(name).Set(float64(x.s.Now().Unix()))
	metrics.ExportLag.WithLabelValues(name).Set(float64(max(h-to, 0)))
	return to, nil
}

// sItem is one ledger event of a run, in ledger order.
type sItem struct {
	ev    store.ExportEvent
	out   *outEvent          // what is sent for it (nil: nothing: skipped or carried)
	skip  *store.ExportSkip  // why it is not delivered: no customer, unit, refused by the provider
	carry *store.ExportCarry // the customer's carry after it (nil: unchanged)
	done  bool               // nothing is left to do for it
	sent  bool               // the provider acknowledged it (2xx)
}

// stream sends the ledger after the cursor to Stripe with up to cfg.Concurrency calls in flight.
// Every event's meter value and carry are the core's, computed in ledger order per customer from
// the committed carries before the event is sent (prepItems). The cursor, with the skips and the
// carries of the events before it, moves only over the contiguous run of done events at the
// start of what was read (acknowledged, refused for good, skipped or carried): a commit every
// page and at the end, and the lease renewed after each commit and every third of the lease. A
// send that still fails after its retries stops the run: nothing more is sent, the cursor stays
// before the failed event, and the events after it that were acknowledged are sent again by the
// next run with the same identifiers and values (Stripe deduplicates them). A renewal that finds
// the lease taken stops the run the same way, without another commit.
func (x *Exporter) stream(ctx context.Context, h, lease int64) error {
	st, name, batch, conc := x.s.Store, x.cfg.Name, x.cfg.Batch, x.cfg.Concurrency
	bg := context.WithoutCancel(ctx) // a stop cuts the sends, never a commit: the cursor stays consistent
	cur, err := st.Cursor(ctx, name)
	if err != nil {
		return err
	}
	carry := map[string]store.ExportCarry{}
	if meterCarried(x.cfg.Value) {
		if carry, err = st.Carries(ctx, name, x.cfg.Meter); err != nil {
			return err
		}
	}
	metrics.ExportLag.WithLabelValues(name).Set(float64(max(h-cur.Cursor, 0)))
	type result struct {
		it      *sItem
		refused string
		err     error
	}
	results := make(chan result, conc)
	sendCtx, cancel := context.WithCancel(ctx)
	defer cancel()
	tick := time.NewTicker(max(time.Duration(lease)*time.Second/3, time.Second))
	defer tick.Stop()
	customers := map[string]string{}
	committed, read := cur.Cursor, cur.Cursor
	var items []*sItem // read and not committed, in ledger order
	next, inFlight := 0, 0
	eof, stopping, noCommit := false, false, false
	var failed error
	stop := func(err error) {
		if !stopping {
			stopping, failed = true, err
			cancel()
		}
	}
	for {
		// Read, prepare and dispatch until conc calls are in flight or everything is read.
		for !stopping && inFlight < conc {
			if next == len(items) {
				if eof || len(items) >= 20*batch {
					break
				}
				evs, err := st.ExportPage(ctx, read, h, batch)
				if err != nil {
					stop(err)
					break
				}
				eof = len(evs) < batch
				if len(evs) == 0 {
					break
				}
				its, err := x.prepItems(ctx, evs, customers, carry)
				if err != nil {
					stop(err)
					break
				}
				items = append(items, its...)
				read = evs[len(evs)-1].Seq
				continue
			}
			it := items[next]
			next++
			if it.out == nil {
				it.done = true
				continue
			}
			inFlight++
			go func() {
				refused, err := x.sendRetry(sendCtx, []outEvent{*it.out})
				results <- result{it, refused, err}
			}()
		}
		// Commit the done events at the start: a page of them, or all when nothing is in flight.
		p := 0
		for p < next && items[p].done {
			p++
		}
		if p > 0 && !noCommit && (p >= batch || inFlight == 0) {
			if x.cfg.AfterSend != nil {
				if err := x.cfg.AfterSend(); err != nil {
					for ; inFlight > 0; inFlight-- {
						<-results
					}
					return err
				}
			}
			to, err := x.commit(bg, committed, h, items[:p])
			if err == nil {
				committed, items, next = to, items[p:], next-p
				if !x.renew(ctx, lease) {
					noCommit = true
					stop(nil)
				}
				continue
			}
			noCommit = true
			if errors.Is(err, store.ErrCursorMoved) {
				slog.Warn("export cursor moved during the run (a reset or another replica): this run stops", "exporter", name)
				err = nil
			}
			stop(err)
		}
		if inFlight == 0 && (stopping || (eof && next == len(items))) {
			break
		}
		select {
		case r := <-results:
			inFlight--
			switch {
			case r.err != nil:
				stop(r.err) // the event stays not done: the cursor stops before it
			case r.refused != "":
				r.it.skip = &store.ExportSkip{EventID: r.it.ev.ID, Seq: r.it.ev.Seq, Reason: "refused: " + r.refused}
				r.it.done = true
			default:
				r.it.sent, r.it.done = true, true
			}
		case <-tick.C:
			if !stopping && !x.renew(ctx, lease) {
				noCommit = true
				stop(nil)
			}
		}
	}
	if failed != nil && ctx.Err() == nil {
		x.failed(ctx, failed)
	}
	return failed
}

// outEvent is an event with what is sent for it.
type outEvent struct {
	ev       store.ExportEvent
	customer string
	value    string // stripe: the meter value, a whole number
}

// prepItems finds each event's customer and, for Stripe, its meter value, in ledger order: an
// event without a customer is skipped; a value is the core's meter_value from the customer's
// running carry (carry, updated as it goes: it starts from the committed carries, so events sent
// again after a crash before their commit get the same values, which Stripe deduplicates by
// identifier); an event whose value is 0 is carried (nothing sent).
func (x *Exporter) prepItems(ctx context.Context, evs []store.ExportEvent, customers map[string]string, carry map[string]store.ExportCarry) ([]*sItem, error) {
	out := make([]*sItem, 0, len(evs))
	for _, ev := range evs {
		it := &sItem{ev: ev}
		out = append(out, it)
		c, seen := customers[ev.User]
		if !seen {
			var err error
			if c, err = x.s.Store.Customer(ctx, ev.User, x.cfg.Name); err != nil {
				return nil, err
			}
			customers[ev.User] = c
		}
		if c == "" {
			it.skip = &store.ExportSkip{EventID: ev.ID, Seq: ev.Seq, Reason: "no_customer: user has no " + x.cfg.Name + " customer mapping"}
			continue
		}
		o := outEvent{ev: ev, customer: c}
		if x.cfg.Name == "stripe" {
			cin, ok := carry[c]
			if !ok {
				cin = store.ExportCarry{Customer: c, Meter: x.cfg.Meter, Num: "0", Den: "1"}
			}
			v, cout, why, err := x.value(ev, cin)
			if err != nil {
				return nil, err
			}
			if why != "" {
				it.skip = &store.ExportSkip{EventID: ev.ID, Seq: ev.Seq, Reason: why}
				continue
			}
			if cout != nil {
				carry[c] = *cout
				it.carry = cout
			}
			if v == "0" && meterCarried(x.cfg.Value) {
				metrics.Events(metrics.Export.WithLabelValues(x.cfg.Name, "carried"), 1)
				continue // nothing whole yet: the amount is in the carry
			}
			o.value = v
		}
		it.out = &o
	}
	return out, nil
}

// meterCarried: the value is an exact amount turned into whole meter values with a carry.
func meterCarried(value string) bool { return value == "cost_cents" || value == "credits" }

// meterAnswer is the core's meter_value answer.
type meterAnswer struct {
	Value *string `json:"value"`
	Carry *struct {
		Num string `json:"num"`
		Den string `json:"den"`
	} `json:"carry"`
}

// value is an event's Stripe meter value as a whole number (a decimal string) and, for an exact
// amount, the customer's carry after it; or why it has none. tokens and requests are integers of
// the ledger. cost_cents is the core's meter_value of the cost (USD) in a unit of 1/100 USD;
// credits is the core's meter_value of the charge (the billing unit must be credits; the charge
// is given to meter_value in USD, the core's convert of it). Go adds, rounds and divides nothing:
// the value and the carry are the core's.
func (x *Exporter) value(ev store.ExportEvent, carry store.ExportCarry) (string, *store.ExportCarry, string, error) {
	var amount, unit any
	switch x.cfg.Value {
	case "tokens":
		return strconv.FormatInt(ev.Tokens.Total, 10), nil, "", nil
	case "requests":
		return "1", nil, "", nil
	case "cost_cents":
		amount = map[string]any{"num": ev.Cost.Num, "den": ev.Cost.Den}
		unit = map[string]any{"credits": map[string]any{"num": 1, "den": 100}}
	case "credits":
		var u map[string]any
		d := json.NewDecoder(bytes.NewReader(ev.Unit))
		d.UseNumber()
		if d.Decode(&u) != nil || u["credits"] == nil {
			return "", nil, "unit_not_credits: the charge is in " + string(ev.Unit), nil
		}
		var a struct {
			Converted *struct {
				Num json.Number `json:"num"`
				Den json.Number `json:"den"`
			} `json:"converted"`
		}
		in := map[string]any{"unit": u, "direction": "to_usd",
			"amount": map[string]any{"num": json.Number(ev.Charge.Num), "den": json.Number(ev.Charge.Den)}}
		if err := x.s.Core.RunJSON("convert", in, &a); err != nil {
			return "", nil, "", err
		}
		if a.Converted == nil {
			return "", nil, "", errors.New("the charge could not be converted from credits to USD")
		}
		amount = map[string]any{"num": string(a.Converted.Num), "den": string(a.Converted.Den)}
		unit = u
	default:
		return "", nil, "", fmt.Errorf("unknown value %q", x.cfg.Value)
	}
	var m meterAnswer
	in := map[string]any{"amount": amount, "unit": unit, "carry": map[string]any{"num": carry.Num, "den": carry.Den},
		"rounding": "floor"}
	if err := x.s.Core.RunJSON("meter_value", in, &m); err != nil {
		return "", nil, "", err
	}
	if m.Value == nil || m.Carry == nil {
		return "", nil, "", errors.New("the amount could not be turned into a meter value")
	}
	return *m.Value, &store.ExportCarry{Customer: carry.Customer, Meter: carry.Meter, Num: m.Carry.Num, Den: m.Carry.Den}, "", nil
}

// errRetry is a delivery the provider may accept later (429, 5xx, a network error).
type errRetry struct {
	msg        string
	retryAfter time.Duration
}

func (e *errRetry) Error() string { return e.msg }

// sendRetry sends events in one call (Stripe: one event; Metronome: a page), retrying a
// retryable failure (429, 5xx, a network error) with exponential backoff up to cfg.Retries times.
// refused is the provider's final refusal (a 4xx other than 401/403/429): the events are skipped
// with its answer.
func (x *Exporter) sendRetry(ctx context.Context, batch []outEvent) (refused string, err error) {
	wait := x.cfg.Backoff
	for attempt := 0; ; attempt++ {
		refused, err := x.post(ctx, batch)
		if err == nil {
			return refused, nil
		}
		var re *errRetry
		if !errors.As(err, &re) || attempt >= x.cfg.Retries {
			return "", err
		}
		metrics.Events(metrics.Export.WithLabelValues(x.cfg.Name, "failed"), len(batch))
		d := wait
		if re.retryAfter > d {
			d = min(re.retryAfter, x.cfg.MaxBackoff)
		}
		select {
		case <-ctx.Done():
			return "", ctx.Err()
		case <-time.After(d):
		}
		wait = min(wait*2, x.cfg.MaxBackoff)
	}
}

// post makes one call. refused (with err nil) is a provider's final refusal of the batch.
func (x *Exporter) post(ctx context.Context, batch []outEvent) (refused string, err error) {
	var req *http.Request
	base := strings.TrimRight(x.cfg.URL, "/")
	if x.cfg.Name == "stripe" {
		e := batch[0]
		form := url.Values{}
		form.Set("event_name", x.cfg.Meter)
		form.Set("identifier", e.ev.ID)
		form.Set("timestamp", strconv.FormatInt(e.ev.Time, 10))
		form.Set("payload[stripe_customer_id]", e.customer)
		form.Set("payload[value]", e.value)
		if len(e.ev.EstimatedParts) > 0 {
			// the charge was the core's estimate for these parts (the provider did not report them)
			form.Set("payload[estimated_parts]", strings.Join(e.ev.EstimatedParts, ","))
		}
		req, err = http.NewRequestWithContext(ctx, "POST", base+"/v1/billing/meter_events", strings.NewReader(form.Encode()))
		if err != nil {
			return "", err
		}
		req.Header.Set("content-type", "application/x-www-form-urlencoded")
		req.Header.Set("Idempotency-Key", "provant-"+e.ev.ID)
	} else {
		var body []any
		for _, e := range batch {
			body = append(body, metronomeEvent(e, x.cfg.Event))
		}
		b, _ := json.Marshal(body)
		req, err = http.NewRequestWithContext(ctx, "POST", base+"/v1/ingest", bytes.NewReader(b))
		if err != nil {
			return "", err
		}
		req.Header.Set("content-type", "application/json")
	}
	req.Header.Set("Authorization", "Bearer "+x.cfg.Key)
	resp, err := x.client.Do(req)
	if err != nil {
		var ue *url.Error
		if errors.As(err, &ue) {
			err = ue.Err // the URL is not secret, but keep messages short
		}
		return "", &errRetry{msg: "network: " + err.Error()}
	}
	defer resp.Body.Close()
	rb, _ := io.ReadAll(io.LimitReader(resp.Body, 4096))
	switch {
	case resp.StatusCode/100 == 2:
		return "", nil
	case resp.StatusCode == 429 || resp.StatusCode >= 500:
		ra, _ := strconv.Atoi(resp.Header.Get("Retry-After"))
		return "", &errRetry{msg: fmt.Sprintf("%s answered %d", x.cfg.Name, resp.StatusCode), retryAfter: time.Duration(ra) * time.Second}
	case resp.StatusCode == 401 || resp.StatusCode == 403:
		return "", fmt.Errorf("%s answered %d: check the exporter's key", x.cfg.Name, resp.StatusCode)
	}
	return fmt.Sprintf("%d %s", resp.StatusCode, trimMsg(strings.TrimSpace(string(rb)))), nil
}

// metronomeEvent is one Metronome usage event: the ledger event id as transaction_id, the
// amounts as the ledger's strings.
func metronomeEvent(e outEvent, eventType string) map[string]any {
	ev := e.ev
	props := map[string]any{
		"user": ev.User, "plan": ev.Plan, "route": ev.Route, "deployment": ev.Deployment, "model": ev.Model,
		"input_tokens": strconv.FormatInt(ev.Tokens.Input, 10), "cache_read_tokens": strconv.FormatInt(ev.Tokens.CacheRead, 10),
		"cache_write_tokens": strconv.FormatInt(ev.Tokens.CacheWrite, 10), "output_tokens": strconv.FormatInt(ev.Tokens.Output, 10),
		"reasoning_tokens": strconv.FormatInt(ev.Tokens.Reasoning, 10), "tokens": strconv.FormatInt(ev.Tokens.Total, 10),
		"images":   strconv.FormatInt(ev.Images, 10),
		"cost_num": ev.Cost.Num, "cost_den": ev.Cost.Den, "charge_num": ev.Charge.Num, "charge_den": ev.Charge.Den,
		"unit": string(ev.Unit),
	}
	if ev.Key != nil {
		props["key_id"] = *ev.Key
	}
	if len(ev.EstimatedParts) > 0 {
		props["estimated_parts"] = strings.Join(ev.EstimatedParts, ",")
	}
	return map[string]any{"transaction_id": ev.ID, "customer_id": e.customer, "event_type": eventType,
		"timestamp": time.Unix(ev.Time, 0).UTC().Format(time.RFC3339), "properties": props}
}

// ---------------------------------------------------------------- status and reset (admin)

func (s *Server) exporterStatus(ctx context.Context, name string) (map[string]any, error) {
	c, err := s.Store.Cursor(ctx, name)
	if err != nil {
		return nil, err
	}
	h, err := s.Store.ExportHorizon(ctx)
	if err != nil {
		return nil, err
	}
	skips, err := s.Store.Skips(ctx, name, 50)
	if err != nil {
		return nil, err
	}
	s.expMu.Lock()
	x := s.exporters[name]
	s.expMu.Unlock()
	out := map[string]any{"exporter": name, "enabled": x != nil, "cursor": strconv.FormatInt(c.Cursor, 10),
		"lag": max(h-c.Cursor, 0), "updated_at": c.UpdatedAt, "last_success_at": c.LastSuccessAt, "last_error": c.LastError,
		"last_error_at": c.LastErrorAt, "exported": c.Exported, "failed": c.Failed, "skipped": c.Skipped, "recent_skips": skips}
	if x != nil {
		u, _ := url.Parse(x.cfg.URL)
		host := ""
		if u != nil {
			host = u.Host
		}
		out["endpoint_host"] = host
		out["batch"] = x.cfg.Batch
		out["interval_seconds"] = int64(x.cfg.Interval / time.Second)
		if name == "stripe" {
			out["meter"], out["value"] = x.cfg.Meter, x.cfg.Value
			if meterCarried(x.cfg.Value) {
				cs, err := s.Store.Carries(ctx, name, x.cfg.Meter)
				if err != nil {
					return nil, err
				}
				list := []store.ExportCarry{}
				for _, c := range cs {
					list = append(list, c)
				}
				sort.Slice(list, func(i, j int) bool { return list[i].Customer < list[j].Customer })
				out["carries"] = list
			}
		} else {
			out["event_type"] = x.cfg.Event
		}
	}
	return out, nil
}

func validExporter(name string) bool {
	for _, n := range exporterNames {
		if n == name {
			return true
		}
	}
	return false
}

func (s *Server) listExporters(w http.ResponseWriter, r *http.Request) {
	data := []any{}
	for _, n := range exporterNames {
		st, err := s.exporterStatus(r.Context(), n)
		if err != nil {
			s.dbErr(w, err)
			return
		}
		data = append(data, st)
	}
	writeJSON(w, 200, map[string]any{"data": data})
}

func (s *Server) getExporter(w http.ResponseWriter, r *http.Request) {
	n := r.PathValue("name")
	if !validExporter(n) {
		jsonErr(w, 404, "not_found", "exporters: stripe, metronome")
		return
	}
	st, err := s.exporterStatus(r.Context(), n)
	if err != nil {
		s.dbErr(w, err)
		return
	}
	writeJSON(w, 200, st)
}

// resetExporter sets an exporter's cursor ({"cursor": "<seq>"}, default "0": the whole ledger
// again; the provider deduplicates what it already has) and forgets its skips after it.
func (s *Server) resetExporter(w http.ResponseWriter, r *http.Request) {
	n := r.PathValue("name")
	if !validExporter(n) {
		jsonErr(w, 404, "not_found", "exporters: stripe, metronome")
		return
	}
	to := int64(0)
	if r.ContentLength != 0 {
		body, err := readBody(r)
		if err != nil {
			jsonErr(w, 400, "invalid_request", err.Error())
			return
		}
		if v, ok := body["cursor"]; ok {
			cs, _ := v.(string)
			c, ok := parseCursor(cs)
			if !ok || cs == "" {
				jsonErr(w, 400, "invalid_request", "cursor: a non-negative integer as a string")
				return
			}
			to = c
		}
	}
	if err := s.Store.ResetCursor(r.Context(), n, to, s.Now().Unix()); err != nil {
		s.dbErr(w, err)
		return
	}
	s.getExporter(w, r)
}

// exporterSnapshot is an exporter's cursor before and after a reset, for the audit row.
func (s *Server) exporterSnapshot(r *http.Request) any {
	if !validExporter(r.PathValue("name")) {
		return nil
	}
	c, err := s.Store.Cursor(r.Context(), r.PathValue("name"))
	if err != nil {
		return nil
	}
	return map[string]any{"exporter": c.Exporter, "cursor": strconv.FormatInt(c.Cursor, 10)}
}

// StopExporters stops every running exporter (Close does it too).
func (s *Server) StopExporters() {
	s.expMu.Lock()
	xs := make([]*Exporter, 0, len(s.exporters))
	for _, x := range s.exporters {
		xs = append(xs, x)
	}
	s.expMu.Unlock()
	for _, x := range xs {
		x.Stop()
	}
}

func trimMsg(m string) string {
	if len(m) > 500 {
		return m[:500]
	}
	return m
}
