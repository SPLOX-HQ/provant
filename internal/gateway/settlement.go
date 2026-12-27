package gateway

import (
	"bytes"
	"context"
	"encoding/json"
	"errors"
	"io"
	"log/slog"
	"net"
	"net/http"
	"strings"
	"sync"
	"time"

	"github.com/SPLOX-HQ/provant/internal/identity"
	"github.com/SPLOX-HQ/provant/internal/outbound"
	"github.com/SPLOX-HQ/provant/internal/store"
)

type walletConfig struct {
	Mode       string           `json:"mode"`
	Policy     string           `json:"policy,omitempty"`
	URL        string           `json:"url"`
	SecretFile string           `json:"secret_file"`
	TextBounds map[string]int64 `json:"text_bound_overhead,omitempty"`
}

type walletClient struct {
	postpaid                 bool
	heartbeatInterval        time.Duration
	textBounds               map[string]int64
	url, secret, destination string
	client                   *http.Client
}

type walletRequest struct {
	store.SettlementIdentity
	Amounts amounts       `json:"amounts,omitempty"`
	Book    string        `json:"book,omitempty"`
	Tokens  *store.Tokens `json:"tokens,omitempty"`
}

func (ns *state) loadWallet(cfg walletConfig) error {
	if cfg.Mode != "external" || ns.billing["unit"] != "requests" || ns.billing["prices"] != nil || str(ns.billing["default_plan"]) == "" || ns.file.Webhooks.UsageRecorded || len(ns.file.Classifiers) > 0 {
		return errors.New("external settlement requires unit requests and default_plan, without prices, usage_recorded or classifiers")
	}
	for _, v := range obj(ns.billing["plans"]) {
		p := obj(v)
		if p["prepaid"] == true || len(arr(p["limits"])) != 0 || p["overdraft"] != nil {
			return errors.New("external settlement forbids local balances and spend windows")
		}
	}
	if ns.limits.LivenessOnly && cfg.Policy != "postpaid" {
		return errors.New("limits.liveness_only is incompatible with reserved settlement")
	}
	if ns.limits.StreamMaxSecs > 86400 || ns.limits.UpstreamTimeoutSecs > 86400 {
		return errors.New("external settlement: maximum attempt duration is one day")
	}
	raw := strings.TrimRight(cfg.URL, "/")
	if !identity.ValidServiceURL(raw) {
		return errors.New("wallet URL must be HTTPS or literal loopback HTTP without credentials or query")
	}
	secret, err := readSecretFile(cfg.SecretFile)
	if err != nil || len(secret) == 0 || len(secret) > 4096 || strings.IndexFunc(secret, func(r rune) bool { return r < '!' || r > '~' }) >= 0 {
		return errors.New("invalid wallet secret file")
	}
	client := outbound.Client(4 * time.Second)
	client.Transport = &http.Transport{DialContext: (&net.Dialer{Timeout: 2 * time.Second}).DialContext, TLSHandshakeTimeout: 2 * time.Second, MaxConnsPerHost: 128, MaxIdleConnsPerHost: 12, IdleConnTimeout: 30 * time.Second, MaxResponseHeaderBytes: 16 << 10, DisableCompression: true}
	known := map[string]bool{}
	for _, v := range arr(ns.cfg["deployments"]) {
		dep := obj(v)
		known[str(dep["provider"])+"/"+str(dep["name"])] = true
	}
	for id, n := range cfg.TextBounds {
		if !known[id] || n <= 0 || n > 1<<52 {
			return errors.New("invalid text_bound_overhead: need known deployment and positive allowance")
		}
	}
	// Keep the original fingerprint for existing reservations. A policy change,
	// even at the same URL, must not redirect pending work across protocols.
	destination := KeyHash(raw)
	switch cfg.Policy {
	case "", "reserved":
	case "postpaid":
		if cfg.TextBounds != nil {
			return errors.New("text_bound_overhead is for reserved settlement only")
		}
		destination = KeyHash("postpaid\x00" + raw)
	default:
		return errors.New("unknown external settlement policy")
	}
	ns.wallet = &walletClient{postpaid: cfg.Policy == "postpaid", heartbeatInterval: 5 * time.Minute,
		textBounds: cfg.TextBounds, url: raw, secret: secret, destination: destination, client: client}
	return nil
}

// post asks the wallet for one operation: the status of its answer, 0 when none came, and its body,
// nil when that cannot be read in one way only.
func (w *walletClient) post(ctx context.Context, op string, body []byte) (int, json.RawMessage) {
	if w.postpaid && op != "commit" {
		return 0, nil
	}
	req, err := http.NewRequestWithContext(ctx, http.MethodPost, w.url+"/"+op, bytes.NewReader(body))
	if err != nil {
		return 0, nil
	}
	req.Header.Set("Content-Type", "application/json")
	req.Header.Set("X-Gateway-Secret", w.secret)
	res, err := w.client.Do(req)
	if err != nil {
		return 0, nil
	}
	defer res.Body.Close()
	raw, err := io.ReadAll(io.LimitReader(res.Body, 4097))
	if err != nil || len(raw) > 4096 || !replayJSON(raw) {
		return res.StatusCode, nil
	}
	return res.StatusCode, raw
}

// receipt is what the wallet's answer confirms: "confirmed", with the book selected at reserve,
// "denied", with the status for the caller, or neither.
type receipt struct {
	Receipt, Book string
	Status        int
}

// ask has the wallet do one operation on the call id and the core read its answer. offered are the
// amounts of a reservation by book.
func (s *Server) ask(ctx context.Context, client *walletClient, op, id string, body []byte, offered amounts) (rc receipt) {
	status, answer := client.post(ctx, op, body)
	books := []string{}
	for name := range offered {
		books = append(books, name)
	}
	if err := s.Core.RunJSON("receipt", object{"operation": op, "id": id, "books": books, "status": status, "answer": answer}, &rc); err != nil {
		slog.Error("reading the wallet's answer failed", "request_id", id, "err", err)
	}
	return rc
}

// After translation, persist the binding before dispatch. A postpaid claim
// shares this transaction. Only reserved settlement needs a quote or callback.
func (s *Server) beginSettlement(ctx context.Context, w http.ResponseWriter, c *call, t *target, body string) bool {
	client := c.ns.wallet
	if client == nil {
		return true
	}
	p := c.principal
	if p == nil || !s.mayRetry(c) {
		jsonErr(w, 503, "settlement_conflict", "Cannot start another attempt.")
		return false
	}
	binding := store.SettlementIdentity{ID: c.requestID, Model: c.route, User: p.User, Account: p.Account, Attributes: p.Attributes, Version: c.ns.pricing.version}
	if client.postpaid {
		// The same live call may try another target after a definite rejection.
		// No second process can resume an admitted id, even with the same body.
		if c.intent == nil {
			holder, err := s.Store.AdmitPostpaidWithKey(ctx, client.destination, binding, c.scope, c.idemKey, c.now, idempotencyTTL())
			if !s.checkClaim(w, c, holder, err) {
				return false
			}
			c.intent = &walletRequest{SettlementIdentity: binding}
			c.stopHeartbeat = s.postpaidHeartbeat(binding.ID, client.heartbeatInterval)
		}
		return true
	}
	// A tighter bound requires an explicit deployment contract, not an estimate or a count supplied
	// by a caller: the core counts the bytes of the final translated body.
	in := object{}
	if overhead, ok := client.textBounds[t.Deployment]; ok {
		in["overhead"], in["body"] = overhead, body
	}
	if c.intent != nil {
		in["held"] = c.bound
	}
	b, err := bounds(s.Core, obj(c.ns.cfg["models"])[t.Model], in)
	if err != nil {
		slog.Error("bounds failed", "request_id", c.requestID, "err", err)
	}
	switch b.Verdict {
	case "hold":
	case "reuse":
		return true
	case "conflict":
		jsonErr(w, 503, "reservation_conflict", "A new target cannot reuse this hold.")
		return false
	case "missing":
		jsonErr(w, 503, "quote_unavailable", "Missing model ceiling.")
		return false
	default:
		jsonErr(w, 503, "quote_unavailable", "Cannot quote request.")
		return false
	}
	values, err := c.ns.pricing.routes[c.route].quote(s.Core, b.Tokens)
	if err != nil {
		jsonErr(w, 503, "quote_unavailable", "Cannot quote request.")
		return false
	}
	h := &walletRequest{SettlementIdentity: binding, Amounts: values}
	data, err := json.Marshal(h)
	if err != nil {
		jsonErr(w, 503, "quote_unavailable", "Cannot prepare request.")
		return false
	}
	if err := s.Store.PrepareSettlement(ctx, h.ID, client.destination, data); err != nil {
		s.dbErr(w, err)
		return false
	}
	c.intent, c.bound = h, b.Tokens
	rc := s.ask(ctx, client, "reserve", h.ID, data, values)
	switch rc.Receipt {
	case "confirmed":
	case "denied":
		jsonErr(w, rc.Status, "reservation_denied", "No spending authorization for this request.")
		return false
	default:
		jsonErr(w, 503, "wallet_unavailable", "Reservation not confirmed.")
		return false
	}
	if err := s.Store.ConfirmSettlement(ctx, h.ID, rc.Book); err != nil {
		s.dbErr(w, err)
		return false
	}
	h.Book = rc.Book
	return true
}

// The admission belongs to the call, not its HTTP context: a disconnect can
// still leave usage to commit. Join the worker on every exit from closeSettlement.
func (s *Server) postpaidHeartbeat(id string, interval time.Duration) func() {
	ctx, cancel := context.WithCancel(context.Background())
	done := make(chan struct{})
	go func() {
		defer close(done)
		ticker := time.NewTicker(interval)
		defer ticker.Stop()
		for {
			select {
			case <-ctx.Done():
				return
			case <-ticker.C:
				if err := s.Store.HeartbeatPostpaid(ctx, id); err != nil && ctx.Err() == nil {
					slog.Error("postpaid heartbeat failed", "request_id", id, "err", err)
				}
			}
		}
	}()
	return func() { cancel(); <-done }
}

// settle asks the core what becomes of the call: commit, review with a reason, or
// cancel, with one when the call was sent and is not debited. answer is the evidence
// of a priced answer, nil without one. A call the core gives no verdict on is neither
// debited nor released.
func (s *Server) settle(c *call, answer object) (verdict, reason string) {
	policy := "reserved"
	if c.ns.wallet.postpaid {
		policy = "postpaid"
	}
	var v struct{ Verdict, Reason string }
	err := s.Core.RunJSON("settle", object{"policy": policy, "dispatched": c.dispatched, "status": c.httpStatus, "left": c.left, "answer": answer}, &v)
	if err != nil {
		slog.Error("settlement verdict failed", "request_id", c.requestID, "err", err)
		return "review", "no_verdict"
	}
	return v.Verdict, v.Reason
}

// mayRetry permits another target only while the call can still be cancelled and somebody waits for it.
func (s *Server) mayRetry(c *call) bool {
	if c.intent == nil {
		return true
	}
	if c.left {
		return false
	}
	verdict, _ := s.settle(c, nil)
	return verdict == "cancel"
}

func (s *Server) closeSettlement(c *call) {
	if c.stopHeartbeat != nil {
		defer c.stopHeartbeat()
	}
	if c.intent == nil || c.booked {
		return
	}
	ctx, cancel := context.WithTimeout(context.Background(), 5*time.Second)
	defer cancel()
	var err error
	if verdict, _ := s.settle(c, nil); verdict != "cancel" {
		err = s.Store.ReviewSettlement(ctx, c.requestID)
		slog.Warn("settlement requires reconciliation", "request_id", c.requestID)
	} else if c.ns.wallet.postpaid {
		err = s.Store.CancelPostpaid(ctx, c.requestID)
	} else {
		err = s.Store.CancelSettlement(ctx, c.requestID)
		s.wakeWallet()
	}
	if err != nil {
		slog.Error("cannot close settlement", "request_id", c.requestID, "err", err)
	}
}

// answered keeps the status of the provider's answer, whether or not its body is usable.
func (c *call) answered(resp *http.Response, err error) {
	if err == nil {
		c.httpStatus = &resp.StatusCode
	}
}

func (s *Server) listSettlementReviews(w http.ResponseWriter, r *http.Request) {
	client := s.state().wallet
	if client == nil {
		jsonErr(w, 404, "not_found", "No external wallet.")
		return
	}
	rows, err := s.Store.ReviewSettlements(r.Context(), client.destination, r.URL.Query().Get("after"), 101)
	if err != nil {
		s.dbErr(w, err)
		return
	}
	data := make([]object, 0, len(rows))
	next := ""
	if len(rows) > 100 {
		rows = rows[:100]
		next = rows[99].ID
	}
	for _, row := range rows {
		entry := object{"id": row.ID, "payload": row.Payload}
		if row.Book != "" {
			entry["book"] = row.Book
		}
		data = append(data, entry)
	}
	w.Header().Set("Cache-Control", "no-store")
	writeJSON(w, 200, object{"data": data, "next_after": next})
}

func (s *Server) wakeWallet() {
	select {
	case s.wake <- struct{}{}:
	default:
	}
}

// The ledger and commit intent are durable before acknowledgement to the
// client. Delivery can repeat after an outage or on multiple replicas. The
// receiver must bind a request id to one principal and at most one debit.
func (s *Server) walletLoop(ctx context.Context) {
	defer close(s.walletDone)
	tick := time.NewTicker(time.Second)
	defer tick.Stop()
	var nextRecovery time.Time
	for ctx.Err() == nil {
		client := s.state().wallet
		if time.Now().After(nextRecovery) {
			// Postpaid age is measured from the last heartbeat, not first dispatch.
			if err := s.Store.RecoverStaleSettlements(ctx, client.destination, 26*time.Hour); err != nil && ctx.Err() == nil {
				slog.Error("settlement recovery failed", "err", err)
			}
			nextRecovery = time.Now().Add(5 * time.Minute)
		}
		batch, err := s.Store.PendingSettlements(ctx, client.destination, 32)
		if err != nil && ctx.Err() == nil {
			slog.Error("settlement outbox read failed", "err", err)
		}
		var wg sync.WaitGroup
		for _, row := range batch {
			wg.Go(func() { s.deliverWallet(ctx, client, row) })
		}
		wg.Wait()
		if len(batch) == 32 && err == nil {
			continue
		}
		select {
		case <-ctx.Done():
			return
		case <-tick.C:
		case <-s.wake:
		}
	}
}

func (s *Server) deliverWallet(ctx context.Context, client *walletClient, row store.PendingSettlement) {
	body := row.Payload
	if row.State == "release" {
		body, _ = json.Marshal(map[string]string{"id": row.ID})
	}
	rc := s.ask(ctx, client, row.State, row.ID, body, nil)
	if ctx.Err() != nil {
		return
	}
	if rc.Receipt == "confirmed" {
		if err := s.Store.FinishSettlement(ctx, row.ID, row.State); err == nil {
			return
		}
	}
	slog.Warn("settlement delivery not confirmed", "request_id", row.ID, "operation", row.State)
	if err := s.Store.DeferSettlement(ctx, row.ID, time.Now().Unix()+3); err != nil && !errors.Is(err, store.ErrSettlementConflict) {
		slog.Error("settlement defer failed", "request_id", row.ID, "err", err)
	}
}
