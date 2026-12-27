package gateway

import (
	"bytes"
	"cmp"
	"context"
	"crypto/rand"
	"encoding/binary"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"log/slog"
	"net/http"
	"runtime"
	"sort"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"
	"time"

	"github.com/SPLOX-HQ/provant/internal/core"
	"github.com/SPLOX-HQ/provant/internal/envint"
	"github.com/SPLOX-HQ/provant/internal/metrics"
	"github.com/SPLOX-HQ/provant/internal/outbound"
	"github.com/SPLOX-HQ/provant/internal/store"
)

type target struct {
	native     *sealer // the provider keeps no state: what seals its own
	credential []byte
	Deployment string `json:"deployment"`
	Provider   string `json:"provider"`
	Model      string `json:"model"`
	Key        string `json:"key"`
	State      string `json:"state"`
}

type decision struct {
	Send  *target `json:"send"`
	Retry *target `json:"retry"`
	Next  *struct {
		From   string `json:"from"`
		Target target `json:"target"`
	} `json:"next"`
	Fail *struct {
		Status int             `json:"status"`
		Body   json.RawMessage `json:"body"`
	} `json:"fail"`
}

type coreReply struct {
	Status  int               `json:"status"`
	Headers map[string]string `json:"headers"`
	Body    json.RawMessage   `json:"body"`
}

type admissionRefusal struct {
	Reason json.RawMessage `json:"reason"`
	Reply  coreReply       `json:"reply"`
}

type admitAnswer struct {
	Admitted *struct {
		User     string         `json:"user"`
		Decision decision       `json:"decision"`
		Windows  []windowStatus `json:"windows"`
	} `json:"admitted"`
	Refused        *admissionRefusal `json:"refused"`
	InvalidConfig  json.RawMessage   `json:"invalid_config"`
	InvalidBilling json.RawMessage   `json:"invalid_billing"`
}

// providerRetryAfter records the same delay whether a status came in the HTTP response
// or in a provider error inside a successful response.
func (s *Server) providerRetryAfter(c *call, status int, hdr http.Header) int64 {
	ra := c.retryAfter(object{"status": status, "header": hdr.Get("retry-after"), "now": s.nowUnix()})
	c.retryAfters = append(c.retryAfters, [2]int64{int64(status), ra})
	return ra
}

// healthCache keeps the health table read from the database: read at every admission it would be
// three queries per request, the largest share of the database's work for one. The kept table is
// dropped whenever a deployment fails anywhere:
//   - a failure this process records drops it at once;
//   - on Postgres, every replica's failure write is announced on the channel provant_health
//     (pg_notify after the write) and every replica listens (store.ListenHealth) and drops its
//     table on each notification, so another replica's change is seen as soon as its notification
//     arrives (milliseconds). While the listener is not connected the table is not kept: every
//     admission reads the database, as with the cache off;
//   - the table is kept at most ttl (PROVANT_HEALTH_CACHE_MS, else the file's health_cache_ms,
//     default 1000; 0 turns the cache off) whatever happens: latencies (written by every success,
//     not announced) are at most that old.
type healthCache struct {
	ttl time.Duration
	// shared: health is shared through Postgres, so the table is kept only while listening.
	shared    bool
	listening atomic.Bool
	mu        sync.Mutex
	at        time.Time
	since     int64
	hs        map[string]*store.DeploymentHealth
	// gen counts drops: a read that began before a drop does not keep what it read.
	gen        uint64
	refreshing bool
}

// healthCacheDefault is PROVANT_HEALTH_CACHE_MS's default (and the file's health_cache_ms).
const healthCacheDefault = 1000

// healthCacheTTL: PROVANT_HEALTH_CACHE_MS when set (0 or more; 0 turns the cache off), else the
// file's health_cache_ms (0 or more), else healthCacheDefault.
func healthCacheTTL(file *int) time.Duration {
	ms := healthCacheDefault
	if file != nil && *file >= 0 {
		ms = *file
	}
	return time.Duration(envint.Get("PROVANT_HEALTH_CACHE_MS", ms, 0)) * time.Millisecond
}

func (c *healthCache) clear() {
	c.mu.Lock()
	c.hs = nil
	c.gen++
	c.mu.Unlock()
}

// get answers a copy of the table (healthRows changes it). When the kept one is older than the
// TTL one caller reads the database, outside the lock, while the others go on with the kept one;
// only when there is none (at start, after a drop) do callers read it themselves.
func (c *healthCache) get(ctx context.Context, st *store.Store, since int64) (map[string]*store.DeploymentHealth, error) {
	if c.ttl <= 0 || (c.shared && !c.listening.Load()) {
		return st.HealthSince(ctx, since)
	}
	c.mu.Lock()
	hs, gen := c.hs, c.gen
	stale := hs == nil || time.Since(c.at) > c.ttl || c.since != since
	refresh := stale && (hs == nil || !c.refreshing)
	if refresh && hs != nil {
		c.refreshing = true
	}
	c.mu.Unlock()
	if refresh {
		fresh, err := st.HealthSince(ctx, since)
		c.mu.Lock()
		if hs != nil {
			c.refreshing = false
		}
		if err == nil {
			if c.gen == gen {
				c.hs, c.since, c.at = fresh, since, time.Now()
			}
			hs = fresh
		}
		c.mu.Unlock()
		if err != nil && hs == nil {
			return nil, err
		}
	}
	out := make(map[string]*store.DeploymentHealth, len(hs))
	for d, h := range hs {
		x := *h
		x.Failures = append([]int64(nil), h.Failures...)
		out[d] = &x
	}
	return out, nil
}

// healthRows is the health table the router reads. A failed read with no kept table is the
// request's to refuse (503 store_unavailable): the router never runs on a table it could not read.
func (s *Server) healthRows(ctx context.Context, now int64) ([]map[string]any, error) {
	ns := s.state()
	hs, err := s.health.get(ctx, s.Store, now-ns.healthTTL())
	if err != nil {
		return nil, err
	}
	dbAt := map[string]int64{}
	for d, h := range hs {
		if h.LatencyMs != nil {
			dbAt[d] = h.LatencyAt
		}
	}
	s.latency.overlay(hs, now-ns.healthTTL(), dbAt)
	rows := []map[string]any{}
	for d, h := range hs {
		r := map[string]any{"deployment": d, "failures": h.Failures}
		if h.PausedUntil > now {
			r["paused_until"] = h.PausedUntil
		}
		if h.LatencyMs != nil {
			r["latency_ms"] = *h.LatencyMs
		}
		rows = append(rows, r)
	}
	sort.Slice(rows, func(i, j int) bool { return rows[i]["deployment"].(string) < rows[j]["deployment"].(string) })
	return rows, nil
}

// record stores one attempt outcome where every replica reads it.
func (s *Server) record(dep string, fail bool, retryAfter, lat int64) {
	now := s.Now().Unix()
	if !fail && !s.latency.note(dep, now, lat) {
		return // this second's latency of dep is written already; healthRows reads it from memory
	}
	if err := s.Store.RecordHealth(context.Background(), dep, now, fail, retryAfter, lat, s.state().healthTTL()); err != nil {
		slog.Error("deployment health not recorded", "deployment", dep, "err", err)
	}
	if fail {
		s.health.clear()
	}
}

// latencies are this process's latest success of each deployment. A success is written to the
// database at most once per deployment and second (one shared row each: written at every success,
// it would make every request wait on that row's lock under load); this process reads its own
// latest from here, other replicas read the database's, at most a second older.
type latencies struct {
	mu sync.Mutex
	m  map[string]*latest
}

type latest struct {
	at, ms, written int64
}

// note keeps a success and tells whether to write it now.
func (l *latencies) note(dep string, at, ms int64) bool {
	l.mu.Lock()
	defer l.mu.Unlock()
	if l.m == nil {
		l.m = map[string]*latest{}
	}
	x := l.m[dep]
	if x == nil {
		x = &latest{written: -1}
		l.m[dep] = x
	}
	if at >= x.at {
		x.at, x.ms = at, ms
	}
	if x.written == at {
		return false
	}
	x.written = at
	return true
}

// overlay puts this process's own latest successes (at or after since) over the database's.
func (l *latencies) overlay(hs map[string]*store.DeploymentHealth, since int64, dbAt map[string]int64) {
	l.mu.Lock()
	defer l.mu.Unlock()
	for dep, x := range l.m {
		if x.at < since {
			continue
		}
		if at, ok := dbAt[dep]; ok && at > x.at {
			continue
		}
		h := hs[dep]
		if h == nil {
			h = &store.DeploymentHealth{Failures: []int64{}}
			hs[dep] = h
		}
		ms := x.ms
		h.LatencyMs = &ms
	}
}

// dbErr answers a store failure on the request path (an error, or the PROVANT_DB_TIMEOUT_MS
// deadline): 503 store_unavailable, fail closed, the error itself only in the log.
func (s *Server) dbErr(w http.ResponseWriter, err error) {
	slog.Error("database call failed", "err", err)
	writeJSON(w, 503, errBody("store_unavailable", "store_unavailable", "The store is unavailable; try again.", "", nil))
}

// replyRefusal waits for the outbox insert, never for the remote receiver.
func (s *Server) replyRefusal(w http.ResponseWriter, c *call, refusal *admissionRefusal, keyLimit bool) {
	rows, err := s.refusalRows(c, refusal.Reason)
	if err != nil {
		s.internalErr(w, c.requestID, "could not prepare refusal webhook", err)
		return
	}
	if len(rows) != 0 {
		if err := s.Store.AddOutbox(context.Background(), rows); err != nil {
			s.dbErr(w, fmt.Errorf("record refusal %s: %w", c.requestID, err))
			return
		}
		s.outbox.Wake()
	}
	var rc struct {
		Code string `json:"code"`
	}
	json.Unmarshal(refusal.Reason, &rc)
	c.log.refusal = cmp.Or(rc.Code, "refused")
	setRetryAfter(w, c.retryAfter(object{"status": refusal.Reply.Status, "refusal": refusal.Reason, "now": c.now}))
	for k, v := range refusal.Reply.Headers {
		w.Header().Set(k, v)
	}
	if keyLimit {
		c.log.refusal = "key_" + c.log.refusal
		w.Header().Set("X-Provant-Limit-Scope", "key")
	}
	w.WriteHeader(refusal.Reply.Status)
	w.Write(refusal.Reply.Body)
}

// ---------------------------------------------------------------- classifier

func decisionModels(cfg map[string]any, v any, out map[string][]string, seen map[string]bool) {
	switch x := v.(type) {
	case map[string]any:
		if c, ok := x["decision_model"].(string); ok {
			if ch, ok := x["choices"].(map[string]any); ok {
				keys := make([]string, 0, len(ch))
				for k := range ch {
					keys = append(keys, k)
				}
				sort.Strings(keys)
				out[c] = append(out[c], keys...)
			}
		}
		if r, ok := x["ref"].(string); ok && !seen[r] {
			seen[r] = true
			if rt, ok := cfg["routes"].(map[string]any)[r]; ok {
				decisionModels(cfg, rt, out, seen)
			}
		}
		for _, y := range x {
			decisionModels(cfg, y, out, seen)
		}
	case []any:
		for _, y := range x {
			decisionModels(cfg, y, out, seen)
		}
	}
}

func lastUser(req map[string]any) (string, bool) {
	var m map[string]any
	switch ms := req["messages"].(type) {
	case []any:
		if len(ms) > 0 {
			m, _ = ms[len(ms)-1].(map[string]any)
		}
	case []json.RawMessage: // a kept conversation, as the core wrote it
		m = readObject(string(ms[len(ms)-1]))
	}
	if m == nil || m["role"] != "user" {
		return "", false
	}
	switch c := m["content"].(type) {
	case string:
		return c, true
	case []any:
		var b strings.Builder
		for _, p := range c {
			if pm, ok := p.(map[string]any); ok && pm["type"] == "text" {
				t, _ := pm["text"].(string)
				b.WriteString(t)
			}
		}
		return b.String(), true
	}
	return "", true
}

// classifierAnswer asks the decision model which choice fits the last user message.
func (s *Server) classifierAnswer(ns *state, route string, req map[string]any) (string, string) {
	routes, _ := ns.cfg["routes"].(map[string]any)
	rt, ok := routes[route]
	if !ok {
		return "", ""
	}
	dms := map[string][]string{}
	decisionModels(ns.cfg, rt, dms, map[string]bool{route: true})
	if len(dms) == 0 {
		return "", ""
	}
	text, ok := lastUser(req)
	if !ok {
		return "", ""
	}
	names := make([]string, 0, len(dms))
	for n := range dms {
		names = append(names, n)
	}
	sort.Strings(names)
	// The first decision model in name order is the one asked (a route names one in practice).
	name := names[0]
	cl, ok := ns.file.Classifiers[name]
	if !ok {
		return "", name + ": no classifier configured"
	}
	var opts strings.Builder
	for _, k := range dms[name] {
		fmt.Fprintf(&opts, "- %s: %s\n", k, cl.Descriptions[k])
	}
	body, _ := json.Marshal(map[string]any{
		"model": cl.Model, "max_tokens": 20, "temperature": 0,
		"messages": []any{
			map[string]any{"role": "system", "content": cl.Instructions + "\nChoices:\n" + opts.String() +
				"Answer with exactly one choice name and nothing else."},
			map[string]any{"role": "user", "content": text}}})
	hr, _ := http.NewRequest("POST", strings.TrimRight(cl.URL, "/")+"/chat/completions", bytes.NewReader(body))
	hr.Header.Set("authorization", "Bearer "+s.secret(ns, cl.Key))
	hr.Header.Set("content-type", "application/json")
	resp, err := outbound.Client(30 * time.Second).Do(hr)
	if err != nil {
		return "", name + ": " + err.Error()
	}
	var r struct {
		Choices []struct {
			Message struct{ Content string } `json:"message"`
		} `json:"choices"`
	}
	json.NewDecoder(resp.Body).Decode(&r)
	resp.Body.Close()
	if len(r.Choices) > 0 {
		return strings.Trim(strings.TrimSpace(r.Choices[0].Message.Content), "`\"'. "), name
	}
	return "", name + ": no answer"
}

// ---------------------------------------------------------------- the request

// call is one client request on its way through the gateway.
type call struct {
	projectionRejected bool
	lost               *lost // the last attempt, when it gave the client nothing
	principal          *principal
	scope              string
	intent             *walletRequest
	stopHeartbeat      func()
	bound              [5]int64
	dispatched, booked bool
	left               bool // the client left before the last attempt's answer was over
	httpStatus         *int // of the last dispatched attempt; nil when no answer came back
	history            *historyCall
	// kind is the client API: "chat" (/v1/chat/completions), "responses" (/v1/responses) or
	// "embeddings" (/v1/embeddings).
	kind string
	ns   *state
	// req is the request the core routes, admits and translates: the client's body, except for a
	// Responses request the core reads into a chat request (responses_read), whose chat form it is.
	req map[string]any
	// raw is the client's Responses body as sent (passed through to a Responses target); readErr
	// is responses_read's refusal of it ({"status", "body"}), nil when it was read.
	raw     map[string]any
	readErr *coreReply
	// hints are the options of a Responses request its chat form has no place for; portable: its
	// client keeps the conversation itself.
	hints    map[string]any
	portable bool
	// These may narrow native history replay, never select a principal or an account.
	nativeCaller [3]any
	// view is what the router reads of a refused Responses request (routerView).
	view map[string]any

	route     string
	routeKey  string
	who       *who
	key       *store.Key
	keyHash   string
	requestID string
	// clientRequestID is the client's X-Request-Id ("" when none): kept on the ledger row.
	clientRequestID string
	// idemKey is the request's Idempotency-Key ("" when none), claimed before the upstream call.
	idemKey  string
	log      *reqLog
	labels   [][2]string
	now      int64
	counters []store.Counter // as admission read them (no lock)
	balance  *core.Rat       // the balance before the request, when there is one
	// streamEnd is why the streamed answer ended ("clean", "cut", "too_large"), kept on its
	// ledger row.
	streamEnd string
	// retryAfters are the status and the Retry-After seconds (0: none given) of the failed attempts.
	retryAfters [][2]int64
}

// stamped adds the reply's stamp to a reply_routed_h input or a stream's first line: the core
// writes the reply id from the request id (chatcmpl-<id>, or resp_<id> for a Responses client, whose
// answer the core writes as Responses events or a Responses answer) and created from the time: the
// gateway's own X-Request-Id and the unix second it received the request. The deployment is bound to
// the account of a kept conversation.
func (c *call) stamped(in map[string]any) map[string]any {
	in["request_id"], in["time"] = c.requestID, c.now
	if c.kind == "responses" {
		in["client"] = "responses"
	}
	if c.history != nil && c.history.bound != nil {
		in["bound"] = c.history.bound
	}
	return in
}

func randomID() string {
	var b [12]byte
	rand.Read(b[:])
	return "req_" + hex.EncodeToString(b[:])
}

// bodyLabels are the labels of the body's metadata; one that is no string is its JSON text.
func bodyLabels(req map[string]any) map[string]string {
	m := map[string]string{}
	md, _ := req["metadata"].(map[string]any)
	for k, v := range md {
		if s, ok := v.(string); ok {
			m[k] = s
		} else {
			b, _ := json.Marshal(v)
			m[k] = string(b)
		}
	}
	return m
}

// labelsOf reads labels from the body's metadata and the X-Label-<name> headers (a header wins
// over metadata of the same name), sorted by name.
func labelsOf(r *http.Request, req map[string]any) [][2]string {
	m := bodyLabels(req)
	for k, vs := range r.Header {
		lk := strings.ToLower(k)
		if strings.HasPrefix(lk, "x-label-") && len(lk) > len("x-label-") && len(vs) > 0 {
			m[lk[len("x-label-"):]] = vs[0]
		}
	}
	out := make([][2]string, 0, len(m))
	for k, v := range m {
		out = append(out, [2]string{k, v})
	}
	sort.Slice(out, func(i, j int) bool { return out[i][0] < out[j][0] })
	return out
}

// compactArgs removes whitespace from assistant tool-call arguments (key order kept): streamed
// arguments arrive as the provider wrote them, while the core compares them compactly.
func compactArgs(req map[string]any) {
	ms, _ := req["messages"].([]any)
	for _, m := range ms {
		mm, _ := m.(map[string]any)
		tcs, _ := mm["tool_calls"].([]any)
		for _, tc := range tcs {
			tm, _ := tc.(map[string]any)
			f, _ := tm["function"].(map[string]any)
			if a, ok := f["arguments"].(string); ok {
				var b bytes.Buffer
				if json.Compact(&b, []byte(a)) == nil {
					f["arguments"] = b.String()
				}
			}
		}
	}
}

// chat answers one /v1/chat/completions request, then writes its log line and metrics.
func (s *Server) chat(w http.ResponseWriter, r *http.Request) {
	sw := &statusWriter{ResponseWriter: w}
	l := &reqLog{start: time.Now()}
	defer s.finish(sw, l)
	s.chatOn(sw, r, l, "chat")
}

// responses answers one /v1/responses request (OpenAI Responses API) on the same path as chat:
// the same user resolution, admit, router and charge; the core reads it into a chat request for a
// chat target and writes the answer back as a Responses answer (responses.go).
func (s *Server) responses(w http.ResponseWriter, r *http.Request) {
	sw := &statusWriter{ResponseWriter: w}
	l := &reqLog{start: time.Now()}
	defer s.finish(sw, l)
	s.chatOn(sw, r, l, "responses")
}

func (s *Server) chatOn(w http.ResponseWriter, r *http.Request, l *reqLog, kind string) {
	// The request runs on one handle from start to end, even when a reload swaps another in.
	ns, err := s.acquire(r.Context())
	if err != nil {
		s.dbErr(w, err)
		return
	}
	defer ns.release()
	// Authentication first: an unknown bearer is refused before the body is read and before any
	// user step (auth.go).
	auth, refusal := s.authClient(r.Context(), w, ns, r)
	if auth == nil {
		l.refusal = refusal
		return
	}
	raw, err := io.ReadAll(r.Body)
	if err != nil {
		if tooLarge(err) {
			metrics.RateLimited.WithLabelValues("body").Inc()
			jsonErr(w, 413, "request_too_large", "request body larger than "+strconv.FormatInt(ns.limits.MaxBodyBytes, 10)+" bytes")
			return
		}
		jsonErr(w, 400, "invalid_request", "cannot read body")
		return
	}
	var req map[string]any
	d := json.NewDecoder(bytes.NewReader(raw))
	d.UseNumber()
	if d.Decode(&req) != nil || req == nil {
		jsonErr(w, 400, "invalid_request", "body is not a JSON object")
		return
	}
	// The boundary checks (validate.go): before admission and before any upstream call.
	bad, err := s.checkFields(r, raw, req)
	if err != nil {
		s.internalErr(w, "", "request fields not checked", err)
		return
	}
	if bad != nil {
		l.refusal = bad.Code
		bad.write(w)
		return
	}
	if len(r.Header.Values(replayHeader)) == 0 {
		compactArgs(req)
	} else {
		// Match the exact argument strings the SDK saw, before any compaction.
		w.Header().Set("Cache-Control", "no-store")
		w.Header().Set(replayStatus, "invalid")
	}
	c := &call{kind: kind, ns: ns, req: req, now: s.Now().Unix(), log: l}
	c.route, _ = req["model"].(string)
	c.requestID = randomID()
	if !s.authorize(r.Context(), w, c, r, raw, auth) {
		l.refusal = "external_authorization"
		return
	}
	if !s.historyInput(w, r, c, raw) {
		return
	}
	if c.principal == nil {
		if c.history == nil {
			c.labels = labelsOf(r, req)
		} else {
			c.labels = [][2]string{}
		}
	}
	delete(req, "metadata")
	if !s.read(w, c) {
		l.refusal = "request"
		return
	}
	// The ledger key is the gateway's own id; the client's X-Request-Id is only kept beside it
	// (client_request_id): it never deduplicates or skips a charge.
	c.clientRequestID = r.Header.Get("X-Request-Id")
	c.idemKey = r.Header.Get("Idempotency-Key")
	w.Header().Set("X-Request-Id", c.requestID)
	l.requestID, l.clientRequestID, l.route, l.stream = c.requestID, c.clientRequestID, c.route, req["stream"] == true

	// Who: a virtual key, else the body's user, else X-User-Id, else the configured default user.
	userID := ""
	if c.principal != nil {
		userID, c.routeKey = c.principal.User, ns.file.VirtualKeyRouteKey
	} else if auth.keyHash != "" {
		c.keyHash = auth.keyHash
		c.routeKey = ns.file.VirtualKeyRouteKey
	} else {
		c.routeKey = auth.bearer
		if u, ok := req["user"].(string); ok && u != "" {
			userID = u
		} else if h := r.Header.Get("X-User-Id"); h != "" {
			userID = h
		} else {
			userID = ns.file.DefaultUser
		}
	}
	ctx := r.Context()
	c.who, c.key, err = s.resolve(ctx, ns, c.keyHash, auth.key, userID)
	if err != nil {
		s.dbErr(w, err)
		return
	}
	if c.principal != nil && c.who.accountID != "" && c.who.accountID != c.principal.Account {
		jsonErr(w, 403, "access_denied", "Conflicting account binding.")
		return
	}
	l.user = c.who.userID
	if plan, ok := ns.unknownPlans[c.who.userID]; ok {
		l.refusal = "plan_unknown"
		metrics.Refusals.WithLabelValues("plan_unknown").Inc()
		planUnknown(w, 403, c.who.userID, plan)
		return
	}
	if c.key == nil && strings.HasPrefix(userID, keyUserPrefix) {
		l.refusal = "invalid_user"
		writeJSON(w, 400, errBody("invalid_request", "reserved_user_id", "user ids starting with \"key:\" are reserved", "user", nil))
		return
	}
	if c.raw != nil {
		// Pin the caller's optional subdivision before replacing it with the authorised user.
		c.nativeCaller = [3]any{c.raw["user"], c.raw["safety_identifier"], r.Header.Values("X-User-Id")}
	}
	if c.key != nil {
		// With a virtual key the user is the key's: the end user the provider receives is the
		// key's user id, whatever the client sent. The end-user members are the only members the
		// gateway sets: user always, and safety_identifier when the client sent one, so that both
		// name the same end user (the core refuses two different ones).
		for _, m := range []map[string]any{req, c.raw, c.req} {
			if m == nil {
				continue
			}
			m["user"] = c.who.userID
			if _, ok := m["safety_identifier"]; ok {
				m["safety_identifier"] = c.who.userID
			}
		}
	}
	if c.key != nil && (c.key.LastUsedAt == nil || *c.key.LastUsedAt < c.now-60) {
		if err := s.Store.TouchKey(ctx, c.key.ID, c.now); err != nil {
			slog.Warn("key last use not recorded", "key", c.key.ID, "err", err)
		}
	}

	// What the core needs to admit: counters of the user and its account, the balance, the last
	// 60 s. Read without a lock: nothing is reserved for a request in flight (docs/REFERENCE.md).
	if !s.restore(w, r, c) {
		return
	}
	req = c.req
	if c.view != nil {
		req = c.view
	}
	var balance any
	var requests, tokens int64
	if c.counters, err = s.countersOf(ctx, c.who, c.now); err != nil {
		s.dbErr(w, err)
		return
	}
	counters := []map[string]any{}
	for _, x := range c.counters {
		counters = append(counters, map[string]any{"scope": x.Window.Scope, "limit": x.Window.Limit,
			"start": x.Window.Start, "spent": x.Spent})
	}
	if c.who.userID != "" {
		if bo := c.who.balanceOwner(); bo != nil && ns.wallet == nil {
			b, ok, err := s.Store.Balance(ctx, *bo)
			if err != nil {
				s.dbErr(w, err)
				return
			}
			if ok {
				balance, c.balance = b, &b
			}
		}
		if requests, tokens, err = s.Store.Recent(ctx, c.who.userID, c.now-60); err != nil {
			s.dbErr(w, err)
			return
		}
	}

	streaming := req["stream"] == true && kind != "embeddings"
	if streaming {
		ok, limit := s.guard.openStream(c.who.userID, ns.limits)
		if !ok {
			l.refusal = "too_many_streams"
			metrics.Streams.WithLabelValues("refused").Inc()
			msg := "too many concurrent streams for this user (max " + strconv.Itoa(ns.limits.MaxStreamsPerUser) + ")"
			if limit == "streams_global" {
				msg = "too many concurrent streams on this gateway (max " + strconv.Itoa(ns.limits.MaxStreams) + ")"
			}
			tooMany(w, limit, msg, 1)
			return
		}
		defer s.guard.closeStream(c.who.userID)
	}
	tc := time.Now()
	answer, cname := s.classifierAnswer(ns, c.route, req)
	if cname != "" {
		l.upstream += time.Since(tc)
	}
	if ns.wallet != nil {
		defer s.closeSettlement(c)
	}
	attempts := []map[string]any{}
	var rnd [4]byte
	rand.Read(rnd[:])
	random := binary.BigEndian.Uint32(rnd[:])
	for step := 0; step < 50; step++ {
		rows, err := s.healthRows(ctx, c.now)
		if err != nil {
			s.dbErr(w, err)
			return
		}
		q := map[string]any{"secret": ns.stateSecret, "key": c.routeKey,
			"request": req, "attempts": attempts, "health": rows, "now": c.now, "random": random}
		if answer != "" {
			q["classifier"] = answer
		}
		if step == 0 {
			// The key's own limits: the core's admit for the key's limit user (keys.go).
			refused, err := s.keyAdmit(ctx, w, c, q)
			if err != nil {
				s.internalErr(w, c.requestID, "admission of the key failed", err)
				return
			}
			if refused {
				return
			}
		}
		var a admitAnswer
		err = ns.h.RunJSON(c.admitCmd(), map[string]any{"route_query": q, "user": c.who.ref,
			"counters": counters, "balance": balance, "requests": requests, "tokens": tokens}, &a)
		if err != nil {
			s.internalErr(w, c.requestID, "admission failed", err)
			return
		}
		switch {
		case a.InvalidConfig != nil:
			s.internalErr(w, c.requestID, "admission failed: the config section was refused", errors.New(string(a.InvalidConfig)))
			return
		case a.InvalidBilling != nil:
			s.internalErr(w, c.requestID, "admission failed: the billing section was refused", errors.New(string(a.InvalidBilling)))
			return
		case a.Refused != nil:
			s.replyRefusal(w, c, a.Refused, false)
			return
		case a.Admitted == nil:
			jsonErr(w, 500, "gateway", "The gateway could not decide whether to admit this request.")
			return
		}
		dd := a.Admitted.Decision
		var t *target
		switch {
		case dd.Fail != nil && kind == "embeddings" && step == 0:
			// No target serves embeddings on this route: the core's reason for the route's own
			// target (embeddings_routed_h's 400, e.g. a model without embeddings), else the failure.
			if out, ok := s.embeddingsWhy(c, q, counters, balance, requests, tokens); ok {
				l.refusal = "embeddings_unsupported_by_target"
				st, body := core.Reply(out)
				w.Header().Set("content-type", "application/json")
				w.WriteHeader(st)
				io.WriteString(w, body)
				return
			}
			fallthrough
		case dd.Fail != nil:
			slog.Warn("route failed", "request_id", c.requestID, "route", c.route, "status", dd.Fail.Status, "classifier", cname)
			s.routeFailed(w, c, dd.Fail.Status, dd.Fail.Body, false, rows)
			return
		case dd.Send != nil:
			t = dd.Send
		case dd.Retry != nil:
			t = dd.Retry
		case dd.Next != nil:
			t = &dd.Next.Target
		default:
			jsonErr(w, 500, "gateway", "The gateway could not decide where to send this request.")
			return
		}
		if !s.bindTarget(w, c, t) {
			return
		}
		att, done := s.attempt(ctx, w, c, t, streaming)
		if done {
			return
		}
		if !s.mayRetry(c) {
			s.routeFailed(w, c, 0, nil, true, nil)
			return
		}
		attempts = append(attempts, att)
	}
	jsonErr(w, 500, "gateway", "too many routing steps")
}

func (s *Server) attempt(ctx context.Context, w http.ResponseWriter, c *call, t *target, streaming bool) (map[string]any, bool) {
	reqOut, passes, err := s.prepare(c, t, streaming)
	if err != nil {
		s.internalErr(w, c.requestID, "translating the request failed", err)
		return nil, true
	}
	if !strings.HasPrefix(reqOut, "/") {
		if c.kind == "responses" {
			c.log.refusal = "unsupported_for_target"
		}
		st, body := core.Reply(reqOut)
		writeReply(w, &coreReply{Status: st, Body: json.RawMessage(body)})
		return nil, true
	}
	path, body, _ := strings.Cut(reqOut, "\n")
	if c.log.attempts == 0 && c.idemKey != "" && !s.claimIdempotency(w, c) {
		return nil, true
	}
	if !s.beginSettlement(ctx, w, c, t, body) {
		c.log.refusal = "settlement"
		return nil, true
	}
	c.log.deployment = t.Deployment
	c.log.attempts++
	c.lost, c.projectionRejected = nil, false
	if streaming {
		return s.streamAttempt(ctx, w, c, t, path, body, passes)
	}
	return s.sendAttempt(ctx, w, c, t, path, body, passes)
}

// sendAttempt sends one non-streamed attempt. done=false: it failed and the attempt goes back to
// the router. An answer the gateway cannot use (cut off, not JSON, larger than the cap, one the core
// refuses) is an upstream failure: no byte of it reaches the client, and the router may try the
// next target. passes: the answer goes on as the target wrote it.
func (s *Server) sendAttempt(ctx context.Context, w http.ResponseWriter, c *call, t *target, path, body string, passes bool) (map[string]any, bool) {
	t0 := time.Now()
	actx, cancel := attemptContext(ctx, c.ns.limits, c.ns.limits.UpstreamTimeoutSecs)
	c.dispatched, c.httpStatus = true, nil
	resp, err := s.openProvider(actx, c.ns, t.Provider, t.Key, path, body, t.credential)
	c.answered(resp, err)
	var st int
	var rb []byte
	var hdr http.Header
	answered := err == nil
	if answered {
		st, hdr = resp.StatusCode, resp.Header
		rb, err = readCapped(resp.Body, maxUpstreamBody())
		resp.Body.Close()
	}
	cancel()
	took := time.Since(t0)
	var a wholeAnswer
	if err != nil {
		a.Lost, err = s.fault(c, t, st, faultOf(ctx, err, answered), nil, err)
	} else {
		a, err = s.answer(c, t, st, rb, passes)
	}
	if err != nil {
		s.internalErr(w, c.requestID, "translating the answer failed", err)
		return nil, true
	}
	if a.Lost != nil {
		return s.fail(c, t, a.Lost, hdr, took, "nonstream")
	}
	c.log.upstream += took
	metrics.Upstream.WithLabelValues(t.Deployment, "nonstream", "ok").Observe(took.Seconds())
	// The charge of the whole answer with the client's request: an answer without usage, or with
	// usage the provider wrote wrong, is charged by the core's estimate (the record and the
	// X-Provant-Charge-Estimated header name the parts estimated).
	if c.history != nil {
		if ctx.Err() != nil {
			jsonErr(w, 502, "gateway", "response incomplete")
			return nil, true
		}
		c.history.save(a.Turn)
	}
	if c.intent != nil {
		ctx = context.WithoutCancel(ctx)
	}
	lh, errMsg := s.charge(ctx, c, t, map[string]any{"response": json.RawMessage(rb)}, false)
	s.record(t.Deployment, false, 0, took.Milliseconds()) // the target answered usably
	switch {
	case errMsg == "database":
		// The charge did not commit (the store failed or its deadline passed): the answer is not
		// served uncharged.
		s.dbErr(w, errors.New("charge commit"))
		return nil, true
	case lh != nil:
		if c.principal == nil {
			setLedgerHeaders(w.Header(), lh)
		}
		if c.keyHash != "" { // a virtual key may be an end user's
			w.Header().Del("X-Provant-Cost")
		}
		c.log.cost, c.log.charge, c.log.unit = lh.Cost.Decimal(), lh.Charge.Decimal(), unitName(lh.Unit)
	default:
		c.log.chargeErr = errMsg
		chargeFailure(c, t, errMsg)
		s.preHeaders(w.Header(), c, t)
		if c.history != nil || c.intent != nil {
			jsonErr(w, 500, "gateway", "charge failed")
			return nil, true
		}
		w.Header().Set("X-Provant-Charge-Error", errMsg)
	}
	hide(w.Header(), a.Hide)
	w.Header().Set("content-type", "application/json")
	w.WriteHeader(a.Status)
	c.send(w, t, a.Body)
	return nil, true
}

// Large lib streams reuse much more of Lean's thread-local allocator working set
// if successive steps stay on one OS thread. Bound the threads even when clients
// stall, and never queue a request for affinity: the core supports migration.
var streamPins = make(chan struct{}, max(2, runtime.GOMAXPROCS(0)/2))

// runOut reads what a provider still sends after its last event, out of the client's way: it may close
// the answer seconds later, and only a connection read to its end serves another request.
func runOut(body io.Reader, release func()) {
	defer time.AfterFunc(15*time.Second, release).Stop()
	io.Copy(io.Discard, io.LimitReader(body, 64<<10))
	release()
}

// streamAttempt streams one deployment through a core session. done=false means it failed before
// anything reached the client, and the returned attempt goes back to the router.
//
// The gateway keeps no copy of the stream: each piece read from the provider goes to the session,
// and what the session answers goes to the client. The session says when the answer begins and what
// ends it. Whatever ended it, the session's report (the usage the provider reported, the content
// bytes forwarded, its phase) is charged with the client's request: a side the provider did not
// report is estimated by the core. The answer's closing event is given only once the charge is known.
func (s *Server) streamAttempt(ctx context.Context, w http.ResponseWriter, c *call, t *target, path, body string, passes bool) (map[string]any, bool) {
	cs, first, err := s.openEdge(c, t, passes)
	if err != nil {
		s.internalErr(w, c.requestID, "opening the stream session failed", err)
		return nil, true
	}
	defer cs.Close()
	if _, _, final := core.ParseStep(first); final != "" {
		if passes {
			s.internalErr(w, c.requestID, "opening the stream session failed", errors.New(final[:min(len(final), 500)]))
			return nil, true
		}
		st, b := core.Reply(final)
		w.Header().Set("content-type", "application/json")
		w.WriteHeader(st)
		io.WriteString(w, b)
		return nil, true
	}
	t0 := time.Now()
	lim := c.ns.limits
	// Always watch the first byte and gaps between bytes. Only the whole-stream
	// deadline (stream_max_seconds) is disabled by liveness_only.
	// The call to the provider ends with the client's request, unless the answer is whole by then (runOut).
	pctx, hangUp := context.WithCancel(context.WithoutCancel(ctx))
	follows := context.AfterFunc(ctx, hangUp)
	sctx, cancel, watchdog := streamContext(pctx, lim)
	release := func() { cancel(); hangUp() }
	defer func() { release() }()
	metrics.StreamsActive.Inc()
	defer metrics.StreamsActive.Dec()
	lose := func(f *lost, err error, hdr http.Header) (map[string]any, bool) {
		metrics.Streams.WithLabelValues("failed").Inc()
		if err != nil {
			s.internalErr(w, c.requestID, "reading the provider's failure failed", err)
			return nil, true
		}
		return s.fail(c, t, f, hdr, time.Since(t0), "stream")
	}
	c.dispatched, c.httpStatus = true, nil
	resp, err := s.openProvider(sctx, c.ns, t.Provider, t.Key, path, body, t.credential)
	c.answered(resp, err)
	if err != nil {
		err = deadlineOf(sctx, err)
		f, err := s.fault(c, t, 0, faultOf(ctx, err, false), nil, err)
		return lose(f, err, nil)
	}
	release = func() { cancel(); hangUp(); resp.Body.Close() }
	if resp.StatusCode != 200 {
		fault := "status"
		rb, err := readCapped(resp.Body, maxUpstreamBody())
		if err != nil {
			err = deadlineOf(sctx, err)
			fault = faultOf(ctx, err, true)
		}
		f, err := s.fault(c, t, resp.StatusCode, fault, rb, err)
		return lose(f, err, resp.Header)
	}
	fl, _ := w.(http.Flusher)
	var st edgeStep
	started, gone := false, false
	feed := func(line map[string]any) error {
		var err error
		if st, err = edgeLine(cs, line); err != nil {
			slog.Error("stream session failed", "request_id", c.requestID, "err", err)
			st = edgeStep{Over: "cut"}
			return err
		}
		if len(st.Out) == 0 || gone {
			return nil
		}
		if !started {
			started = true
			h := w.Header()
			h.Set("content-type", "text/event-stream")
			if c.history == nil || c.history.replay == "" {
				h.Set("cache-control", "no-cache")
			}
			s.preHeaders(h, c, t)
			hide(h, st.Hide)
			w.WriteHeader(200)
		}
		if c.send(w, t, st.Out) != nil {
			gone = true
			cancel() // the client left: the provider is not read on; what was forwarded is charged
		} else if fl != nil {
			fl.Flush()
		}
		return nil
	}
	buf := make([]byte, 32<<10)
	// Try once, after 512 KiB of provider input. Keep the lock local to
	// this goroutine, not the stream API (Close may run on another one).
	untilPin := 512 << 10
	for st.Lost == nil && st.Over == "" {
		watchdog.Reset(secs(lim.StreamIdleSecs))
		n, rerr := resp.Body.Read(buf)
		if n > 0 {
			if untilPin > 0 {
				untilPin -= n
				if untilPin <= 0 && s.Core.Mode() == "lib" {
					select {
					case streamPins <- struct{}{}:
						runtime.LockOSThread()
						defer func() {
							runtime.UnlockOSThread()
							<-streamPins
						}()
					default:
					}
				}
			}
			feed(map[string]any{"bytes": buf[:n]})
		}
		if rerr != nil && st.Lost == nil && st.Over == "" {
			end := "clean"
			if rerr != io.EOF || ctx.Err() != nil {
				rerr = deadlineOf(sctx, rerr)
				end = faultOf(ctx, rerr, true)
				if gone { // a write failed: the request's context may not have ended yet
					end = "gone"
				}
				c.left = end == "gone" && !s.cutting.Load()
				slog.Warn("provider stream cut", "request_id", c.requestID, "deployment", t.Deployment, "err", rerr)
			}
			feed(map[string]any{"end": end})
			break
		}
	}
	if st.Over == "clean" && follows() {
		go runOut(resp.Body, release)
		release = func() {}
	}
	release()
	if st.Lost != nil {
		return lose(st.Lost, nil, resp.Header)
	}
	took := time.Since(t0)
	c.log.upstream += took
	s.record(t.Deployment, false, 0, took.Milliseconds())
	metrics.Upstream.WithLabelValues(t.Deployment, "stream", "ok").Observe(took.Seconds())
	metrics.Streams.WithLabelValues(st.Over).Inc()
	if st.Over != "clean" {
		slog.Warn("stream ended before its answer was complete", "request_id", c.requestID, "deployment", t.Deployment, "why", st.Why)
	}
	c.streamEnd, c.log.streamEnd = st.Over, st.Over
	c.projectionRejected = st.Why == "refused"
	if c.history != nil {
		c.history.save(st.Turn)
	}
	if c.projectionRejected && c.intent == nil {
		return nil, true // the report counts what the client was not given: never a debit
	}
	// Its headers are gone, so the charge is in the ledger and the webhooks only.
	lh, errMsg := s.chargeStream(ctx, c, t, cs)
	settled := "booked"
	switch {
	case lh != nil:
	case errMsg == "no_answer":
		settled = "nothing"
	default:
		settled = "failed"
		if started && !c.projectionRejected {
			chargeFailure(c, t, errMsg)
		}
	}
	feed(map[string]any{"settled": settled})
	switch {
	case started:
	case errMsg == "database":
		s.dbErr(w, errors.New("charge commit")) // nothing written yet: refused, not served uncharged
	default:
		s.internalErr(w, c.requestID, "charge failed", errors.New(errMsg))
	}
	return nil, true
}

// chargeStream charges a stream at its end: the report the session gives now (the usage the
// provider reported, the content bytes forwarded, the phase) with the client's request, through
// charge. A context that ended with the client or a deadline does not stop the charge.
func (s *Server) chargeStream(ctx context.Context, c *call, t *target, cs *core.Stream) (*ledgerHeaders, string) {
	rep, err := cs.Report()
	if err != nil {
		slog.Error("stream usage report failed", "request_id", c.requestID, "err", err)
		c.log.chargeErr = "core"
		return nil, "core"
	}
	lh, errMsg := s.charge(context.WithoutCancel(ctx), c, t, map[string]any{"report": rep}, true)
	if lh != nil {
		c.log.cost, c.log.charge, c.log.unit = lh.Cost.Decimal(), lh.Charge.Decimal(), unitName(lh.Unit)
	} else {
		c.log.chargeErr = errMsg
	}
	return lh, errMsg
}

// ---------------------------------------------------------------- charge

// charge asks the core for the charge record of the answer and runs it through the ledger. It
// answers the headers ledger_step returned, or why there are none: "no_answer" (the core's
// noAnswer: the provider answered no content, nothing is charged and nothing counted),
// "charge_error" (the core refused the charge), "core" or "database" (it did not commit).
//
// The answer is the provider's whole answer ({"response": ...}) or a stream session's report
// ({"report": ...}, asked at the stream's end), always with the client's request (c.req: on
// /v1/responses the chat request responses_read made, the one admitted and routed). The
// provider's counts win; a side it did not report is the core's estimate (input from the
// request's text, output from the content bytes forwarded, both by the model's bytes_per_token),
// and the record then says estimated and estimated_parts. The gateway does no arithmetic of its
// own on it.
func (s *Server) charge(ctx context.Context, c *call, t *target, answer map[string]any, stream bool) (*ledgerHeaders, string) {
	in := map[string]any{"user": c.who.ref,
		"route": c.route, "deployment": t.Deployment, "request_id": c.requestID, "time": c.now,
		"labels": c.labels, "request": c.req}
	for k, v := range answer {
		in[k] = v
	}
	out, err := c.ns.h.Run("charge_h", in)
	if err != nil {
		slog.Error("charge failed", "request_id", c.requestID, "err", err)
		return nil, "core"
	}
	var a struct {
		Charged     json.RawMessage `json:"charged"`
		ChargeError json.RawMessage `json:"charge_error"`
	}
	json.Unmarshal([]byte(out), &a)
	if a.Charged == nil {
		var why string
		json.Unmarshal(a.ChargeError, &why)
		if strings.HasSuffix(why, "UsageError.noAnswer)") {
			return nil, "no_answer" // no content reached the client: not charged
		}
		slog.Error("charge refused", "request_id", c.requestID, "charge_error", string(a.ChargeError))
		return nil, "charge_error"
	}
	var est struct {
		Parts []string `json:"estimated_parts"`
	}
	json.Unmarshal(a.Charged, &est)
	keyRec, err := s.keyCharge(c, in)
	if err != nil {
		slog.Error("charge for the key's own limits failed", "request_id", c.requestID, "err", err)
		return nil, "charge_error"
	}
	keyID := ""
	if c.key != nil {
		keyID = c.key.ID
	}
	end := ""
	if stream {
		end = c.streamEnd
	}
	lh, err := s.chargeLedger(ctx, c, a.Charged, c.now, end, keyID, c.clientRequestID, keyRec, c.completedTurn())
	if err != nil {
		slog.Error("charge not committed to the ledger", "request_id", c.requestID, "err", err)
		return nil, "database"
	}
	lh.Estimated = est.Parts
	for _, p := range est.Parts {
		metrics.EstimatedCharges.WithLabelValues(p).Inc()
	}
	c.log.estimated = strings.Join(est.Parts, ",")
	return lh, ""
}

// chargeFailure counts an answer whose content reached the client and whose charge did not commit
// (charge_failed) or was refused by the core (charge_refused), with its ERROR log line. A charge
// the core answers noAnswer (no content) is not one: nothing was served.
func chargeFailure(c *call, t *target, errMsg string) {
	switch errMsg {
	case "", "no_answer":
	case "charge_error":
		unbilled(c, t, "charge_refused")
	default:
		unbilled(c, t, "charge_failed")
	}
}

// preHeaders are the headers known before the answer (all a stream gets): the deployment, the
// user, and the tightest window and the balance before the request, from the core's usage_view.
func (s *Server) preHeaders(h http.Header, c *call, t *target) {
	if c.principal != nil {
		return
	}
	h.Set("X-Provant-Deployment", t.Deployment)
	if c.who.userID == "" {
		return
	}
	h.Set("X-Provant-User", c.who.userID)
	a, err := s.usageView(c.ns, c.who.ref, c.counters, c.balance, c.now)
	if err != nil || a.Viewed == nil {
		return
	}
	setTightest(h, a.Viewed.Tightest)
	if a.Viewed.Balance != nil {
		h.Set("X-Provant-Balance-Remaining", a.Viewed.Balance.Exact())
	}
}
