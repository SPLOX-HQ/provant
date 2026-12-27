package gateway

import (
	"bytes"
	"context"
	"encoding/csv"
	"encoding/json"
	"errors"
	"fmt"
	"log/slog"
	"net/http"
	"runtime"
	"sort"
	"strconv"
	"strings"
	"sync"
	"time"

	"github.com/SPLOX-HQ/provant/internal/core"
	"github.com/SPLOX-HQ/provant/internal/envint"
	"github.com/SPLOX-HQ/provant/internal/metrics"
	"github.com/SPLOX-HQ/provant/internal/store"
)

// admin guards one admin operation: an admin token with the operation's scope (read for reads,
// write for mutations), within the token's call rate. A call the in-process MCP server makes has
// its actor on the request's context already (no HTTP client can set it) and was checked there.
func (s *Server) admin(op adminOp, f http.HandlerFunc) http.HandlerFunc {
	scope := "read"
	if op.Mutating {
		scope = "write"
	}
	return func(w http.ResponseWriter, r *http.Request) {
		t0 := time.Now()
		sw := &statusWriter{ResponseWriter: w}
		defer func() {
			metrics.AdminRequests.WithLabelValues(op.ID, strconv.Itoa(sw.code())).Inc()
			a := actorOf(r.Context())
			tok := ""
			if a != nil {
				tok = a.tokenID
			}
			slog.Info("admin", "op", op.ID, "token_id", tok, "status", sw.code(), "duration_ms", time.Since(t0).Milliseconds(),
				"request_id", r.Header.Get("X-Request-Id"))
		}()
		if a := actorOf(r.Context()); a != nil {
			if !a.scopes[scope] {
				jsonErr(sw, 403, "permission", "this admin token has no "+scope+" scope")
				return
			}
			f(sw, r)
			return
		}
		t := s.authAdmin(sw, r, "admin", scope)
		if t == nil {
			return
		}
		if !s.guard.allowAdmin(t.id, s.state().limits, time.Now()) {
			tooMany(sw, "admin_rate", "admin API rate limit of this token reached", 1)
			return
		}
		f(sw, r.WithContext(withActor(r.Context(), tokenActor(t, "admin:"+t.id))))
	}
}

// docShapes are the shapes of the rows of the admin API.
var docShapes = map[string]*shape{"users": userShape, "accounts": accountShape}

func readBody(r *http.Request) (map[string]any, error) {
	d := json.NewDecoder(http.MaxBytesReader(nil, r.Body, 1<<20))
	d.UseNumber()
	var m map[string]any
	if err := d.Decode(&m); err != nil || m == nil {
		return nil, errBadBody
	}
	return m, nil
}

type adminError string

func (e adminError) Error() string { return string(e) }

const errBadBody = adminError("body must be a JSON object")

// putDoc creates (POST), replaces (PUT) or merges (PATCH) a user or account. The resulting billing
// section is checked by the core before it is stored.
func (s *Server) putDoc(w http.ResponseWriter, r *http.Request, kind, id string, merge bool) {
	ctx := r.Context()
	body, err := readBody(r)
	if err != nil {
		jsonErr(w, 400, "invalid_request", err.Error())
		return
	}
	if id == "" {
		id, _ = body["id"].(string)
		if id == "" {
			jsonErr(w, 400, "invalid_request", "id is required")
			return
		}
	}
	if ok, err := fits(s.Core, "value", id); err != nil {
		s.internalErr(w, "", "admin request failed", err)
		return
	} else if !ok {
		jsonErr(w, 400, "invalid_request", "id: at most 256 bytes of UTF-8 without control characters")
		return
	}
	if kind == "users" && strings.HasPrefix(id, keyUserPrefix) {
		// key:<key id> is the user a key's own limits are counted as (keys.go): no user may be one
		writeJSON(w, 400, errBody("invalid_request", "reserved_user_id",
			`id: user ids starting with "key:" are reserved for the limits of virtual keys`, "id", nil))
		return
	}
	delete(body, "id")
	existing, err := s.Store.GetDoc(ctx, kind, id)
	if err != nil {
		s.internalErr(w, "", "admin request failed", err)
		return
	}
	if r.Method == "POST" && existing != nil {
		jsonErr(w, 409, "conflict", kind[:len(kind)-1]+" "+id+" exists")
		return
	}
	if (r.Method == "PATCH" || r.Method == "PUT") && existing == nil && merge {
		jsonErr(w, 404, "not_found", kind[:len(kind)-1]+" "+id+" not found")
		return
	}
	doc := map[string]any{}
	if merge && existing != nil {
		doc = docMap(existing.Doc)
	}
	keys := make([]string, 0, len(body))
	for k := range body {
		keys = append(keys, k)
	}
	sort.Strings(keys) // the first unknown field named is always the same one
	for _, k := range keys {
		v := body[k]
		if docShapes[kind].must[k] == nil && docShapes[kind].may[k] == nil {
			jsonErr(w, 400, "invalid_request", "unknown field "+k)
			return
		}
		if v == nil {
			delete(doc, k)
		} else {
			doc[k] = v
		}
	}
	now := s.Now().Unix()
	if _, ok := doc["anchor"]; !ok {
		// Rolling windows are laid from the anchor: by default the moment the row was created.
		if existing != nil {
			doc["anchor"] = existing.CreatedAt
		} else {
			doc["anchor"] = now
		}
	}
	b, _ := json.Marshal(doc)
	if why := docShapes[kind].problems(b); why != "" {
		jsonErr(w, 400, "invalid_request", why)
		return
	}
	if err := s.changeBilling(ctx, &override{kind: kind, id: id, doc: doc}, func() error {
		return s.Store.PutDoc(ctx, kind, id, b, now)
	}); err != nil {
		writeChangeErr(w, err, "")
		return
	}
	status := 200
	if existing == nil {
		status = 201
	}
	out := map[string]any{"id": id}
	for k, v := range doc {
		out[k] = v
	}
	writeJSON(w, status, out)
}

// writeChangeErr answers a refused or failed billing change: the core's refusal (400), a row not
// found (404, notFound), or a database error (500).
func writeChangeErr(w http.ResponseWriter, err error, notFound string) {
	if ce, ok := err.(*ConfigError); ok {
		if ce.Problem != "" {
			writeJSON(w, 400, map[string]any{"error": map[string]any{"type": ce.Kind, "message": ce.Error(),
				"core": map[string]any{"path": ce.Path, "problem": ce.Problem}}})
			return
		}
		jsonErr(w, 400, "invalid_billing", err.Error())
		return
	}
	if errors.Is(err, errNotFound) {
		jsonErr(w, 404, "not_found", notFound)
		return
	}
	slog.Error("admin request failed", "err", err)
	jsonErr(w, 500, "gateway", "The gateway could not answer this request.")
}

func (s *Server) listDocs(w http.ResponseWriter, r *http.Request, kind string) {
	docs, err := s.Store.ListDocs(r.Context(), kind)
	if err != nil {
		s.internalErr(w, "", "admin request failed", err)
		return
	}
	data := []any{}
	for _, d := range docs {
		m := docMap(d.Doc)
		m["id"], m["created_at"], m["source"] = d.ID, d.CreatedAt, "database"
		data = append(data, m)
	}
	fileRows := copyMap(s.state().billing[kind])
	ids := make([]string, 0, len(fileRows))
	for id := range fileRows {
		ids = append(ids, id)
	}
	sort.Strings(ids)
	for _, id := range ids {
		m := copyMap(fileRows[id])
		m["id"], m["source"] = id, "config"
		data = append(data, m)
	}
	writeJSON(w, 200, map[string]any{"data": data})
}

func (s *Server) getDoc(w http.ResponseWriter, r *http.Request, kind string) {
	id := r.PathValue("id")
	d, err := s.Store.GetDoc(r.Context(), kind, id)
	if err != nil {
		s.internalErr(w, "", "admin request failed", err)
		return
	}
	if d == nil {
		if m, ok := copyMap(s.state().billing[kind])[id].(map[string]any); ok {
			m = copyMap(m)
			m["id"], m["source"] = id, "config"
			writeJSON(w, 200, m)
			return
		}
		jsonErr(w, 404, "not_found", kind[:len(kind)-1]+" "+id+" not found")
		return
	}
	m := docMap(d.Doc)
	m["id"], m["created_at"], m["source"] = d.ID, d.CreatedAt, "database"
	writeJSON(w, 200, m)
}

func (s *Server) deleteDoc(w http.ResponseWriter, r *http.Request, kind string) {
	ctx := r.Context()
	id := r.PathValue("id")
	if err := s.changeBilling(ctx, &override{kind: kind, id: id}, func() error {
		ok, err := s.Store.DeleteDoc(ctx, kind, id)
		if err == nil && !ok {
			err = errNotFound
		}
		return err
	}); err != nil {
		writeChangeErr(w, err, kind[:len(kind)-1]+" "+id+" not found")
		return
	}
	writeJSON(w, 200, map[string]any{"deleted": id})
}

// ---------------------------------------------------------------- balances

// ownerOf reads "user:x", "account:y" or a bare user id.
func ownerOf(s string) (store.Owner, bool) {
	if o, ok := store.OwnerOf(s); ok {
		return o, true
	}
	if s == "" || strings.Contains(s, ":") {
		return store.Owner{}, false
	}
	return store.Owner{Scope: "user", ID: s}, true
}

// credit applies a top-up or adjustment through the core's ledger_step (balance_op), once per op_id.
func (s *Server) credit(w http.ResponseWriter, r *http.Request) {
	if s.state().wallet != nil {
		jsonErr(w, 409, "external_settlement", "The wallet is managed externally.")
		return
	}
	owner, ok := ownerOf(r.PathValue("owner"))
	if !ok {
		jsonErr(w, 400, "invalid_request", "owner must be user:<id>, account:<id> or a user id")
		return
	}
	body, err := readBody(r)
	if err != nil {
		jsonErr(w, 400, "invalid_request", err.Error())
		return
	}
	opID, _ := body["op_id"].(string)
	if opID == "" {
		jsonErr(w, 400, "invalid_request", "op_id is required")
		return
	}
	raw, _ := json.Marshal(body["amount"])
	amount, ok := core.ParseAmount(raw)
	if !ok {
		jsonErr(w, 400, "invalid_request", "amount must be a number or {num, den} in the billing unit")
		return
	}
	ns, err := s.acquire(r.Context())
	if err != nil {
		s.internalErr(w, "", "admin request failed", err)
		return
	}
	defer ns.release()
	applied, bal, err := s.balanceOp(r.Context(), ns, opID, owner, amount)
	if err != nil {
		s.internalErr(w, "", "admin request failed", err)
		return
	}
	out := map[string]any{"owner": owner.Key(), "op_id": opID, "applied": applied,
		"balance": bal.Decimal(), "balance_exact": bal}
	writeJSON(w, 200, out)
}

func (s *Server) getBalance(w http.ResponseWriter, r *http.Request) {
	owner, ok := ownerOf(r.PathValue("owner"))
	if !ok {
		jsonErr(w, 400, "invalid_request", "owner must be user:<id>, account:<id> or a user id")
		return
	}
	b, found, err := s.Store.Balance(r.Context(), owner)
	if err != nil {
		s.internalErr(w, "", "admin request failed", err)
		return
	}
	if !found {
		b = core.Rat{Num: "0", Den: "1"}
	}
	writeJSON(w, 200, map[string]any{"owner": owner.Key(), "balance": b.Decimal(), "balance_exact": b,
		"unit": s.unitJSON()})
}

func (s *Server) unitJSON() json.RawMessage {
	b, _ := json.Marshal(s.state().billing["unit"])
	return b
}

// ---------------------------------------------------------------- usage

// usage is the core's usage_view of a user at now (or ?at=): every window of the user and its
// account with spent, amount, overdraft and remaining, the tightest, and the balance of a prepaid
// plan. The body is the core's usage_viewed object, with now, plan, account and unit beside it.
func (s *Server) usage(w http.ResponseWriter, r *http.Request) {
	ctx := r.Context()
	ns, err := s.acquire(ctx)
	if err != nil {
		s.internalErr(w, "", "admin request failed", err)
		return
	}
	defer ns.release()
	id := r.PathValue("id")
	wo, _, err := s.resolve(ctx, ns, "", nil, id)
	if err != nil {
		s.internalErr(w, "", "admin request failed", err)
		return
	}
	if wo.user == nil {
		jsonErr(w, 404, "not_found", "user "+id+" not found")
		return
	}
	if plan, ok := ns.unknownPlans[id]; ok {
		planUnknown(w, 409, id, plan)
		return
	}
	now := s.Now().Unix()
	if t := r.URL.Query().Get("at"); t != "" {
		v, ok := parseTime(t)
		if !ok {
			jsonErr(w, 400, "invalid_request", "at must be a time: seconds since 1970, a date or RFC 3339")
			return
		}
		now = v
	}
	counters, err := s.countersOf(ctx, wo, now)
	if err != nil {
		s.internalErr(w, "", "admin request failed", err)
		return
	}
	var bal *core.Rat
	if bo := wo.balanceOwner(); bo != nil {
		b, ok, err := s.Store.Balance(ctx, *bo)
		if err != nil {
			s.internalErr(w, "", "admin request failed", err)
			return
		}
		if ok {
			bal = &b
		}
	}
	a, err := s.usageView(ns, wo.ref, counters, bal, now)
	if err != nil {
		s.internalErr(w, "", "admin request failed", err)
		return
	}
	if a.Viewed == nil {
		if a.Unknown != nil {
			jsonErr(w, 409, "invalid_request", "user "+id+" has a limit with no window at "+strconv.FormatInt(now, 10))
			return
		}
		jsonErr(w, 500, "gateway", "the user's usage could not be computed from the billing section")
		return
	}
	plan, _ := wo.user["plan"].(string)
	out := map[string]any{"user": a.Viewed.User, "plan": plan, "account": nil, "now": now, "unit": s.unitJSON(),
		"windows": a.Viewed.Windows, "tightest": a.Viewed.Tightest, "balance": a.Viewed.Balance}
	if a.Viewed.Windows == nil {
		out["windows"] = []windowUse{}
	}
	if wo.accountID != "" {
		out["account"] = wo.accountID
	}
	writeJSON(w, 200, out)
}

// ---------------------------------------------------------------- reports

// parseTime reads unix seconds, RFC 3339 or YYYY-MM-DD (UTC).
func parseTime(v string) (int64, bool) {
	if n, err := strconv.ParseInt(v, 10, 64); err == nil {
		return n, true
	}
	if t, err := time.Parse(time.RFC3339, v); err == nil {
		return t.Unix(), true
	}
	if t, err := time.Parse("2006-01-02", v); err == nil {
		return t.Unix(), true
	}
	return 0, false
}

func (s *Server) period(r *http.Request) (int64, int64, bool) {
	q := r.URL.Query()
	from, to := int64(0), s.Now().Unix()+1
	if v := q.Get("from"); v != "" {
		var ok bool
		if from, ok = parseTime(v); !ok {
			return 0, 0, false
		}
	}
	if v := q.Get("to"); v != "" {
		var ok bool
		if to, ok = parseTime(v); !ok {
			return 0, 0, false
		}
	}
	return from, to, true
}

// report sums cost (USD) and charge (the unit) by user, account, plan, model, route, deployment,
// key, day or a label, over [from, to).
func (s *Server) report(w http.ResponseWriter, r *http.Request) {
	by := r.URL.Query().Get("by")
	label := r.URL.Query().Get("label")
	if by == "" {
		by = "user"
	}
	if strings.HasPrefix(by, "label:") {
		by, label = "label", strings.TrimPrefix(by, "label:")
	}
	switch by {
	case "user", "account", "model", "route", "deployment", "day", "plan", "key":
	case "label":
		if label == "" {
			jsonErr(w, 400, "invalid_request", "by=label needs label=<name>")
			return
		}
	default:
		jsonErr(w, 400, "invalid_request", "by must be user, account, model, route, deployment, plan, key, day or label")
		return
	}
	from, to, ok := s.period(r)
	if !ok {
		jsonErr(w, 400, "invalid_request", "from/to: unix seconds, RFC 3339 or YYYY-MM-DD")
		return
	}
	var group any = by
	if by == "label" {
		group = map[string]any{"label": label}
	}
	chunk := reportChunk()
	if v := r.URL.Query().Get("chunk"); v != "" {
		n, err := strconv.Atoi(v)
		if err != nil || n < 1 || n > reportChunkMax {
			jsonErr(w, 400, "invalid_request", fmt.Sprintf("chunk: a number of rows, 1 to %d", reportChunkMax))
			return
		}
		chunk = n
	}
	if by == "key" {
		rows, total, chunks, err := s.spendByKey(r.Context(), from, to, chunk)
		if err != nil {
			writeReportErr(w, err)
			return
		}
		writeJSON(w, 200, map[string]any{"by": by, "from": from, "to": to, "rows": rows, "chunks": chunks, "total": total.view()})
		return
	}
	rep, err := s.spend(r.Context(), from, to, by, group, chunk)
	if err != nil {
		writeReportErr(w, err)
		return
	}
	out := []any{}
	for _, g := range rep.Rep.Groups {
		row := g.Sums.view()
		row["key"] = g.Key
		out = append(out, row)
	}
	resp := map[string]any{"by": by, "from": from, "to": to, "rows": out, "chunks": rep.Chunks,
		"total": rep.Rep.Total.view()}
	if by == "label" {
		resp["label"] = label
	}
	writeJSON(w, 200, resp)
}

// reportSums is the core's sums of a group of ledger rows (or of all of them).
type reportSums struct {
	Requests int64            `json:"requests"`
	Tokens   map[string]int64 `json:"tokens"`
	Cost     core.Rat         `json:"cost"`
	Charges  []struct {
		Unit   json.RawMessage `json:"unit"`
		Charge core.Rat        `json:"charge"`
	} `json:"charges"`
}

// reported is the core's report: the groups in key order (a key is null for rows without one: no
// account, no such label) and the total.
type reported struct {
	Groups []struct {
		Key  *string    `json:"key"`
		Sums reportSums `json:"sums"`
	} `json:"groups"`
	Total reportSums `json:"total"`
}

// ledgerError is a ledger row the core's report refused (a denominator 0).
type ledgerError struct{ Answer json.RawMessage }

func (e *ledgerError) Error() string { return "ledger_error " + string(e.Answer) }

// PROVANT_REPORT_CHUNK is how many ledger rows one core `report` call sums (default 5000, at most
// reportChunkMax; a report's ?chunk= overrides it for that report).
// PROVANT_REPORT_TIMEOUT bounds a whole report (seconds, default 60).

func reportChunk() int {
	return min(envint.Get("PROVANT_REPORT_CHUNK", reportChunkDefault, 1), reportChunkMax)
}

func reportTimeout() time.Duration {
	return time.Duration(envint.Get("PROVANT_REPORT_TIMEOUT", 60, 1)) * time.Second
}

// reportChunkDefault is PROVANT_REPORT_CHUNK's default. Measured on 600,000 ledger rows, 5000 is
// the fastest chunking (3.6 s) and the one with the lowest peak memory (272 MiB); larger chunks are
// slower and their memory grows with the chunk.
const reportChunkDefault = 5000

// reportChunkMax bounds a chunk by memory: the core sums any number of rows in one call (600,000 in
// 13.4 s and 4.8 GiB), but the call's memory grows with its rows (50,000-row chunks: 1.3 GiB peak,
// several chunks at once), so a chunk stays at most 50,000.
const reportChunkMax = 50000

// reportMergeFanIn is how many report answers one `report_merge` call adds: more chunks are
// merged in a tree, level by level.
const reportMergeFanIn = 16

// spendReport is the period's one report: the core's `report` of each chunk of ledger rows,
// joined by the core's `report_merge` (exact: MergeIsConcat, so it equals one `report` over all
// the rows). Every sum in it is the core's: the gateway adds nothing.
type spendReport struct {
	Raw    json.RawMessage // the core's `reported` value as it printed it
	Rep    reported
	Chunks int
	Merges int // report_merge calls made
}

// coreReported runs a report command and returns its `reported` value as the core printed it.
func (s *Server) coreReported(cmd string, in any) (json.RawMessage, error) {
	var a struct {
		Reported    json.RawMessage `json:"reported"`
		LedgerError json.RawMessage `json:"ledger_error"`
	}
	if err := s.Core.RunJSON(cmd, in, &a); err != nil {
		return nil, err
	}
	if a.LedgerError != nil {
		return nil, &ledgerError{a.LedgerError}
	}
	if a.Reported == nil {
		return nil, fmt.Errorf("the core gave no answer to %s", cmd)
	}
	return a.Reported, nil
}

// spend reads the period's ledger rows (one query) into chunks of `chunk` rows,
// runs the core's `report` on the chunks a few at once, then joins their answers with the core's
// `report_merge`, reportMergeFanIn answers per call, in a tree when there are more.
func (s *Server) spend(ctx context.Context, from, to int64, by string, group any, chunk int) (*spendReport, error) {
	return s.spendFrom(ctx, from, to, group, chunk, func(ctx context.Context, fn func(store.KeyedRecord) error) error {
		return s.Store.EachLedgerRecord(ctx, from, to, by, fn)
	})
}

// spendByKey is the report grouped by virtual key: for each key of the period (and "" for rows of
// no key) the core's report of its rows, whose total is the key's row; the total of the whole is
// the core's report_merge of those reports (MergeIsConcat: the report of all the rows).
func (s *Server) spendByKey(ctx context.Context, from, to int64, chunk int) (rows []any, total reportSums, chunks int, err error) {
	keys, err := s.Store.LedgerKeys(ctx, from, to)
	if err != nil {
		return nil, total, 0, err
	}
	rows = []any{}
	var parts []json.RawMessage
	for _, k := range keys {
		rep, err := s.spendFrom(ctx, from, to, "user", chunk, func(ctx context.Context, fn func(store.KeyedRecord) error) error {
			return s.Store.EachLedgerRecordOfKey(ctx, from, to, k, fn)
		})
		if err != nil {
			return nil, total, 0, err
		}
		chunks += rep.Chunks
		row := rep.Rep.Total.view()
		if k == "" {
			row["key"] = nil
		} else {
			row["key"] = k
		}
		rows = append(rows, row)
		parts = append(parts, rep.Raw)
	}
	if len(parts) == 0 {
		rep, err := s.spend(ctx, from, to, "user", "user", chunk)
		if err != nil {
			return nil, total, 0, err
		}
		return rows, rep.Rep.Total, rep.Chunks, nil
	}
	merged := parts[0]
	for len(parts) > 1 {
		n := min(len(parts), reportMergeFanIn)
		if merged, err = s.coreReported("report_merge", map[string]any{"parts": parts[:n]}); err != nil {
			return nil, total, 0, err
		}
		parts = append([]json.RawMessage{merged}, parts[n:]...)
	}
	var rep reported
	d := json.NewDecoder(bytes.NewReader(merged))
	d.UseNumber()
	if err := d.Decode(&rep); err != nil {
		return nil, total, 0, fmt.Errorf("the core's report could not be read: %v", err)
	}
	return rows, rep.Total, chunks, nil
}

func (s *Server) spendFrom(ctx context.Context, from, to int64, group any, chunk int,
	each func(context.Context, func(store.KeyedRecord) error) error) (*spendReport, error) {
	timeout := reportTimeout()
	ctx, cancel := context.WithTimeout(ctx, timeout)
	defer cancel()
	var (
		mu    sync.Mutex
		parts []json.RawMessage
		first error
		wg    sync.WaitGroup
		slots = make(chan struct{}, max(1, runtime.GOMAXPROCS(0)/2))
	)
	fail := func(err error) {
		mu.Lock()
		if first == nil {
			first = err
		}
		mu.Unlock()
		cancel()
	}
	// do runs f on a slot; it stops waiting for one when the report failed or timed out.
	do := func(f func()) error {
		select {
		case slots <- struct{}{}:
		case <-ctx.Done():
			return ctx.Err()
		}
		wg.Add(1)
		go func() {
			defer wg.Done()
			defer func() { <-slots }()
			f()
		}()
		return nil
	}
	dispatch := func(rows []store.KeyedRecord) error {
		mu.Lock()
		parts = append(parts, nil)
		i := len(parts) - 1
		mu.Unlock()
		return do(func() {
			in := make([]store.RecordRow, len(rows))
			for k, r := range rows {
				in[k] = r.RecordRow
			}
			raw, err := s.coreReported("report", map[string]any{"rows": in, "from": from, "to": to, "group": group})
			if err != nil {
				fail(err)
				return
			}
			mu.Lock()
			parts[i] = raw
			mu.Unlock()
		})
	}
	var pending []store.KeyedRecord
	err := each(ctx, func(r store.KeyedRecord) error {
		if len(pending) >= chunk {
			if err := dispatch(pending); err != nil {
				return err
			}
			pending = nil
		}
		pending = append(pending, r)
		return nil
	})
	if err == nil && (len(pending) > 0 || len(parts) == 0) {
		err = dispatch(pending)
	}
	wg.Wait()
	out := &spendReport{Chunks: len(parts)}
	// The merge tree: each level adds reportMergeFanIn answers per call, the calls of a level at
	// once, until one answer is left.
	for err == nil && first == nil && len(parts) > 1 {
		next := make([]json.RawMessage, (len(parts)+reportMergeFanIn-1)/reportMergeFanIn)
		for k := range next {
			batch := parts[k*reportMergeFanIn : min(len(parts), (k+1)*reportMergeFanIn)]
			out.Merges++
			if e := do(func() {
				raw, err := s.coreReported("report_merge", map[string]any{"parts": batch})
				if err != nil {
					fail(err)
					return
				}
				next[k] = raw
			}); e != nil {
				err = e
				break
			}
		}
		wg.Wait()
		parts = next
	}
	if first != nil {
		return nil, first
	}
	if err != nil {
		if ctx.Err() != nil {
			return nil, fmt.Errorf("report: %w (PROVANT_REPORT_TIMEOUT %s)", err, timeout)
		}
		return nil, err
	}
	out.Raw = parts[0]
	d := json.NewDecoder(bytes.NewReader(out.Raw))
	d.UseNumber()
	if err := d.Decode(&out.Rep); err != nil {
		return nil, fmt.Errorf("the core's report could not be read: %v", err)
	}
	return out, nil
}

func writeReportErr(w http.ResponseWriter, err error) {
	var le *ledgerError
	if errors.As(err, &le) {
		writeJSON(w, 500, errBody("ledger_error", "ledger_error", "a ledger row of the period could not be summed", "",
			map[string]any{"core": le.Answer}))
		return
	}
	slog.Error("spend report failed", "err", err)
	jsonErr(w, 500, "gateway", "The gateway could not answer this request.")
}

// view shows the core's sums for people: decimals beside the exact {num, den}. tokens is the five
// token counts' total (counts, not money), token_counts the core's counts. charge and
// charge_exact are the charge when the rows are in one unit (null otherwise; charges has each).
func (x reportSums) view() map[string]any {
	var tokens int64
	for _, n := range x.Tokens {
		tokens += n
	}
	charges := []any{}
	units := []string{}
	for _, c := range x.Charges {
		charges = append(charges, map[string]any{"unit": c.Unit, "charge": c.Charge.Decimal(), "charge_exact": c.Charge})
		units = append(units, unitName(c.Unit))
	}
	out := map[string]any{"requests": x.Requests, "tokens": tokens, "token_counts": x.Tokens,
		"cost_usd": x.Cost.Decimal(), "cost_exact": x.Cost, "charges": charges, "units": units,
		"charge": nil, "charge_exact": nil}
	if len(x.Charges) == 1 {
		out["charge"], out["charge_exact"] = x.Charges[0].Charge.Decimal(), x.Charges[0].Charge
	}
	return out
}

func (s *Server) ledgerCSV(w http.ResponseWriter, r *http.Request) {
	from, to, ok := s.period(r)
	if !ok {
		jsonErr(w, 400, "invalid_request", "from/to: unix seconds, RFC 3339 or YYYY-MM-DD")
		return
	}
	rows, err := s.Store.Ledger(r.Context(), from, to)
	if err != nil {
		s.internalErr(w, "", "admin request failed", err)
		return
	}
	w.Header().Set("content-type", "text/csv")
	w.Header().Set("content-disposition", `attachment; filename="ledger.csv"`)
	cw := csv.NewWriter(w)
	cw.Write([]string{"request_id", "time", "user", "plan", "account", "route", "deployment", "model",
		"input_tokens", "cache_read", "cache_write", "output_tokens", "reasoning_tokens",
		"cost_usd", "cost_num", "cost_den", "charge", "charge_num", "charge_den", "unit", "labels", "stream", "client_request_id",
		"estimated_parts"})
	for _, x := range rows {
		lb, _ := json.Marshal(x.Labels)
		t := x.Tokens
		// Text cells go through csvText; amounts and counts stay numbers (a negative amount stays -1.5).
		cw.Write([]string{csvText(x.RequestID), time.Unix(x.Time, 0).UTC().Format(time.RFC3339), csvText(x.User), csvText(x.Plan),
			csvText(x.Account), csvText(x.Route), csvText(x.Deployment), csvText(x.Model),
			i64(t.Input), i64(t.CacheRead), i64(t.CacheWrite), i64(t.Output), i64(t.Reasoning),
			x.Cost.Decimal(), string(x.Cost.Lowest().Num), string(x.Cost.Lowest().Den),
			x.Charge.Decimal(), string(x.Charge.Lowest().Num), string(x.Charge.Lowest().Den), csvText(x.Unit), csvText(string(lb)),
			strconv.FormatBool(x.Stream), csvText(x.ClientRequestID), x.EstimatedParts})
	}
	cw.Flush()
}

// csvText is a text cell of the ledger CSV as a spreadsheet may open it: a cell starting with =, +,
// -, @, a tab or a carriage return would be read as a formula, so it gets a ' before it (OWASP's
// advice for CSV injection). Ids, names, labels and request ids are text cells.
func csvText(v string) string {
	if v != "" && strings.ContainsRune("=+-@\t\r", rune(v[0])) {
		return "'" + v
	}
	return v
}

func i64(n int64) string { return strconv.FormatInt(n, 10) }

func (s *Server) ledgerRecord(w http.ResponseWriter, r *http.Request) {
	rec, err := s.Store.RecordOf(r.Context(), r.PathValue("request_id"))
	if err != nil {
		s.internalErr(w, "", "admin request failed", err)
		return
	}
	if rec == nil {
		jsonErr(w, 404, "not_found", "no ledger row for this request id")
		return
	}
	cid, end, err := s.Store.NotesOf(r.Context(), r.PathValue("request_id"))
	if err != nil {
		s.internalErr(w, "", "admin request failed", err)
		return
	}
	// The core's record as stored, with the client's X-Request-Id as its first member and, for a
	// streamed answer, why it ended (stream_end) as its second.
	body := bytes.TrimSpace(rec)
	cj, _ := json.Marshal(cid)
	out := append([]byte(`{"client_request_id":`), cj...)
	if end != "" {
		ej, _ := json.Marshal(end)
		out = append(append(out, `,"stream_end":`...), ej...)
	}
	if inner := bytes.TrimSpace(body[1:]); len(inner) > 0 && inner[0] != '}' {
		out = append(out, ',')
	}
	out = append(out, body[1:]...)
	w.Header().Set("content-type", "application/json")
	w.Write(out)
}
