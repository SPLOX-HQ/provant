package gateway

import (
	"bytes"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"net/http"
	"net/http/httptest"
	"sort"
	"strconv"
	"strings"

	"github.com/SPLOX-HQ/provant/internal/store"
)

// The admin API is one table: every operation's method, path, id, summary, whether it mutates,
// its parameters and body. The routes, the OpenAPI document (GET /v1/admin/openapi.json, saved as
// openapi.yaml) and the MCP tools (`provant mcp`, POST /v1/admin/mcp) are all read from it, and
// every mutating operation writes one audit row.

// Version is Provant's version: `provant version`, the OpenAPI document and the MCP server's answer
// to initialize give it.
const Version = "0.1.0"

type param struct {
	Name, In, Desc string
	Required       bool
}

// paramSchemas are the schemas of the query parameters that have bounds. The handlers refuse a
// value outside them with 400, except list_audit, which brings limit into them.
var paramSchemas = map[string]map[string]any{
	"limit": {"type": "integer", "minimum": 1, "maximum": 1000},
	"chunk": {"type": "integer", "minimum": 1, "maximum": 50000},
	"from":  {"type": "string", "pattern": periodPattern},
	"to":    {"type": "string", "pattern": periodPattern},
}

// periodPattern is a period bound: unix seconds, RFC 3339 or YYYY-MM-DD.
const periodPattern = `^([0-9]+|[0-9]{4}-[0-9]{2}-[0-9]{2}(T[0-9]{2}:[0-9]{2}:[0-9]{2}(\.[0-9]+)?(Z|[+-][0-9]{2}:[0-9]{2}))?)$`

type adminOp struct {
	Method, Path, ID, Summary string
	Mutating                  bool
	Params                    []param
	Body                      map[string]any // JSON schema of the body, nil: none
	Response                  string         // "json" | "csv"
	handler                   http.HandlerFunc
	// snapshot is the state the operation changes, read before and after it (nil: the answer).
	snapshot func(r *http.Request) any
}

var docSchema = map[string]any{"type": "object", "additionalProperties": true, "properties": map[string]any{
	"plan": map[string]any{"type": "string"}, "account": map[string]any{"type": "string"},
	"limits": map[string]any{"type": "array", "items": map[string]any{"type": "object"}},
	"rpm":    map[string]any{"type": "integer"}, "tpm": map[string]any{"type": "integer"},
	"frozen": map[string]any{"type": "boolean"}, "anchor": map[string]any{"type": "integer"},
	"overdraft": map[string]any{}}}

func withID(schema map[string]any) map[string]any {
	props := map[string]any{"id": map[string]any{"type": "string"}}
	for k, v := range schema["properties"].(map[string]any) {
		props[k] = v
	}
	return map[string]any{"type": "object", "required": []string{"id"}, "additionalProperties": true, "properties": props}
}

var idParam = param{"id", "path", "the identifier", true}

// ratSchema is an exact rational as the core writes it.
var ratSchema = map[string]any{"type": "object", "required": []string{"num", "den"}, "properties": map[string]any{
	"num": map[string]any{"type": "integer"}, "den": map[string]any{"type": "integer"}}}

// sumsSchema is a group's (or the total's) sums of a spend report: the core's report, shown with
// decimals beside the exact values.
var sumsSchema = map[string]any{"type": "object", "properties": map[string]any{
	"requests":     map[string]any{"type": "integer"},
	"tokens":       map[string]any{"type": "integer", "description": "the five token counts added up"},
	"token_counts": map[string]any{"type": "object", "description": "input, cache_read, cache_write, output, reasoning"},
	"cost_usd":     map[string]any{"type": "string", "description": "the cost in USD as a decimal (display)"},
	"cost_exact":   ratSchema,
	"charges": map[string]any{"type": "array", "description": "one entry per unit, in unit order (usd, credits by rate, tokens, requests)",
		"items": map[string]any{"type": "object", "properties": map[string]any{
			"unit": map[string]any{"description": "the unit as the billing section names it"}, "charge": map[string]any{"type": "string"},
			"charge_exact": ratSchema}}},
	"units":        map[string]any{"type": "array", "items": map[string]any{"type": "string"}},
	"charge":       map[string]any{"type": []string{"string", "null"}, "description": "the charge when the rows are in one unit, else null"},
	"charge_exact": map[string]any{"oneOf": []any{ratSchema, map[string]any{"type": "null"}}},
}}

// spendSchema is the answer of GET /v1/admin/reports/spend.
var spendSchema = map[string]any{"type": "object", "required": []string{"by", "from", "to", "rows", "total"}, "properties": map[string]any{
	"by": map[string]any{"type": "string"}, "label": map[string]any{"type": "string"},
	"from": map[string]any{"type": "integer"}, "to": map[string]any{"type": "integer"},
	"rows": map[string]any{"type": "array", "description": "the groups in key order (null first)", "items": map[string]any{"allOf": []any{sumsSchema,
		map[string]any{"type": "object", "properties": map[string]any{"key": map[string]any{"type": []string{"string", "null"},
			"description": "the group's key; null for rows without one (no account, no such label)"}}}}}},
	"total":  sumsSchema,
	"chunks": map[string]any{"type": "integer", "description": "how many chunks of ledger rows the report was summed in"},
}}

func (s *Server) adminOps() []adminOp {
	var ops []adminOp
	for _, kind := range []string{"users", "accounts"} {
		kind := kind
		one := kind[:len(kind)-1]
		a := map[string]string{"users": "a user", "accounts": "an account"}[kind]
		snap := func(r *http.Request) any { return s.docSnapshot(r, kind, r.PathValue("id")) }
		ops = append(ops,
			adminOp{"POST", "/v1/admin/" + kind, "create_" + one, "Create " + a + " in the database.", true, nil,
				withID(docSchema), "json", func(w http.ResponseWriter, r *http.Request) { s.putDoc(w, r, kind, "", false) }, nil},
			adminOp{"GET", "/v1/admin/" + kind, "list_" + kind, "List the " + kind + " of the database and of the config file.", false, nil, nil, "json",
				func(w http.ResponseWriter, r *http.Request) { s.listDocs(w, r, kind) }, nil},
			adminOp{"GET", "/v1/admin/" + kind + "/{id}", "get_" + one, "Get " + a + ".", false, []param{idParam}, nil, "json",
				func(w http.ResponseWriter, r *http.Request) { s.getDoc(w, r, kind) }, nil},
			adminOp{"PUT", "/v1/admin/" + kind + "/{id}", "put_" + one, "Create or replace " + a + ".", true, []param{idParam},
				docSchema, "json", func(w http.ResponseWriter, r *http.Request) { s.putDoc(w, r, kind, r.PathValue("id"), false) }, snap},
			adminOp{"PATCH", "/v1/admin/" + kind + "/{id}", "update_" + one, "Change fields of " + a + "; the fields left out stay as they are, null removes one.", true, []param{idParam},
				docSchema, "json", func(w http.ResponseWriter, r *http.Request) { s.putDoc(w, r, kind, r.PathValue("id"), true) }, snap},
			adminOp{"DELETE", "/v1/admin/" + kind + "/{id}", "delete_" + one, "Delete " + a + " from the database.", true, []param{idParam},
				nil, "json", func(w http.ResponseWriter, r *http.Request) { s.deleteDoc(w, r, kind) }, snap},
		)
	}
	ownerParam := param{"owner", "path", "user:<id>, account:<id> or a user id", true}
	period := []param{{"from", "query", "start: unix seconds, RFC 3339 or YYYY-MM-DD", false},
		{"to", "query", "end (exclusive), same forms", false}}
	ops = append(ops,
		adminOp{"GET", "/v1/admin/users/{id}/usage", "get_user_usage", "A user's limit windows with their use, the tightest window and the balance.", false,
			[]param{idParam, {"at", "query", "the time to view at (default now)", false}}, nil, "json", s.usage, nil},
		adminOp{"POST", "/v1/admin/keys", "create_key", "Create a virtual key for a user, with an optional name, expiry and limits of its own; the secret is shown once.", true, nil,
			keyCreateSchema, "json", s.createKey, nil},
		adminOp{"GET", "/v1/admin/keys", "list_keys", "List virtual keys with name, expiry, limits, last use and status (never their secrets).", false,
			[]param{{"user", "query", "only this user's keys", false}}, nil, "json", s.listKeys, nil},
		adminOp{"GET", "/v1/admin/keys/{id}", "get_key", "Get a virtual key.", false, []param{idParam}, nil, "json", s.getKey, nil},
		adminOp{"PATCH", "/v1/admin/keys/{id}", "update_key", "Change a key's name, expiry, limits, rpm, tpm or routes (null clears one); effective from the next request.", true,
			[]param{idParam}, keyFieldsSchema, "json", s.updateKey, func(r *http.Request) any { return s.keySnapshot(r) }},
		adminOp{"POST", "/v1/admin/keys/{id}/rotate", "rotate_key", "Give a key a new secret (same id, name, expiry and limits); the old secret stops working. The new secret is shown once.", true,
			[]param{idParam}, nil, "json", s.rotateKey, func(r *http.Request) any { return s.keySnapshot(r) }},
		adminOp{"DELETE", "/v1/admin/keys/{id}", "delete_key", "Revoke a virtual key (refused with 401 key_revoked from the next request on; the row is kept).", true, []param{idParam}, nil, "json", s.deleteKey,
			func(r *http.Request) any { return s.keySnapshot(r) }},
		adminOp{"POST", "/v1/admin/balances/{owner}/credit", "credit_balance", "Top up or adjust a balance. An op_id is applied once: repeating it changes nothing.", true,
			[]param{ownerParam}, map[string]any{"type": "object", "required": []string{"op_id", "amount"}, "properties": map[string]any{
				"op_id":  map[string]any{"type": "string"},
				"amount": map[string]any{"description": "a number or {num, den}; negative for an adjustment"}}},
			"json", s.credit, func(r *http.Request) any { return s.balanceSnapshot(r) }},
		adminOp{"GET", "/v1/admin/balances/{owner}", "get_balance", "Get a balance.", false, []param{ownerParam}, nil, "json", s.getBalance, nil},
		adminOp{"GET", "/v1/admin/reports/spend", "report_spend", "Cost and charge of a period summed by user, account, plan, model, route, deployment, key, day or label: one exact row per group and one exact total. The ledger rows are summed in chunks (PROVANT_REPORT_CHUNK, default 5000; ?chunk= for one report); the answer does not depend on the chunk size.", false,
			append([]param{{"by", "query", "user | account | plan | model | route | deployment | key | day | label:<name>", false},
				{"label", "query", "the label of by=label", false},
				{"chunk", "query", "ledger rows summed at a time for this report, 1 to 50000 (default PROVANT_REPORT_CHUNK); the answer is the same for any value", false}}, period...), nil, "json", s.report, nil},
		adminOp{"GET", "/v1/admin/usage/export", "export_usage", "Ledger events after a cursor, in a stable order (event id, user, key id, time, units, exact amounts as {num, den}, labels), with the next cursor. With price books, pricing holds the version, named amounts, external account and why a call is not debited. Only reserved settlement includes a selected book and reservation; postpaid leaves the choice to the receiver. In external settlement mode use this for reconciliation, not a second debit. Repeating a cursor returns the same page. An event whose charge was estimated carries estimated: true and estimated_parts (the parts that were estimated: input, output, or both); neither member is present otherwise. A streamed answer's event carries stream_end: how the stream ended (clean, cut or too_large: cut by PROVANT_MAX_STREAM_CONTENT_MB); absent for an answer that was not streamed.", false,
			[]param{{"since", "query", "the next_cursor of the previous page (empty: from the start)", false},
				{"limit", "query", "events per page, 1 to 1000 (default 100)", false}}, nil, "json", s.usageExport, nil},
		adminOp{"GET", "/v1/admin/settlements/review", "list_settlement_reviews", "External settlements requiring manual reconciliation (including postpaid operations with no hold), ordered by request id. This is a live list, not a change feed. No wallet action is taken.", false,
			[]param{{"after", "query", "request id of previous page (rescan from start to find newly uncertain records)", false}}, nil, "json", s.listSettlementReviews, nil},
		adminOp{"GET", "/v1/admin/users/{id}/billing_customers", "get_billing_customers", "A user's customer ids in the external billing systems (stripe, metronome).", false,
			[]param{idParam}, nil, "json", s.getBillingCustomers, nil},
		adminOp{"PUT", "/v1/admin/users/{id}/billing_customers", "set_billing_customers", "Map a user to its customer id per billing exporter ({\"stripe\": \"cus_...\", \"metronome\": \"...\"}; null removes one).", true,
			[]param{idParam}, map[string]any{"type": "object", "properties": map[string]any{
				"stripe": map[string]any{"type": []string{"string", "null"}}, "metronome": map[string]any{"type": []string{"string", "null"}}}},
			"json", s.putBillingCustomers, func(r *http.Request) any {
				m, _ := s.Store.Customers(r.Context(), r.PathValue("id"))
				return m
			}},
		adminOp{"GET", "/v1/admin/exporters", "list_exporters", "Billing exporters: enabled, cursor, lag, last success, last error, counts, recent skips.", false, nil, nil, "json", s.listExporters, nil},
		adminOp{"GET", "/v1/admin/exporters/{name}", "get_exporter", "One billing exporter's status (stripe or metronome); for Stripe cost_cents and credits also the carries: per customer, the exact remainder (num/den, below one unit) not sent yet, committed with the cursor.", false,
			[]param{{"name", "path", "stripe | metronome", true}}, nil, "json", s.getExporter, nil},
		adminOp{"POST", "/v1/admin/exporters/{name}/reset", "reset_exporter", "Set a billing exporter's cursor (default 0: the whole ledger again; the provider deduplicates by event id) and forget its skips after it and its carried remainders.", true,
			[]param{{"name", "path", "stripe | metronome", true}}, map[string]any{"type": "object", "properties": map[string]any{
				"cursor": map[string]any{"type": "string", "description": "a ledger seq (a next_cursor of the export); default \"0\""}}},
			"json", s.resetExporter, func(r *http.Request) any { return s.exporterSnapshot(r) }},
		adminOp{"GET", "/v1/admin/billing/status", "billing_status", "This replica's billing state: the revision of the database's users and accounts it serves, a revision it refused, if any (the one before stays in use until they change again or the configuration is reloaded), and the users on a plan its configuration lacks (refused with 403 plan_unknown).", false,
			nil, nil, "json", s.planStatus, nil},
		adminOp{"GET", "/v1/admin/webhooks/dead", "list_dead_webhooks", "Webhook events given up after PROVANT_WEBHOOK_MAX_AGE_H hours of failed attempts, oldest first: delivery id, event, attempts, last error and the body as sent.", false,
			[]param{{"limit", "query", "at most this many (default 100, max 1000)", false}}, nil, "json", s.deadWebhooks, nil},
		adminOp{"POST", "/v1/admin/webhooks/dead/{id}/retry", "retry_dead_webhook", "Make a dead webhook event pending again: delivered with the same delivery id (X-Provant-Delivery) and body, its age and backoff started again.", true,
			[]param{{"id", "path", "the delivery id", true}}, nil, "json", s.retryDeadWebhook, s.webhookSnapshot},
		adminOp{"GET", "/v1/admin/ledger.csv", "ledger_csv", "The ledger as CSV. A text cell (an id, a label, a name, a user, a key, a request id) that starts with =, +, -, @, a tab or a carriage return is written with a ' before it, so that a spreadsheet does not read it as a formula; amount and count columns stay numbers (a negative amount stays -1.5). The last column, estimated_parts, names the parts of the charge that were estimated because the provider did not report them (input, output, or input,output); it is empty when the provider's counts were used.", false, period, nil, "csv", s.ledgerCSV, nil},
		adminOp{"GET", "/v1/admin/ledger/{request_id}", "get_ledger_record", "The charge record of a request id, with client_request_id and, for a streamed answer, stream_end (clean, cut or too_large). When a part of the charge was estimated because the provider did not report it, the record says estimated: true and estimated_parts (input, output, or both); neither member is present otherwise.", false,
			[]param{{"request_id", "path", "the request id", true}}, nil, "json", s.ledgerRecord, nil},
		adminOp{"POST", "/v1/admin/reload", "reload_config", "Re-read the config file. A file with an error is refused with 400 and the running configuration stays in use.", true, nil, nil, "json",
			func(w http.ResponseWriter, r *http.Request) {
				if err := s.Reload(); err != nil {
					writeJSON(w, 400, map[string]any{"reloaded": false, "error": err.Error()})
					return
				}
				writeJSON(w, 200, map[string]any{"reloaded": true})
			}, func(r *http.Request) any { return map[string]any{"config_sha256": s.configHash()} }},
		adminOp{"GET", "/v1/admin/audit", "list_audit", "Admin mutations, newest first.", false,
			[]param{{"limit", "query", "at most this many (default 100, max 1000)", false},
				{"before", "query", "only rows with an id below this", false}}, nil, "json", s.auditList, nil},
		adminOp{"GET", "/v1/admin/openapi.json", "get_openapi", "This document.", false, nil, nil, "json",
			func(w http.ResponseWriter, r *http.Request) { writeJSON(w, 200, s.OpenAPI()) }, nil},
	)
	return ops
}

// AdminRoutes lists the registered admin routes as {method, path} (the MCP endpoint aside).
func (s *Server) AdminRoutes() [][2]string {
	var out [][2]string
	for _, op := range s.adminOps() {
		out = append(out, [2]string{op.Method, op.Path})
	}
	return out
}

func (s *Server) adminRoutes(mux *routeMux) {
	for _, op := range s.adminOps() {
		// Errors in the one shape, as the client endpoints' (and so the MCP tools').
		mux.handle(op.Method+" "+op.Path, s.shaped(s.admin(op, s.audited(op))))
	}
	mux.handle("POST /v1/admin/mcp", s.mcpHTTP)
	mux.handle("GET /v1/admin/mcp", func(w http.ResponseWriter, r *http.Request) {
		w.Header().Set("Allow", "POST")
		jsonErr(w, 405, "invalid_request", "the MCP endpoint takes POST (streamable HTTP, JSON answers)")
	})
}

// ---------------------------------------------------------------- audit

func (s *Server) configHash() string {
	b, _ := json.Marshal(s.state().file)
	h := sha256.Sum256(b)
	return hex.EncodeToString(h[:])
}

func (s *Server) docSnapshot(r *http.Request, kind, id string) any {
	d, err := s.Store.GetDoc(r.Context(), kind, id)
	if err != nil || d == nil {
		return nil
	}
	return d
}

func (s *Server) keySnapshot(r *http.Request) any {
	k, err := s.Store.KeyByID(r.Context(), r.PathValue("id"))
	if err != nil || k == nil {
		return nil
	}
	return keyView(k)
}

// keyFieldsSchema is the body of update_key (and the optional fields of create_key).
var keyFieldsSchema = map[string]any{"type": "object", "properties": map[string]any{
	"name":       map[string]any{"type": []string{"string", "null"}, "description": "unique among the user's live keys; never the secret"},
	"expires_at": map[string]any{"type": []string{"string", "null"}, "format": "date-time", "description": "RFC 3339; after it the key is refused with 401 key_expired"},
	"limits": map[string]any{"type": []string{"array", "null"}, "description": "the key's own window limits, as a user's ({name, window, amount} in the billing unit); checked beside the user's",
		"items": map[string]any{"type": "object"}},
	"rpm":    map[string]any{"type": []string{"integer", "null"}},
	"tpm":    map[string]any{"type": []string{"integer", "null"}},
	"routes": map[string]any{"type": []string{"array", "null"}, "items": map[string]any{"type": "string"}}}}

var keyCreateSchema = func() map[string]any {
	props := map[string]any{"user": map[string]any{"type": "string"}}
	for k, v := range keyFieldsSchema["properties"].(map[string]any) {
		props[k] = v
	}
	return map[string]any{"type": "object", "required": []string{"user"}, "properties": props}
}()

func (s *Server) balanceSnapshot(r *http.Request) any {
	o, ok := ownerOf(r.PathValue("owner"))
	if !ok {
		return nil
	}
	b, found, err := s.Store.Balance(r.Context(), o)
	if err != nil || !found {
		return nil
	}
	return map[string]any{"owner": o.Key(), "balance": b}
}

// audited writes one audit row for each successful mutating call, before the call is answered: who,
// the operation, its target, the state before and after (the snapshot, else the request body and the
// answer). The change is already made then, so a row that cannot be written is only logged.
func (s *Server) audited(op adminOp) http.HandlerFunc {
	if !op.Mutating {
		return op.handler
	}
	return func(w http.ResponseWriter, r *http.Request) {
		body, _ := readAll(r)
		r.Body = readCloser(body)
		var before any
		if op.snapshot != nil {
			before = op.snapshot(r)
		}
		rec := httptest.NewRecorder()
		op.handler(rec, r)
		defer func() {
			for k, vs := range rec.Header() {
				w.Header()[k] = vs
			}
			w.WriteHeader(rec.Code)
			w.Write(rec.Body.Bytes())
		}()
		if rec.Code >= 300 {
			return
		}
		var after any
		if op.snapshot != nil {
			after = op.snapshot(r)
		} else {
			var a map[string]any
			json.Unmarshal(rec.Body.Bytes(), &a)
			delete(a, "key") // a created key's secret is never stored
			after = a
		}
		target := r.URL.Path
		bj, _ := json.Marshal(before)
		aj, _ := json.Marshal(after)
		a := actorOf(r.Context())
		if err := s.Store.Audit(r.Context(), store.AuditRow{At: s.Now().Unix(), Actor: a.name, TokenID: a.tokenID,
			Operation: op.ID, Target: target, Before: bj, After: aj}); err != nil {
			logf("audit %s: %v", op.ID, err)
		}
	}
}

func (s *Server) auditList(w http.ResponseWriter, r *http.Request) {
	limit, before := 100, int64(0)
	var err error
	if v := r.URL.Query().Get("limit"); v != "" {
		if limit, err = strconv.Atoi(v); err != nil || limit < 1 || limit > 1000 {
			jsonErr(w, 400, "invalid_request", "limit must be a whole number from 1 to 1000")
			return
		}
	}
	if v := r.URL.Query().Get("before"); v != "" {
		if before, err = strconv.ParseInt(v, 10, 64); err != nil || before < 1 {
			jsonErr(w, 400, "invalid_request", "before must be the id of a row")
			return
		}
	}
	rows, err := s.Store.AuditList(r.Context(), limit, before)
	if err != nil {
		s.internalErr(w, "", "admin request failed", err)
		return
	}
	writeJSON(w, 200, map[string]any{"data": rows})
}

// ---------------------------------------------------------------- OpenAPI

// OpenAPI is the OpenAPI 3.1 document of the admin API, with the client endpoints beside it.
func (s *Server) OpenAPI() map[string]any {
	conflicts := map[string]string{
		"create_user":    "conflict: a user of this id exists",
		"create_account": "conflict: an account of this id exists",
		"create_key":     "key_name_taken: the user has a live key of this name",
		"update_key":     "key_name_taken: the user has a live key of this name; key_revoked: a revoked key does not change",
		"rotate_key":     "key_revoked: a revoked key gets no new secret",
		"get_user_usage": "plan_unknown: the user's plan is not in this gateway's configuration; or a limit of the user has no window at the time asked for",
	}
	paths := map[string]any{}
	errResp := map[string]any{"description": "an error", "content": map[string]any{"application/json": map[string]any{
		"schema": map[string]any{"$ref": "#/components/schemas/Error"}}}}
	for _, op := range s.adminOps() {
		item, _ := paths[op.Path].(map[string]any)
		if item == nil {
			item = map[string]any{}
			paths[op.Path] = item
		}
		o := map[string]any{"operationId": op.ID, "summary": op.Summary, "x-mutating": op.Mutating,
			"tags": []string{"admin"}}
		if op.Mutating {
			o["description"] = op.Summary + " Mutating: changes state and writes an audit row."
		} else {
			o["description"] = op.Summary + " Read-only."
		}
		var ps []any
		for _, p := range op.Params {
			sc := map[string]any{"type": "string"}
			if b, ok := paramSchemas[p.Name]; ok && p.In == "query" {
				sc = b
			}
			ps = append(ps, map[string]any{"name": p.Name, "in": p.In, "required": p.Required, "description": p.Desc,
				"schema": sc})
		}
		if ps != nil {
			o["parameters"] = ps
		}
		if op.Body != nil {
			o["requestBody"] = map[string]any{"required": true, "content": map[string]any{"application/json": map[string]any{"schema": op.Body}}}
		}
		okResp := map[string]any{"description": "success", "content": map[string]any{"application/json": map[string]any{
			"schema": map[string]any{"type": "object"}}}}
		if op.Response == "csv" {
			okResp["content"] = map[string]any{"text/csv": map[string]any{"schema": map[string]any{"type": "string"}}}
		}
		code := "200"
		if op.ID == "create_key" || strings.HasPrefix(op.ID, "create_") {
			code = "201"
		}
		resps := map[string]any{code: okResp, "400": errResp, "401": errResp, "404": errResp,
			"403": map[string]any{"description": "the admin token lacks the scope (" + map[bool]string{true: "write", false: "read"}[op.Mutating] + ")",
				"content": errResp["content"]},
			"429": map[string]any{"description": "the token's admin rate limit, or too many failed authentications from this address",
				"content": errResp["content"]}}
		if op.ID == "report_spend" {
			okResp["content"] = map[string]any{"application/json": map[string]any{"schema": spendSchema}}
			resps["500"] = map[string]any{"description": "a ledger row of the period could not be summed (error.code ledger_error, the reason in error.provant.core), or a database error",
				"content": map[string]any{"application/json": map[string]any{"schema": map[string]any{"$ref": "#/components/schemas/Error"}}}}
		}
		if why := conflicts[op.ID]; why != "" {
			resps["409"] = map[string]any{"description": why, "content": errResp["content"]}
		}
		if op.ID == "create_user" || op.ID == "put_user" || op.ID == "update_user" {
			resps["400"] = map[string]any{"description": "the body is not a valid user; or reserved_user_id (param id): an id starting with key:, which is reserved for the limit users of virtual keys. Nothing is written.",
				"content": errResp["content"]}
		}
		o["responses"] = resps
		item[strings.ToLower(op.Method)] = o
	}
	// The admin API as MCP tools (streamable HTTP, JSON answers): the same operations, the same
	// scopes and audit rows.
	paths["/v1/admin/mcp"] = map[string]any{
		"post": map[string]any{"operationId": "mcp", "tags": []string{"admin"},
			"summary":     "The admin API as MCP tools (JSON-RPC 2.0 over streamable HTTP, JSON answers).",
			"description": "initialize, tools/list and tools/call. Every tool is one admin operation of this document (its operationId), checked against the token's scope and audited as the REST call is. A tool's refusal is a tool result with isError true carrying the REST error's body.",
			"requestBody": map[string]any{"required": true, "content": map[string]any{"application/json": map[string]any{"schema": map[string]any{"type": "object"}}}},
			"responses": map[string]any{"200": map[string]any{"description": "the JSON-RPC answer", "content": map[string]any{"application/json": map[string]any{"schema": map[string]any{"type": "object"}}}},
				"202": map[string]any{"description": "a notification, accepted"},
				"400": errResp, "401": errResp, "403": errResp, "429": errResp}},
		"get": map[string]any{"operationId": "mcp_get", "tags": []string{"admin"},
			"summary":     "No server-sent stream: the MCP endpoint takes POST.",
			"description": "Always 405 with Allow: POST.",
			"responses":   map[string]any{"405": map[string]any{"description": "the MCP endpoint takes POST", "content": errResp["content"]}}}}
	// The operational routes beside the admin API.
	text := map[string]any{"text/plain": map[string]any{"schema": map[string]any{"type": "string"}}}
	paths["/healthz"] = map[string]any{"get": map[string]any{"operationId": "healthz", "tags": []string{"ops"}, "security": []any{},
		"summary": "The process is alive.", "description": "200 while the process serves. No token.",
		"responses": map[string]any{"200": map[string]any{"description": "alive", "content": text}}}}
	ready := map[string]any{"application/json": map[string]any{"schema": map[string]any{"type": "object", "properties": map[string]any{
		"ready": map[string]any{"type": "boolean"}, "checks": map[string]any{"type": "object"}}}}}
	paths["/readyz"] = map[string]any{"get": map[string]any{"operationId": "readyz", "tags": []string{"ops"}, "security": []any{},
		"summary":     "The database answers, the configuration is loaded and the core answers.",
		"description": "200 when ready, else 503 with the failing check: db (the database), handle (the loaded configuration) or core (the core that decides and charges). No token.",
		"responses": map[string]any{"200": map[string]any{"description": "ready", "content": ready},
			"503": map[string]any{"description": "not ready", "content": ready}}}}
	paths["/metrics"] = map[string]any{"get": map[string]any{"operationId": "metrics", "tags": []string{"ops"},
		"summary":     "Prometheus metrics.",
		"description": "The Prometheus text format. Needs a token with the metrics or read scope (or use PROVANT_METRICS_LISTEN).",
		"responses":   map[string]any{"200": map[string]any{"description": "metrics", "content": text}, "401": errResp, "403": errResp, "429": errResp}}}
	// The client endpoints beside the admin API (an app key or a virtual key; the bodies are
	// OpenAI's, see docs/REFERENCE.md).
	client := []any{map[string]any{"client": []any{}}}
	anyJSON := map[string]any{"application/json": map[string]any{"schema": map[string]any{"type": "object"}}}
	errJSON := errResp["content"]
	str := map[string]any{"type": "string", "maxLength": 256}
	// The request headers every client endpoint reads. They are checked at the boundary, before
	// the key's user is resolved and before admission: a bad one is 400, with no upstream call, no
	// ledger row and no counter moved.
	clientParams := []any{
		map[string]any{"name": "Idempotency-Key", "in": "header", "required": false, "schema": str,
			"description": "A retry key, scoped to the request's user and recorded at admission, before the upstream call. Another request with the same key, while the first is in flight or for PROVANT_IDEMPOTENCY_TTL_S seconds (default 86400) after, answers 409 idempotency_key_reused naming the original request id, with no upstream call and no charge. At most 256 bytes of UTF-8 without control characters, else 400 invalid_idempotency_key."},
		map[string]any{"name": "X-Request-Id", "in": "header", "required": false, "schema": str,
			"description": "The client's own id, stored as client_request_id (ledger row, ledger.csv, admin ledger record, usage export, request log). It never deduplicates a charge: the ledger key, returned in the answer's X-Request-Id, is the gateway's own id. At most 256 bytes of UTF-8 without control characters, else 400 invalid_request_id."},
		map[string]any{"name": "X-User-Id", "in": "header", "required": false, "schema": str,
			"description": "The end user (an app key only; else the body's user). At most 256 bytes of UTF-8 without control characters, else 400 invalid_user."},
	}
	const labelsDoc = " Labels come from X-Label-<name> headers and from the body's metadata: names are 1 to 64 of A-Z a-z 0-9 _ . : -, values at most 256 bytes of UTF-8 without control characters (U+0000-U+001F, U+007F), else 400 invalid_label."
	resp := func(desc string, content any) map[string]any {
		return map[string]any{"description": desc, "content": content}
	}
	retryAfter := map[string]any{"Retry-After": map[string]any{"schema": map[string]any{"type": "integer", "minimum": 1},
		"description": "Whole seconds, at least 1. On a 429 from a limit: until the window frees. On a 429 when every target answered 429: the smallest of their Retry-After values (an HTTP-date is converted). On a 503 no_target: until the first resting deployment returns (at most its cooldown). Absent when nothing names a time."}}
	errWithRetry := func(desc string) map[string]any {
		return map[string]any{"description": desc, "content": errJSON, "headers": retryAfter}
	}
	clientErrs := func(extra map[string]any) map[string]any {
		r := map[string]any{
			"400": resp("checked before admission, with no upstream call and no charge: invalid_label, invalid_user, invalid_request_id, invalid_idempotency_key (error.param names the field); or the request cannot be sent to the route's target: a member the target's API format cannot carry is unsupported_for_target (error.type invalid_request_error, error.param names the member; n above 1 for every target), two different end users (user and safety_identifier) are invalid_request_error with param user, all with no upstream call and no charge", errJSON),
			"401": resp("invalid_api_key: the bearer is neither a configured app key nor a valid virtual key (nothing else is looked at: no user is resolved, nothing admitted, no webhook; each failure counts once toward the failed-auth block); key_revoked or key_expired for a virtual key", errJSON),
			"402": resp("limit_reached (error.provant names the limit, and in resets_at the time its window frees) or balance_exhausted", errJSON),
			"403": resp("plan_unknown: the user's plan is not in this gateway's configuration (error.provant.plan names it); or the user or account is frozen, or unknown without a default_plan", errJSON),
			"409": resp("idempotency_key_reused: the Idempotency-Key was used by another request of this user (error.provant.original_request_id names it); no upstream call, no charge", errJSON),
			"429": errWithRetry("a rate limit (rpm_reached, tpm_reached, concurrent streams), every target answered 429, or auth_failures: too many failed authentications from this address"),
			"500": resp("internal_error: the gateway could not answer (the cause is in its log, never in the answer)", errJSON),
			"502": resp("the upstream failed and no other target answered. error.code names how when the provider's answer was unusable: upstream_unreachable (refused connection, DNS failure), upstream_reset (the answer was cut off), upstream_malformed (not the shape of its API format; in a stream after content, also a Responses-format stream whose forwarded content contradicts its closing event, which ends with that error event and is charged as a cut), upstream_empty (the model gave no answer and the provider did not say why; the deployment is not paused for it), upstream_body_too_large (a body over PROVANT_MAX_UPSTREAM_BODY_MB, or a stream line over PROVANT_MAX_STREAM_LINE_MB before any content), or a redirect (3xx), which is never followed. A provider's own error message is passed as error.message, every configured secret, provider URL, host and project id taken out.", errJSON),
			"503": errWithRetry("no_target: no target of the route is available (every one resting); or store_unavailable: the database failed or did not answer within PROVANT_DB_TIMEOUT_MS (the request is refused, never served uncharged)"),
			"504": resp("the provider did not answer within the upstream timeouts", errJSON),
		}
		for k, v := range extra {
			r[k] = v
		}
		return r
	}
	amount := func(what string) map[string]any {
		return map[string]any{"schema": map[string]any{"type": "string", "pattern": "^-?[0-9]+(/[0-9]+)?$"},
			"description": what + ", in the billing unit: the exact amount, never rounded, an integer or num/den in lowest terms (a third is 1/3, never 0.333333333333)."}
	}
	okHeaders := map[string]any{"X-Provant-Charge": amount("What the request was charged (equal to its ledger row's charge); non-stream answers only"),
		"X-Provant-Charge-Estimated": map[string]any{"schema": map[string]any{"type": "string", "enum": []string{"input", "output", "input,output"}},
			"description": "The parts of the charge that were estimated because the provider did not report them (the record's estimated_parts, comma-separated); present exactly when a part is estimated, next to X-Provant-Charge. Non-stream answers only."},
		"X-Provant-Balance-Remaining": amount("The balance after the charge (prepaid users and accounts)"),
		"X-Provant-Limit-Remaining":   amount("What the tightest window has left")}
	chatResps := clientErrs(map[string]any{
		"200": map[string]any{"description": "a chat completion, or with stream an SSE stream ending with data: [DONE], written only after the charge commits. Every stream that sent content is charged at its end, whatever ended it (completed, client disconnect, idle or maximum-duration cut, the drain deadline, an upstream drop or error event, a line over PROVANT_MAX_STREAM_LINE_MB, content over PROVANT_MAX_STREAM_CONTENT_MB): the provider's counts win, and a part it did not report is estimated (input = ceil(request text bytes / bytes_per_token), output = ceil(forwarded content bytes / bytes_per_token), at most the request's max_tokens, max_completion_tokens or max_output_tokens), recorded with estimated and estimated_parts. A stream that ended before any content is not charged. If the charge is refused or does not commit, the stream ends with an error event charge_failed instead (provant_unbilled_total{reason}). A stream whose content (text, reasoning, tool-call names and arguments, no framing) goes over PROVANT_MAX_STREAM_CONTENT_MB (default 32 MiB) is cut: the provider's connection is closed, the stream is charged as a cut stream, and it ends with an error chunk whose error.code is stream_too_large (origin gateway) instead of data: [DONE]. A Responses-format stream whose forwarded content contradicts its closing event (tool-call arguments compared as JSON, text compared, reasoning not compared) ends after the content already forwarded with an error chunk whose error.code is upstream_malformed (origin gateway) instead of data: [DONE], and is charged as a cut stream (stream_end cut). The reply's id is chatcmpl-<X-Request-Id> (chatcmpl-pv-... for a saved conversation) and its created the second the request arrived, on every chunk; its usage counts cache reads and writes in prompt_tokens (reads also in prompt_tokens_details.cached_tokens) and reasoning in completion_tokens (also in completion_tokens_details.reasoning_tokens). A whole answer with no usage, or with a count that is negative, not whole or 2^53 or more, is charged by the same estimate. X-Request-Id, X-Provant-Charge (with X-Provant-Charge-Estimated) and the other X-Provant headers.", "content": map[string]any{
			"application/json": map[string]any{"schema": map[string]any{"type": "object"}}, "text/event-stream": map[string]any{"schema": map[string]any{"type": "string"}}},
			"headers": okHeaders}})
	paths["/v1/chat/completions"] = map[string]any{"post": map[string]any{"operationId": "chat_completions", "tags": []string{"client"}, "security": client,
		"summary":     "Chat completions: authenticate, check the request's values and the limits of the user and the key, route, call the provider and charge.",
		"description": "The body is a chat completion request; user (or X-User-Id) names the end user for an app key." + labelsDoc,
		"parameters":  clientParams, "requestBody": map[string]any{"required": true, "content": anyJSON}, "responses": chatResps}}
	embResps := clientErrs(map[string]any{
		"200": map[string]any{"description": "the target's embeddings answer, passed through (base64 stays base64); X-Provant-Charge", "content": anyJSON, "headers": okHeaders}})
	paths["/v1/embeddings"] = map[string]any{"post": map[string]any{"operationId": "embeddings", "tags": []string{"client"}, "security": client,
		"summary":     "Embeddings: check the limits of the user and the key, route, call the provider and charge (input tokens only).",
		"description": "input: a string, strings, or token arrays; dimensions and encoding_format are sent as given. The charge counts input tokens only (output 0) at the model's input price. A model without embeddings is 400 unsupported_for_target (param model)." + labelsDoc,
		"parameters":  clientParams, "requestBody": map[string]any{"required": true, "content": anyJSON}, "responses": embResps}}
	respResps := clientErrs(map[string]any{
		"200": map[string]any{"description": "a Responses answer: the target's own (a Responses target, passed through, with the provider's id) or the chat answer translated (id resp_<X-Request-Id>, or resp_pv_... for a saved conversation, created_at the second the request arrived); with stream, Responses SSE events response.created ... response.completed, the last written only after the charge commits (else an error event charge_failed). A stream whose content (text, reasoning, tool-call names and arguments, no framing) goes over PROVANT_MAX_STREAM_CONTENT_MB (default 32 MiB) is cut: the provider's connection is closed, the stream is charged as a cut stream, and it ends with an error event whose code is stream_too_large (origin gateway) instead of response.completed. A Responses-format stream whose forwarded content contradicts its closing event (tool-call arguments compared as JSON, text compared, reasoning not compared) ends after the content already forwarded with an error event whose code is upstream_malformed (origin gateway) instead of response.completed, and is charged as a cut stream (stream_end cut). Every stream that sent content is charged at its end, whatever ended it (completed, client disconnect, idle or maximum-duration cut, the drain deadline, an upstream drop or error event, a line over PROVANT_MAX_STREAM_LINE_MB, content over PROVANT_MAX_STREAM_CONTENT_MB): the provider's counts win, and a part it did not report is estimated (input = ceil(request text bytes / bytes_per_token), output = ceil(forwarded content bytes / bytes_per_token), at most the request's max_tokens, max_completion_tokens or max_output_tokens), recorded with estimated and estimated_parts. A stream that ended before any content is not charged. A Responses target's 200 that carries an error object is the provider's failure: the next target, or 500.", "content": map[string]any{
			"application/json": map[string]any{"schema": map[string]any{"type": "object"}}, "text/event-stream": map[string]any{"schema": map[string]any{"type": "string"}}},
			"headers": okHeaders}})
	paths["/v1/responses"] = map[string]any{"post": map[string]any{"operationId": "responses", "tags": []string{"client"}, "security": client,
		"summary":     "The Responses API. A request to a Responses target is passed through; for any other target it is translated to a chat request, and the answer back.",
		"description": "A Responses target gets a translated request too when the route saves conversations or the deployment sets request_tail. The charge is recorded after a stream's end; a completed stream to a chat target is charged as the same answer would be without streaming. A member that a chat request has no place for (a built-in tool, for one) is 400 unsupported_for_target when the request is translated (param names it); text.format json_schema reaches a chat target as response_format." + labelsDoc,
		"parameters":  clientParams, "requestBody": map[string]any{"required": true, "content": anyJSON}, "responses": respResps}}
	paths["/v1/models"] = map[string]any{"get": map[string]any{"operationId": "list_models", "tags": []string{"client"}, "security": client,
		"summary":     "The models the caller may use: the routes allowed for the key's user (by its allow-list).",
		"description": "The bearer is authenticated first, as on the other client endpoints. Then the headers are checked as there, before the user is resolved: X-User-Id, and X-Request-Id, Idempotency-Key and X-Label-<name> when sent (they are not used here).",
		"parameters": []any{map[string]any{"name": "X-User-Id", "in": "header", "required": false, "schema": str,
			"description": "The end user whose models are listed (an app key only; else the config's default_user). At most 256 bytes of UTF-8 without control characters, else 400 invalid_user."}},
		"responses": map[string]any{
			"200": resp("the model list", anyJSON),
			"400": resp("checked before the user is resolved: invalid_user, invalid_request_id, invalid_idempotency_key, invalid_label (the code names the header)", errJSON),
			"401": resp("invalid_api_key, key_revoked or key_expired", errJSON),
			"403": resp("plan_unknown: the user's plan is not in this gateway's configuration", errJSON),
			"429": resp("auth_failures: too many failed authentications from this address", errJSON),
			"503": resp("store_unavailable: the database failed or did not answer in time", errJSON)}}}
	modelObj := map[string]any{"application/json": map[string]any{"schema": map[string]any{"type": "object", "properties": map[string]any{
		"id": map[string]any{"type": "string"}, "object": map[string]any{"type": "string", "const": "model"},
		"created": map[string]any{"type": "integer"}, "owned_by": map[string]any{"type": "string"}}}}}
	paths["/v1/models/{id}"] = map[string]any{"get": map[string]any{"operationId": "get_model", "tags": []string{"client"}, "security": client,
		"summary":     "One model the caller may use, as a model object {id, object: model, created, owned_by}: the list's.",
		"description": "The same allow-list as GET /v1/models: a model the caller's key, user and plan may not use is not found.",
		"parameters": []any{map[string]any{"name": "id", "in": "path", "required": true, "schema": map[string]any{"type": "string"}, "description": "the model (a route name)"},
			map[string]any{"name": "X-User-Id", "in": "header", "required": false, "schema": str, "description": "as on GET /v1/models"}},
		"responses": map[string]any{
			"200": resp("the model object", modelObj),
			"400": resp("checked before the user is resolved: invalid_user, invalid_request_id, invalid_idempotency_key, invalid_label", errJSON),
			"401": resp("invalid_api_key, key_revoked or key_expired", errJSON),
			"403": resp("plan_unknown: the user's plan is not in this gateway's configuration", errJSON),
			"404": resp("model_not_found (param model): no such model, or not one the caller may use", errJSON),
			"429": resp("auth_failures: too many failed authentications from this address", errJSON),
			"503": resp("store_unavailable: the database failed or did not answer in time", errJSON)}}}
	return map[string]any{
		"openapi": "3.1.0",
		"info": map[string]any{"title": "Provant admin API", "version": Version,
			"description": "Users, accounts, virtual keys, balances, usage, reports, the ledger, webhooks and the audit log of a Provant gateway: every admin call needs `Authorization: Bearer <admin token>`. Also the client endpoints (tag client: an app key, a virtual key, or in external mode a signed JWT), with their headers and error codes. Every error answer, client or admin, is the Error schema; any path not listed here answers 404 unknown_path in it."},
		"servers":  []any{map[string]any{"url": "/"}},
		"security": []any{map[string]any{"admin": []any{}}},
		"paths":    paths,
		"components": map[string]any{
			"securitySchemes": map[string]any{"admin": map[string]any{"type": "http", "scheme": "bearer"},
				"client": map[string]any{"type": "http", "scheme": "bearer", "description": "an app or virtual key; on a dedicated external-auth listener, an issuer-signed JWT for Chat or Responses"}},
			"schemas": map[string]any{"Error": map[string]any{"type": "object", "required": []string{"error"},
				"description": "The one error shape of every client and admin endpoint, the one chat-completions clients read: {error:{message,type,param,code}}, all four always present, and the gateway's own data under error.provant. A chat stream that fails after its 200 ends with an event data: {this object}; a Responses stream with event: error, data {type:error,code,message,param}. Such a stream is charged as a cut stream (stream_end cut, or too_large for stream_too_large); a Responses-format stream whose forwarded content contradicts its closing event ends this way with code upstream_malformed.",
				"properties": map[string]any{
					"error": map[string]any{"type": "object", "required": []string{"message", "type", "param", "code"}, "properties": map[string]any{
						"message": map[string]any{"type": "string", "description": "for people; a provider's own message only on an upstream error, every configured secret, provider URL, host and project id taken out; never the text of a database, network or other internal error"},
						"type": map[string]any{"type": "string", "enum": []string{"invalid_request_error", "authentication_error", "permission_error", "not_found_error", "rate_limit_error", "server_error"},
							"description": "The error type, from the status: 400, 409, 413 invalid_request_error; 401 authentication_error (invalid_api_key: invalid_request_error); 402, 403 permission_error; 404, 405 not_found_error; 429 rate_limit_error; 5xx server_error"},
						"code":  map[string]any{"type": []string{"string", "null"}, "description": "a stable code, null when there is none: invalid_api_key, invalid_label, invalid_user, invalid_request_id, invalid_idempotency_key, idempotency_key_reused, plan_unknown, key_revoked, key_expired, rpm_reached, tpm_reached, unsupported_for_target, model_not_found, unknown_path, reserved_user_id, store_unavailable, internal_error, upstream_unreachable, upstream_reset, upstream_malformed, upstream_empty, upstream_body_too_large, charge_failed, stream_too_large, ..."},
						"param": map[string]any{"type": []string{"string", "null"}, "description": "the request member or header at fault, else null"},
						"provant": map[string]any{"type": "object", "description": "the gateway's own members of the error", "properties": map[string]any{
							"origin":              map[string]any{"type": "string", "description": "provider when the provider failed or did not answer, else gateway"},
							"class":               map[string]any{"type": "string", "description": "the error's class when it is not one of the six types (unsupported_feature, quota_exceeded, overloaded, ...)"},
							"retryable":           map[string]any{"type": "boolean"},
							"rule":                map[string]any{"type": "string", "description": "the rule that gave the error"},
							"limit":               map[string]any{"type": "string", "description": "a limit's name (rpm, tpm, a window)"},
							"resets_at":           map[string]any{"type": "integer", "description": "unix seconds when a limit's window frees; on a 429, Retry-After counts to it"},
							"plan":                map[string]any{"type": "string", "description": "plan_unknown: the user's plan, missing from this gateway's configuration"},
							"original_request_id": map[string]any{"type": "string", "description": "idempotency_key_reused: the request that holds the key"}}}}}}}},
		},
	}
}

// OpenAPIYAML writes the document as YAML (JSON is YAML; this is the block form, keys sorted).
func (s *Server) OpenAPIYAML() []byte {
	var jb bytes.Buffer
	je := json.NewEncoder(&jb)
	je.SetEscapeHTML(false)
	je.Encode(s.OpenAPI())
	b := jb.Bytes()
	var v any
	d := json.NewDecoder(bytes.NewReader(b))
	d.UseNumber()
	d.Decode(&v)
	var out bytes.Buffer
	out.WriteString("# Generated by `provant openapi`: the admin API and the client endpoints of Provant (OpenAPI 3.1). Do not edit.\n")
	writeYAML(&out, v, 0)
	return out.Bytes()
}

func yamlScalar(v any) string {
	switch x := v.(type) {
	case nil:
		return "null"
	case bool:
		return strconv.FormatBool(x)
	case json.Number:
		return string(x)
	case string:
		var sb bytes.Buffer
		e := json.NewEncoder(&sb)
		e.SetEscapeHTML(false)
		e.Encode(x)
		return strings.TrimSuffix(sb.String(), "\n")
	}
	b, _ := json.Marshal(v)
	return string(b)
}

func writeYAML(out *bytes.Buffer, v any, ind int) {
	pad := strings.Repeat("  ", ind)
	switch x := v.(type) {
	case map[string]any:
		keys := make([]string, 0, len(x))
		for k := range x {
			keys = append(keys, k)
		}
		sort.Strings(keys)
		for _, k := range keys {
			kk := yamlScalar(k)
			switch c := x[k].(type) {
			case map[string]any:
				if len(c) == 0 {
					out.WriteString(pad + kk + ": {}\n")
					continue
				}
				out.WriteString(pad + kk + ":\n")
				writeYAML(out, c, ind+1)
			case []any:
				if len(c) == 0 {
					out.WriteString(pad + kk + ": []\n")
					continue
				}
				out.WriteString(pad + kk + ":\n")
				writeYAML(out, c, ind+1)
			default:
				out.WriteString(pad + kk + ": " + yamlScalar(c) + "\n")
			}
		}
	case []any:
		for _, e := range x {
			switch c := e.(type) {
			case map[string]any, []any:
				var sub bytes.Buffer
				writeYAML(&sub, c, ind+1)
				t := strings.TrimPrefix(sub.String(), pad+"  ")
				out.WriteString(pad + "- " + t)
			default:
				out.WriteString(pad + "- " + yamlScalar(c) + "\n")
			}
		}
	}
}
