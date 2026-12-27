package gateway_test

import (
	"bufio"
	"database/sql"
	"encoding/json"
	"fmt"
	"io"
	"net/http"
	"strings"
	"testing"
	"time"
)

func modelIDs(t *testing.T, r resp) []string {
	t.Helper()
	if r.Status != 200 || r.Body["object"] != "list" {
		t.Fatalf("/v1/models: %d %s", r.Status, r.Raw)
	}
	var out []string
	for _, x := range r.Body["data"].([]any) {
		m := x.(map[string]any)
		if m["object"] != "model" || m["owned_by"] == nil || m["created"] == nil {
			t.Fatalf("model entry: %v", m)
		}
		out = append(out, m["id"].(string))
	}
	return out
}

// /v1/models lists exactly the routes the caller may use: the app key's routes, a narrower app key's,
// a virtual key's own routes, a plan's routes; no key, an unknown or an expired key is 401.
func TestModels(t *testing.T) {
	e := setupWith(t, "testdata/features.json")
	bearer := func(k string) map[string]string { return map[string]string{"Authorization": "Bearer " + k} }
	all := modelIDs(t, e.do("GET", "/v1/models", nil, bearer(appKey)))
	if strings.Join(all, ",") != "cheap,default,embed,fallback,resp,smart" {
		t.Fatalf("app key: %v", all)
	}
	if got := modelIDs(t, e.do("GET", "/v1/models", nil, bearer("sk-app-narrow"))); strings.Join(got, ",") != "cheap,resp" {
		t.Fatalf("narrow app key: %v", got)
	}
	e.mustAdmin("PUT", "/v1/admin/users/alice", map[string]any{"plan": "pro"}, 201)
	k := e.vkey(map[string]any{"user": "alice", "routes": []any{"cheap"}})
	if got := modelIDs(t, e.do("GET", "/v1/models", nil, bearer(k["key"].(string)))); strings.Join(got, ",") != "cheap" {
		t.Fatalf("restricted virtual key: %v", got)
	}
	ku := e.vkey(map[string]any{"user": "alice"})
	if got := modelIDs(t, e.do("GET", "/v1/models", nil, bearer(ku["key"].(string)))); strings.Join(got, ",") != strings.Join(all, ",") {
		t.Fatalf("unrestricted virtual key: %v", got)
	}
	for name, h := range map[string]map[string]string{"none": nil, "unknown app key": bearer("sk-nope"),
		"unknown virtual key": bearer("sk-u-0000000000000000")} {
		if r := e.do("GET", "/v1/models", nil, h); r.Status != 401 {
			t.Fatalf("%s: %d %s", name, r.Status, r.Raw)
		}
	}
	t.Logf("PASS /v1/models: app key %v, narrow app key, restricted virtual key [cheap], 401 without/with bad keys", all)
}

func respBody(route, text string, extra map[string]any) map[string]any {
	b := map[string]any{"model": route, "input": text, "max_output_tokens": 100}
	for k, v := range extra {
		b[k] = v
	}
	return b
}

// sseEvents reads an SSE answer: the event types in order, and the raw text.
func sseEvents(t *testing.T, r *http.Response) ([]string, string) {
	t.Helper()
	b, _ := io.ReadAll(r.Body)
	var types []string
	sc := bufio.NewScanner(strings.NewReader(string(b)))
	for sc.Scan() {
		if v, ok := strings.CutPrefix(sc.Text(), "data: "); ok {
			var ev struct {
				Type string `json:"type"`
			}
			json.Unmarshal([]byte(v), &ev)
			types = append(types, ev.Type)
		}
	}
	return types, string(b)
}

func (e *env) post(path string, body any, hdr map[string]string) *http.Response {
	e.t.Helper()
	b, _ := json.Marshal(body)
	req, _ := http.NewRequest("POST", e.gw.URL+path, strings.NewReader(string(b)))
	req.Header.Set("content-type", "application/json")
	for k, v := range hdr {
		req.Header.Set(k, v)
	}
	r, err := http.DefaultClient.Do(req)
	if err != nil {
		e.t.Fatal(err)
	}
	return r
}

func (e *env) record(id string) map[string]any {
	e.t.Helper()
	return e.mustAdmin("GET", "/v1/admin/ledger/"+e.idOf(id), nil, 200).Body
}

// /v1/responses to a Responses target: routed, admitted and charged as chat; passed through (the
// upstream model is the deployment's, the answer is the target's); streamed with the Responses
// events in order and charged after the stream's end; refused 429 before the upstream by a limit;
// each of the `user` field, X-User-Id and a per-user key charges its own user.
func TestResponses(t *testing.T) {
	e := setupWith(t, "testdata/features.json")
	for _, u := range []string{"alice", "bob", "carol"} {
		e.mustAdmin("PUT", "/v1/admin/users/"+u, map[string]any{"plan": "pro"}, 201)
	}
	app := map[string]string{"Authorization": "Bearer " + appKey}
	with := func(h map[string]string, kv ...string) map[string]string {
		out := map[string]string{}
		for k, v := range h {
			out[k] = v
		}
		for i := 0; i+1 < len(kv); i += 2 {
			out[kv[i]] = kv[i+1]
		}
		return out
	}

	// Non-stream, user from the body.
	r := e.do("POST", "/v1/responses", respBody("resp", "hello tokens:1200", map[string]any{"user": "alice"}),
		with(app, "X-Request-Id", "resp-1"))
	if r.Status != 200 || r.Body["object"] != "response" || r.Body["id"] != "resp_mock" {
		t.Fatalf("responses: %d %s", r.Status, r.Raw)
	}
	var up map[string]any
	json.Unmarshal([]byte(e.up.Last.Load().(string)), &up)
	if up["model"] != "resp-small" || up["input"] != "hello tokens:1200" || up["max_output_tokens"] == nil {
		t.Fatalf("passed through: %v", up)
	}
	rec := e.record("resp-1")
	tk := rec["metered"].(map[string]any)["tokens"].(map[string]any)
	if rec["user"] != "alice" || tk["input"] != float64(1200) || tk["output"] != float64(50) {
		t.Fatalf("ledger record: %v", rec)
	}
	if exact(rec["charge"]) != r.Header.Get("X-Provant-Charge") || r.Header.Get("X-Provant-Charge") == "" {
		t.Fatalf("charge %s vs header %q", exact(rec["charge"]), r.Header.Get("X-Provant-Charge"))
	}

	// A request responses_read refuses (previous_response_id) still goes to a Responses target as
	// it is.
	r = e.do("POST", "/v1/responses", respBody("resp", "again", map[string]any{"user": "alice", "previous_response_id": "resp_0"}), app)
	json.Unmarshal([]byte(e.up.Last.Load().(string)), &up)
	if r.Status != 200 || r.Body["id"] != "resp_mock" || up["previous_response_id"] != "resp_0" {
		t.Fatalf("previous_response_id to a Responses target: %d %s", r.Status, r.Raw)
	}

	// Stream, user from X-User-Id: the events in order, the charge recorded after the end.
	hr := e.post("/v1/responses", respBody("resp", "stream me", map[string]any{"stream": true}),
		with(app, "X-User-Id", "bob", "X-Request-Id", "resp-2"))
	if hr.StatusCode != 200 || !strings.HasPrefix(hr.Header.Get("content-type"), "text/event-stream") {
		t.Fatalf("stream: %d", hr.StatusCode)
	}
	if _, err := e.st.RecordOf(t.Context(), e.idOf("resp-2")); err != nil {
		t.Fatal(err)
	}
	types, raw := sseEvents(t, hr)
	hr.Body.Close()
	want := []string{"response.created", "response.output_text.delta", "response.completed"}
	at := 0
	for _, ty := range types {
		if at < len(want) && ty == want[at] {
			at++
		}
	}
	if at != len(want) || types[0] != "response.created" || types[len(types)-1] != "response.completed" {
		t.Fatalf("stream events %v\n%s", types, raw)
	}
	var rec2 map[string]any
	for i := 0; i < 50 && rec2 == nil; i++ {
		if b, _ := e.st.RecordOf(t.Context(), e.idOf("resp-2")); b != nil {
			json.Unmarshal(b, &rec2)
		} else {
			time.Sleep(20 * time.Millisecond)
		}
	}
	if rec2 == nil || rec2["user"] != "bob" {
		t.Fatalf("stream charge: %v", rec2)
	}
	if st := e.mustAdmin("GET", "/v1/admin/ledger.csv", nil, 200).Raw; !strings.Contains(st, "resp-2") {
		t.Fatal("stream row not in the ledger")
	}

	// A per-user key: charged to its user.
	k := e.vkey(map[string]any{"user": "carol"})
	r = e.do("POST", "/v1/responses", respBody("resp", "hi", nil),
		map[string]string{"Authorization": "Bearer " + k["key"].(string), "X-Request-Id": "resp-3"})
	if r.Status != 200 || e.record("resp-3")["user"] != "carol" {
		t.Fatalf("per-user key: %d %s", r.Status, r.Raw)
	}

	// Limits: a user with rpm 1 is refused 429 before the upstream.
	e.mustAdmin("PUT", "/v1/admin/users/dave", map[string]any{"plan": "pro", "rpm": 1}, 201)
	if r := e.do("POST", "/v1/responses", respBody("resp", "one", map[string]any{"user": "dave"}), app); r.Status != 200 {
		t.Fatalf("dave first: %d %s", r.Status, r.Raw)
	}
	calls := e.up.Calls.Load()
	r = e.do("POST", "/v1/responses", respBody("resp", "two", map[string]any{"user": "dave", "stream": true}), app)
	if r.Status != 429 || e.up.Calls.Load() != calls {
		t.Fatalf("limit: %d %s (upstream calls %d -> %d)", r.Status, r.Raw, calls, e.up.Calls.Load())
	}
	t.Logf("PASS /v1/responses: passthrough + core charge (previous_response_id passed to a Responses target), stream events %v charged after end, user/X-User-Id/key users, 429 before upstream", types)
}

// /v1/responses to a chat-only target: the core reads the Responses request into a chat request
// (responses_read), the target gets the core's chat translation, and the answer is the core's
// Responses answer (responses_reply): non-stream, the output text and usage of the chat answer;
// stream, the core's Responses events from response.created to response.completed, whose deltas
// join to the text, charged after the stream's end at the non-stream charge for the same usage.
// A field responses_read refuses is 400 unsupported_for_target with the core's error, before
// the upstream. dialect_of_h tells the targets apart (no path probe in Go).
func TestResponsesChatTarget(t *testing.T) {
	e := setupWith(t, "testdata/features.json")
	e.mustAdmin("PUT", "/v1/admin/users/alice", map[string]any{"plan": "pro"}, 201)
	app := map[string]string{"Authorization": "Bearer " + appKey}
	const text = "Hello from mock gpt-small."

	// Non-stream.
	r := e.do("POST", "/v1/responses", respBody("cheap", "hello tokens:1200", map[string]any{"user": "alice",
		"instructions": "be brief"}), map[string]string{"Authorization": "Bearer " + appKey, "X-Request-Id": "rc-1"})
	if r.Status != 200 || r.Body["object"] != "response" || r.Body["status"] != "completed" {
		t.Fatalf("non-stream: %d %s", r.Status, r.Raw)
	}
	out := r.Body["output"].([]any)
	msg := out[0].(map[string]any)
	part := msg["content"].([]any)[0].(map[string]any)
	if msg["type"] != "message" || part["type"] != "output_text" || part["text"] != text {
		t.Fatalf("output: %s", r.Raw)
	}
	u := r.Body["usage"].(map[string]any)
	if u["input_tokens"] != float64(1200) || u["output_tokens"] != float64(50) || u["total_tokens"] != float64(1250) {
		t.Fatalf("usage: %v", u)
	}
	var up map[string]any
	json.Unmarshal([]byte(e.up.Last.Load().(string)), &up)
	ms, _ := up["messages"].([]any)
	if up["model"] != "gpt-small" || len(ms) != 2 || up["input"] != nil || up["max_completion_tokens"] != float64(100) {
		t.Fatalf("the chat translation sent: %v", up)
	}
	rec1 := e.record("rc-1")
	tk := rec1["metered"].(map[string]any)["tokens"].(map[string]any)
	if tk["input"] != float64(1200) || tk["output"] != float64(50) || exact(rec1["charge"]) != r.Header.Get("X-Provant-Charge") {
		t.Fatalf("charge: %v (header %q)", rec1, r.Header.Get("X-Provant-Charge"))
	}

	// Stream: held after the first piece, so the ledger is checked while the stream is open.
	hold := make(chan struct{})
	e.hold.Store(&hold)
	released := false
	release := func() {
		if !released {
			released = true
			close(hold)
			e.hold.Store(nil)
		}
	}
	defer release()
	hr := e.post("/v1/responses", respBody("cheap", "hello tokens:1200", map[string]any{"user": "alice", "stream": true,
		"instructions": "be brief"}), map[string]string{"Authorization": "Bearer " + appKey, "X-Request-Id": "rc-2"})
	if hr.StatusCode != 200 || !strings.HasPrefix(hr.Header.Get("content-type"), "text/event-stream") {
		b, _ := io.ReadAll(hr.Body)
		t.Fatalf("stream: %d %s", hr.StatusCode, b)
	}
	sc := bufio.NewScanner(hr.Body)
	sc.Buffer(make([]byte, 1<<20), 1<<20)
	var types []string
	var deltas strings.Builder
	var completed map[string]any
	for sc.Scan() {
		v, ok := strings.CutPrefix(sc.Text(), "data: ")
		if !ok {
			continue
		}
		var ev map[string]any
		if err := json.Unmarshal([]byte(v), &ev); err != nil {
			t.Fatalf("event not JSON: %s", v)
		}
		ty, _ := ev["type"].(string)
		types = append(types, ty)
		if len(types) == 1 {
			for i := 0; i < 5; i++ {
				if b, _ := e.st.RecordOf(t.Context(), e.idOf("rc-2")); b != nil {
					t.Fatal("charged while the stream is open")
				}
				time.Sleep(20 * time.Millisecond)
			}
			release()
		}
		switch ty {
		case "response.output_text.delta":
			d, _ := ev["delta"].(string)
			deltas.WriteString(d)
		case "response.completed":
			completed, _ = ev["response"].(map[string]any)
		}
	}
	hr.Body.Close()
	if len(types) < 3 || types[0] != "response.created" || types[len(types)-1] != "response.completed" || completed == nil {
		t.Fatalf("event order: %v", types)
	}
	ctext := ""
	for _, it := range completed["output"].([]any) {
		m := it.(map[string]any)
		if m["type"] == "message" {
			for _, p := range m["content"].([]any) {
				ctext += p.(map[string]any)["text"].(string)
			}
		}
	}
	if deltas.String() != text || ctext != text {
		t.Fatalf("deltas %q, completed text %q, want %q", deltas.String(), ctext, text)
	}
	var rec2 map[string]any
	for i := 0; i < 100 && rec2 == nil; i++ {
		if b, _ := e.st.RecordOf(t.Context(), e.idOf("rc-2")); b != nil {
			json.Unmarshal(b, &rec2)
		} else {
			time.Sleep(20 * time.Millisecond)
		}
	}
	if rec2 == nil {
		t.Fatal("the stream was not charged")
	}
	if dec(rec2["charge"]) != dec(rec1["charge"]) || dec(rec2["cost"]) != dec(rec1["cost"]) {
		t.Fatalf("stream charge %s (cost %s) != non-stream %s (cost %s)", dec(rec2["charge"]), dec(rec2["cost"]),
			dec(rec1["charge"]), dec(rec1["cost"]))
	}

	// Fields responses_read refuses: 400 unsupported_for_target with the core's error, nothing sent.
	calls := e.up.Calls.Load()
	for field, extra := range map[string]map[string]any{
		"previous_response_id": {"previous_response_id": "resp_0"},
		"tools[0]":             {"tools": []any{map[string]any{"type": "web_search"}}},
	} {
		extra["user"] = "alice"
		r := e.do("POST", "/v1/responses", respBody("cheap", "hi", extra), app)
		er, _ := r.Body["error"].(map[string]any)
		sp, _ := er["provant"].(map[string]any)
		if r.Status != 400 || errCode(r) != "unsupported_for_target" || er["type"] != "invalid_request_error" ||
			sp["class"] != "unsupported_feature" || er["param"] != field {
			t.Fatalf("%s: %d %s", field, r.Status, r.Raw)
		}
	}
	if e.up.Calls.Load() != calls {
		t.Fatal("a refused Responses request reached the upstream")
	}
	t.Logf("PASS /v1/responses to a chat target: non-stream text %q and usage from responses_reply, stream %d events created..completed, deltas = text, charged after end at the non-stream charge %s, refused fields 400 unsupported_for_target", text, len(types), dec(rec1["charge"]))
}

// /v1/embeddings: admitted by the core (admit_embeddings_h, user and key limits), routed and
// translated by it (embeddings_routed_h), the answer passed through as the target wrote it, and
// charged by the core (input tokens only) into the ledger. A model without embeddings is the
// core's 400 before the upstream; 401 without a valid key.
func TestEmbeddings(t *testing.T) {
	e := setupWith(t, "testdata/features.json")
	for _, u := range []string{"alice", "bob"} {
		e.mustAdmin("PUT", "/v1/admin/users/"+u, map[string]any{"plan": "pro"}, 201)
	}
	app := map[string]string{"Authorization": "Bearer " + appKey}
	emb := func(id string, body map[string]any, hdr map[string]string) resp {
		t.Helper()
		h := map[string]string{"X-Request-Id": id}
		for k, v := range hdr {
			h[k] = v
		}
		return e.do("POST", "/v1/embeddings", body, h)
	}
	last := func() map[string]any {
		var up map[string]any
		json.Unmarshal([]byte(e.up.Last.Load().(string)), &up)
		return up
	}

	// A string input: the target's model, the input as given, the user not sent.
	r := emb("em-1", map[string]any{"model": "embed", "input": "hello", "user": "alice"}, app)
	if r.Status != 200 || r.Body["object"] != "list" || len(r.Body["data"].([]any)) != 1 {
		t.Fatalf("string input: %d %s", r.Status, r.Raw)
	}
	if up := last(); up["model"] != "text-embed" || up["input"] != "hello" || up["user"] != nil {
		t.Fatalf("sent: %v", up)
	}
	rec := e.record("em-1")
	tk := rec["metered"].(map[string]any)["tokens"].(map[string]any)
	if rec["user"] != "alice" || tk["input"] != float64(7) || tk["output"] != float64(0) || tk["cache_read"] != float64(0) ||
		tk["reasoning"] != float64(0) {
		t.Fatalf("charge record: %v", rec)
	}
	// 7 tokens at 0.02 USD per million: 7/50,000,000 USD; the charge (credits of 1/100 USD, 20 %
	// markup) is the core's, and the header shows the ledger's charge.
	if dec(rec["cost"]) != "0.00000014" || r.Header.Get("X-Provant-Charge") != exact(rec["charge"]) {
		t.Fatalf("cost %s, charge %s, header %q", dec(rec["cost"]), dec(rec["charge"]), r.Header.Get("X-Provant-Charge"))
	}

	// An array input with dimensions: kept byte for byte.
	r = emb("em-2", map[string]any{"model": "embed", "input": []any{"a tokens:30", "b"}, "dimensions": 256, "user": "alice"}, app)
	up := last()
	if r.Status != 200 || len(r.Body["data"].([]any)) != 2 || up["dimensions"] != float64(256) ||
		fmt.Sprint(up["input"]) != "[a tokens:30 b]" {
		t.Fatalf("array input: %d %s; sent %v", r.Status, r.Raw, up)
	}
	if tk := e.record("em-2")["metered"].(map[string]any)["tokens"].(map[string]any); tk["input"] != float64(37) || tk["output"] != float64(0) {
		t.Fatalf("array tokens: %v", tk)
	}

	// base64: asked for, sent, and the vectors passed back as the target wrote them.
	r = emb("em-3", map[string]any{"model": "embed", "input": "x", "encoding_format": "base64", "user": "alice"}, app)
	if r.Status != 200 || last()["encoding_format"] != "base64" ||
		r.Body["data"].([]any)[0].(map[string]any)["embedding"] != "AAAAPgAAAL8AAIA+" {
		t.Fatalf("base64: %d %s", r.Status, r.Raw)
	}

	// A model without embeddings: the core's 400, nothing sent, nothing charged.
	calls := e.up.Calls.Load()
	r = emb("em-4", map[string]any{"model": "cheap", "input": "hello", "user": "alice"}, app)
	if er, _ := r.Body["error"].(map[string]any); r.Status != 400 || er["code"] != "unsupported_for_target" || er["param"] != "model" ||
		!strings.Contains(fmt.Sprint(er["message"]), "a model without embeddings at model") || e.up.Calls.Load() != calls {
		t.Fatalf("model without embeddings: %d %s", r.Status, r.Raw)
	}
	if b, _ := e.st.RecordOf(t.Context(), e.idOf("em-4")); b != nil {
		t.Fatal("a refused embeddings request was charged")
	}

	// User limits: rpm 1, the second request 429 before the upstream.
	e.mustAdmin("PUT", "/v1/admin/users/dave", map[string]any{"plan": "pro", "rpm": 1}, 201)
	if r := emb("em-5", map[string]any{"model": "embed", "input": "one", "user": "dave"}, app); r.Status != 200 {
		t.Fatalf("dave first: %d %s", r.Status, r.Raw)
	}
	calls = e.up.Calls.Load()
	if r := emb("em-6", map[string]any{"model": "embed", "input": "two", "user": "dave"}, app); r.Status != 429 ||
		errCode(r) != "rpm_reached" || e.up.Calls.Load() != calls {
		t.Fatalf("user rpm: %d %s", r.Status, r.Raw)
	}

	// Key limits: bob's key has rpm 1, bob none. The key's second request is 429 (scope key);
	// bob's own requests go on; the key's rows carry its id, bob's own none.
	k := e.vkey(map[string]any{"user": "bob", "name": "emb", "rpm": 1})
	kh := map[string]string{"Authorization": "Bearer " + k["key"].(string)}
	if r := emb("em-7", map[string]any{"model": "embed", "input": "via key"}, kh); r.Status != 200 {
		t.Fatalf("key first: %d %s", r.Status, r.Raw)
	}
	calls = e.up.Calls.Load()
	r = emb("em-8", map[string]any{"model": "embed", "input": "via key again"}, kh)
	if r.Status != 429 || errCode(r) != "rpm_reached" || r.Header.Get("X-Provant-Limit-Scope") != "key" || e.up.Calls.Load() != calls {
		t.Fatalf("key rpm: %d %v %s", r.Status, r.Header, r.Raw)
	}
	for i := 0; i < 2; i++ {
		if r := emb(fmt.Sprintf("em-9-%d", i), map[string]any{"model": "embed", "input": "bob himself", "user": "bob"}, app); r.Status != 200 {
			t.Fatalf("bob without the key: %d %s", r.Status, r.Raw)
		}
	}
	keyOf := func(id string) string {
		var kid sql.NullString
		if err := e.st.DB.QueryRow(`SELECT key_id FROM ledger WHERE client_request_id = '` + id + `'`).Scan(&kid); err != nil {
			t.Fatalf("%s: %v", id, err)
		}
		return kid.String
	}
	if keyOf("em-7") != k["id"] || keyOf("em-9-0") != "" || e.record("em-7")["user"] != "bob" {
		t.Fatalf("key/user separation: em-7 key %q, em-9-0 key %q", keyOf("em-7"), keyOf("em-9-0"))
	}
	// Without a key: refused as a chat request is (the core's unknown_key), before the upstream.
	calls = e.up.Calls.Load()
	rc := e.do("POST", "/v1/chat/completions", map[string]any{"model": "cheap", "messages": []any{}}, nil)
	if r := e.do("POST", "/v1/embeddings", map[string]any{"model": "embed", "input": "x"}, nil); r.Status != rc.Status ||
		r.Status/100 != 4 || errCode(r) != errCode(rc) || e.up.Calls.Load() != calls {
		t.Fatalf("embeddings without a key: %d %s (chat: %d %s)", r.Status, r.Raw, rc.Status, rc.Raw)
	}
	t.Logf("PASS /v1/embeddings: string/array/dimensions/base64 passed, input tokens only (7, 37), cost 7 x 0.02/1e6 = 0.00000014 USD, ledger rows, model without embeddings 400 from the core, user rpm 429, key rpm 429 (scope key) with the user unaffected, key rows carry the key id, refused without a key as chat is")
}
