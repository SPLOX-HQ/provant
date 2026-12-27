package gateway_test

import (
	"bufio"
	"bytes"
	"context"
	"encoding/json"
	"io"
	"net"
	"net/http"
	"net/http/httptest"
	"os"
	"path/filepath"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"
	"testing"
	"time"

	"github.com/SPLOX-HQ/provant/internal/core"
	"github.com/SPLOX-HQ/provant/internal/gateway"
	"github.com/SPLOX-HQ/provant/internal/mock"
	"github.com/SPLOX-HQ/provant/internal/store"
	"github.com/SPLOX-HQ/provant/internal/testdb"
)

const (
	adminToken = "e2e-admin-token"
	appKey     = "sk-app-e2e"
	hookSecret = "e2e-hook-secret"
)

// corePath finds the core binary of PROVANT_CORE=exec: $PROVANT_CORE_BIN or ./core/app of the module.
func corePath(t *testing.T) string {
	for _, p := range []string{os.Getenv("PROVANT_CORE_BIN"), "../../core/app"} {
		if p == "" {
			continue
		}
		if abs, err := filepath.Abs(p); err == nil {
			if _, err := os.Stat(abs); err == nil {
				return abs
			}
		}
	}
	t.Fatal("core binary not found: run scripts/build-core.sh or set PROVANT_CORE_BIN")
	return ""
}

type hookEvent struct {
	Event    string
	Body     map[string]any
	SigValid bool
	Delivery string
}

// hookSink is the test's webhook receiver: events holds the deliveries it answered 2xx, attempts
// every POST with the status it answered (status, when set, is answered instead of 200).
type hookSink struct {
	mu       sync.Mutex
	events   []hookEvent
	attempts []hookAttempt
	status   atomic.Int32
}

type hookAttempt struct {
	Delivery, Event string
	Status          int
}

func (h *hookSink) ServeHTTP(w http.ResponseWriter, r *http.Request) {
	b, _ := io.ReadAll(r.Body)
	var m map[string]any
	json.Unmarshal(b, &m)
	ok := gateway.Verify(hookSecret, r.Header.Get("X-Provant-Timestamp"), r.Header.Get("X-Provant-Signature"), b)
	status := int(h.status.Load())
	if status == 0 {
		status = 200
	}
	ev := hookEvent{r.Header.Get("X-Provant-Event"), m, ok, r.Header.Get("X-Provant-Delivery")}
	h.mu.Lock()
	h.attempts = append(h.attempts, hookAttempt{ev.Delivery, ev.Event, status})
	if status < 300 {
		h.events = append(h.events, ev)
	}
	h.mu.Unlock()
	w.WriteHeader(status)
}

func (h *hookSink) tries() []hookAttempt {
	h.mu.Lock()
	defer h.mu.Unlock()
	return append([]hookAttempt{}, h.attempts...)
}

func (h *hookSink) of(name string, match func(map[string]any) bool) []hookEvent {
	h.mu.Lock()
	defer h.mu.Unlock()
	var out []hookEvent
	for _, e := range h.events {
		d, _ := e.Body["data"].(map[string]any)
		if e.Event == name && (match == nil || match(d)) {
			out = append(out, e)
		}
	}
	return out
}

type env struct {
	t     *testing.T
	gw    *httptest.Server
	srv   *gateway.Server
	st    *store.Store
	up    *mock.Upstream
	hooks *hookSink
	clock atomic.Int64
	core  *core.Core
	cfg   string
	dbURL string
	upURL string // the upstream test server's URL
	// gate, when set, holds every upstream call until it is closed (in-flight requests);
	// entered is signalled as a call arrives.
	gate    atomic.Pointer[chan struct{}]
	entered chan struct{}
	// hold, when set, stops an upstream stream after its first flushed events until it is closed:
	// the gateway cannot have reached the stream's end while it is held.
	hold atomic.Pointer[chan struct{}]
	// override, when set, answers upstream calls instead of the mock.
	override atomic.Pointer[http.HandlerFunc]
}

// heldWriter waits on hold after the first Flush: the events up to the first content piece reach
// the gateway, the rest only once hold is closed.
type heldWriter struct {
	http.ResponseWriter
	hold    chan struct{}
	flushed bool
}

func (h *heldWriter) Flush() {
	h.ResponseWriter.(http.Flusher).Flush()
	if !h.flushed {
		h.flushed = true
		<-h.hold
	}
}

// deadURL is the URL of a local port nothing listens on (a refused connection).
func deadURL(t *testing.T) string {
	t.Helper()
	ln, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	addr := ln.Addr().String()
	ln.Close()
	return "http://" + addr
}

func setup(t *testing.T) *env {
	t.Helper()
	return setupWith(t, "testdata/e2e.json")
}

// setupWith starts a gateway on a fixture (MOCK_URL, HOOK_URL and MOCK_KEY_FILE replaced).
func setupWith(t *testing.T, fixture string) *env {
	t.Helper()
	e := &env{t: t, up: &mock.Upstream{}, hooks: &hookSink{}, entered: make(chan struct{}, 64)}
	var b []byte
	t.Setenv("PROVANT_CORE_BIN", corePath(t)) // PROVANT_CORE (lib | exec) is the caller's
	c, err := core.FromEnv("")
	if err != nil {
		t.Fatal(err)
	}
	e.core = c
	upstream := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		if g := e.gate.Load(); g != nil {
			e.entered <- struct{}{}
			<-*g
		}
		if h := e.hold.Load(); h != nil {
			w = &heldWriter{ResponseWriter: w, hold: *h}
		}
		if o := e.override.Load(); o != nil {
			(*o)(w, r)
			return
		}
		e.up.ServeHTTP(w, r)
	}))
	t.Cleanup(upstream.Close)
	e.upURL = upstream.URL
	hs := httptest.NewServer(e.hooks)
	t.Cleanup(hs.Close)
	dir := t.TempDir()
	keyFile := filepath.Join(dir, "mock.key")
	os.WriteFile(keyFile, []byte("mock-provider-key\n"), 0600)
	awsFile := filepath.Join(dir, "aws.json") // a SigV4 key for a Bedrock provider of the mock
	os.WriteFile(awsFile, []byte(`{"access_key_id":"AKIDMOCK","secret_access_key":"mock/secret"}`), 0600)
	b, err = os.ReadFile(fixture)
	if err != nil {
		t.Fatal(err)
	}
	cfg := strings.NewReplacer("MOCK_URL", upstream.URL, "HOOK_URL", hs.URL, "MOCK_KEY_FILE", keyFile,
		"MOCK_AWS_FILE", awsFile, "DEAD_URL", deadURL(t)).Replace(string(b))
	e.cfg = filepath.Join(dir, "provant.json")
	os.WriteFile(e.cfg, []byte(cfg), 0600)
	// 2026-12-10 12:00:00 UTC
	e.clock.Store(time.Date(2026, 12, 10, 12, 0, 0, 0, time.UTC).Unix())
	e.dbURL = testdb.URL(t)
	e.st, err = store.Open(e.dbURL)
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { e.st.Close() })
	e.srv, err = gateway.New(e.cfg, e.st, adminToken, func() time.Time { return time.Unix(e.clock.Load(), 0) })
	if err != nil {
		t.Fatalf("gateway: %v", err)
	}
	t.Cleanup(e.srv.Close)
	e.gw = httptest.NewServer(e.srv.Handler())
	t.Cleanup(e.gw.Close)
	t.Logf("backend: %s", e.st.Dialect)
	return e
}

type resp struct {
	Status int
	Header http.Header
	Body   map[string]any
	Raw    string
}

func (e *env) do(method, path string, body any, hdr map[string]string) resp {
	e.t.Helper()
	var rd io.Reader
	if body != nil {
		b, _ := json.Marshal(body)
		rd = bytes.NewReader(b)
	}
	req, _ := http.NewRequest(method, e.gw.URL+path, rd)
	req.Header.Set("content-type", "application/json")
	for k, v := range hdr {
		req.Header.Set(k, v)
	}
	r, err := http.DefaultClient.Do(req)
	if err != nil {
		e.t.Fatalf("%s %s: %v", method, path, err)
	}
	defer r.Body.Close()
	raw, _ := io.ReadAll(r.Body)
	var m map[string]any
	json.Unmarshal(raw, &m)
	return resp{r.StatusCode, r.Header, m, string(raw)}
}

func (e *env) admin(method, path string, body any) resp {
	return e.do(method, path, body, map[string]string{"Authorization": "Bearer " + adminToken})
}

func (e *env) mustAdmin(method, path string, body any, want int) resp {
	e.t.Helper()
	r := e.admin(method, path, body)
	if r.Status != want {
		e.t.Fatalf("%s %s: %d %s", method, path, r.Status, r.Raw)
	}
	return r
}

func chatBody(route, text string, extra map[string]any) map[string]any {
	b := map[string]any{"model": route, "max_tokens": 100,
		"messages": []any{map[string]any{"role": "user", "content": text}}}
	for k, v := range extra {
		b[k] = v
	}
	return b
}

func (e *env) chat(user, route, text string, hdr map[string]string) resp {
	e.t.Helper()
	h := map[string]string{"Authorization": "Bearer " + appKey}
	for k, v := range hdr {
		h[k] = v
	}
	extra := map[string]any{}
	if user != "" {
		extra["user"] = user
	}
	return e.do("POST", "/v1/chat/completions", chatBody(route, text, extra), h)
}

func errCode(r resp) string {
	er, _ := r.Body["error"].(map[string]any)
	c, _ := er["code"].(string)
	return c
}

func (e *env) waitHooks(name string, match func(map[string]any) bool, n int) []hookEvent {
	deadline := time.Now().Add(5 * time.Second)
	for time.Now().Before(deadline) {
		if got := e.hooks.of(name, match); len(got) >= n {
			time.Sleep(200 * time.Millisecond) // let a wrong extra delivery show up
			return e.hooks.of(name, match)
		}
		time.Sleep(50 * time.Millisecond)
	}
	return e.hooks.of(name, match)
}

// ownCall marks a call of the test itself to the core (the core is one per process).
var ownCall atomic.Bool

func TestE2E(t *testing.T) {
	e := setup(t)
	backend := e.st.Dialect
	t.Logf("E2E backend=%s", backend)
	// Every command that reaches the core from here on: per-request paths only through the handle,
	// but for `fields`, which takes no part of the configuration.
	var traceMu sync.Mutex
	traced := map[string]int{}
	e.srv.Core.Trace(func(cmd string) {
		if ownCall.Load() {
			return
		}
		traceMu.Lock()
		traced[cmd]++
		traceMu.Unlock()
	})
	t.Cleanup(func() { e.srv.Core.Trace(nil) })
	defer func() {
		traceMu.Lock()
		defer traceMu.Unlock()
		for cmd := range traced {
			if !strings.HasSuffix(cmd, "_h") && cmd != "load" && cmd != "unload" && cmd != "report" && cmd != "fields" {
				t.Errorf("plain command %q reached the core during the e2e requests (%v)", cmd, traced)
			}
		}
		t.Logf("PASS commands that reached the core during the e2e suite (only load, unload, report, fields and *_h): %v", traced)
	}()

	// Users through the admin API.
	for _, u := range []map[string]any{
		{"id": "alice", "plan": "free"},
		{"id": "bob", "plan": "pro"},
		{"id": "carol", "plan": "free", "frozen": true},
		{"id": "dave", "plan": "prepaid"},
		{"id": "erin", "plan": "free"},
		{"id": "frank", "plan": "pro"},
		{"id": "gina", "plan": "pro"},
	} {
		e.mustAdmin("POST", "/v1/admin/users", u, 201)
	}

	t.Run("admin_requires_token", func(t *testing.T) {
		r := e.do("GET", "/v1/admin/users", nil, nil)
		if r.Status != 401 {
			t.Fatalf("no token: %d", r.Status)
		}
		r = e.do("GET", "/v1/admin/users", nil, map[string]string{"Authorization": "Bearer wrong"})
		if r.Status != 401 {
			t.Fatalf("wrong token: %d", r.Status)
		}
		r = e.admin("POST", "/v1/admin/users", map[string]any{"id": "x", "plan": "nosuchplan"})
		if r.Status != 400 || !strings.Contains(r.Raw, "invalid_billing") {
			t.Fatalf("bad plan accepted: %d %s", r.Status, r.Raw)
		}
		t.Logf("PASS admin 401 without token; bad billing row refused by core: %s", r.Raw)
	})

	var aliceFirst resp
	t.Run("a_free_limit_402_then_next_window", func(t *testing.T) {
		aliceFirst = e.chat("alice", "default", "tokens:300000 hello", map[string]string{"X-Label-Team": "growth"})
		if aliceFirst.Status != 200 {
			t.Fatalf("first: %d %s", aliceFirst.Status, aliceFirst.Raw)
		}
		r := e.chat("alice", "default", "again", nil)
		if r.Status != 402 || errCode(r) != "limit_reached" {
			t.Fatalf("second: want 402 limit_reached, got %d %s", r.Status, r.Raw)
		}
		er := r.Body["error"].(map[string]any)
		sp := er["provant"].(map[string]any)
		var w struct {
			Window struct {
				Start    int64 `json:"start"`
				ResetsAt int64 `json:"resets_at"`
			} `json:"window"`
		}
		ownCall.Store(true) // the test's own question to the core, not the gateway's
		err := e.core.RunJSON("window_of", map[string]any{"kind": "calendar_month", "anchor": 0, "now": e.clock.Load()}, &w)
		ownCall.Store(false)
		if err != nil {
			t.Fatal(err)
		}
		if n, _ := sp["resets_at"].(float64); int64(n) != w.Window.ResetsAt {
			t.Fatalf("resets_at %v != window_of %d", sp["resets_at"], w.Window.ResetsAt)
		}
		e.clock.Store(w.Window.ResetsAt) // first second of the next window
		r3 := e.chat("alice", "default", "new month", nil)
		if r3.Status != 200 {
			t.Fatalf("next window: %d %s", r3.Status, r3.Raw)
		}
		e.mustAdmin("GET", "/v1/admin/users/alice/usage?at=yesterday", nil, 400)
		u := e.mustAdmin("GET", "/v1/admin/users/alice/usage", nil, 200)
		ws := u.Body["windows"].([]any)[0].(map[string]any)["status"].(map[string]any)
		if int64(ws["start"].(float64)) != w.Window.ResetsAt {
			t.Fatalf("usage window %v", ws)
		}
		t.Logf("PASS 200 (charge %s %s), then 402 %q, then 200 at window_of reset %d; usage now %v spent of %v",
			aliceFirst.Header.Get("X-Provant-Charge"), aliceFirst.Header.Get("X-Provant-Charge-Unit"),
			er["message"], w.Window.ResetsAt, dec(ws["spent"]), dec(ws["amount"]))
		refused := e.waitHooks("request.refused", func(d map[string]any) bool { return d["user"] == "alice" }, 1)
		if len(refused) != 1 || !refused[0].SigValid {
			t.Fatalf("request.refused webhook: %+v", refused)
		}
	})

	t.Run("b_pro_over_5h_downgraded", func(t *testing.T) {
		r1 := e.chat("bob", "default", "tokens:2000000 big job", nil)
		if r1.Status != 200 || r1.Header.Get("X-Provant-Deployment") != "mockanth/claude-big" {
			t.Fatalf("first: %d %s %s", r1.Status, r1.Header.Get("X-Provant-Deployment"), r1.Raw)
		}
		r2 := e.chat("bob", "default", "small one", nil)
		if r2.Status != 200 || r2.Header.Get("X-Provant-Deployment") != "mockoai/gpt-small" {
			t.Fatalf("second: %d %s %s", r2.Status, r2.Header.Get("X-Provant-Deployment"), r2.Raw)
		}
		r3 := e.chat("bob", "default", "another", nil)
		if r3.Status != 200 || r3.Header.Get("X-Provant-Deployment") != "mockoai/gpt-small" {
			t.Fatalf("third: %d %s", r3.Status, r3.Raw)
		}
		t.Logf("PASS bob: %s (charge %s, 5h left %s) -> %s -> %s",
			r1.Header.Get("X-Provant-Deployment"), r1.Header.Get("X-Provant-Charge"),
			r1.Header.Get("X-Provant-Limit-Remaining"), r2.Header.Get("X-Provant-Deployment"),
			r3.Header.Get("X-Provant-Deployment"))
	})

	t.Run("c_frozen_403", func(t *testing.T) {
		r := e.chat("carol", "default", "hi", nil)
		if r.Status != 403 {
			t.Fatalf("frozen: %d %s", r.Status, r.Raw)
		}
		e.mustAdmin("PATCH", "/v1/admin/users/carol", map[string]any{"frozen": false}, 200)
		r2 := e.chat("carol", "default", "hi", nil)
		if r2.Status != 200 {
			t.Fatalf("unfrozen: %d %s", r2.Status, r2.Raw)
		}
		t.Logf("PASS frozen 403 code=%s; unfrozen through the API -> 200 without restart", errCode(r))
	})

	t.Run("d_virtual_key", func(t *testing.T) {
		k := e.mustAdmin("POST", "/v1/admin/keys", map[string]any{"user": "erin"}, 201)
		secret, _ := k.Body["key"].(string)
		if !strings.HasPrefix(secret, "sk-u-") {
			t.Fatalf("key: %s", k.Raw)
		}
		list := e.mustAdmin("GET", "/v1/admin/keys", nil, 200)
		if strings.Contains(list.Raw, secret) {
			t.Fatal("key listing shows the secret")
		}
		r := e.do("POST", "/v1/chat/completions", chatBody("cheap", "via key", nil),
			map[string]string{"Authorization": "Bearer " + secret, "X-Request-Id": "vk-1"})
		if r.Status != 200 || r.Header.Get("X-Provant-User") != "erin" {
			t.Fatalf("virtual key: %d %s %s", r.Status, r.Header.Get("X-Provant-User"), r.Raw)
		}
		if c, ch := r.Header.Get("X-Provant-Cost"), r.Header.Get("X-Provant-Charge"); c != "" || ch == "" {
			t.Fatalf("virtual key: X-Provant-Cost %q (the operator's own price), X-Provant-Charge %q", c, ch)
		}
		rec := e.mustAdmin("GET", "/v1/admin/ledger/"+e.idOf("vk-1"), nil, 200)
		if rec.Body["user"] != "erin" {
			t.Fatalf("ledger user %v", rec.Body["user"])
		}
		bad := e.do("POST", "/v1/chat/completions", chatBody("cheap", "x", nil),
			map[string]string{"Authorization": "Bearer sk-u-not-a-key"})
		if bad.Status != 401 || errCode(bad) != "invalid_api_key" {
			t.Fatalf("unknown key: %d %s", bad.Status, bad.Raw)
		}
		unk := e.chat("nobody", "cheap", "x", nil)
		if unk.Status != 403 || errCode(unk) != "unknown_user" {
			t.Fatalf("unknown user: %d %s", unk.Status, unk.Raw)
		}
		hdr := e.do("POST", "/v1/chat/completions", chatBody("cheap", "by header", nil),
			map[string]string{"Authorization": "Bearer " + appKey, "X-User-Id": "erin"})
		if hdr.Status != 200 || hdr.Header.Get("X-Provant-User") != "erin" {
			t.Fatalf("X-User-Id: %d %s", hdr.Status, hdr.Raw)
		}
		t.Logf("PASS key %s... -> user erin; unknown key 401 %s; unknown user 403 %s; X-User-Id works",
			secret[:9], errCode(bad), errCode(unk))
	})

	t.Run("e_prepaid_topup", func(t *testing.T) {
		r := e.chat("dave", "default", "hi", nil)
		if r.Status != 402 {
			t.Fatalf("no balance: %d %s", r.Status, r.Raw)
		}
		c := e.mustAdmin("POST", "/v1/admin/balances/user:dave/credit", map[string]any{"op_id": "top-1", "amount": 10}, 200)
		if c.Body["applied"] != true {
			t.Fatalf("credit: %s", c.Raw)
		}
		c2 := e.mustAdmin("POST", "/v1/admin/balances/user:dave/credit", map[string]any{"op_id": "top-1", "amount": 10}, 200)
		if c2.Body["applied"] != false || c2.Body["balance"] != "10" {
			t.Fatalf("repeated credit: %s", c2.Raw)
		}
		r2 := e.chat("dave", "default", "tokens:100000 spend it", nil)
		if r2.Status != 200 || r2.Header.Get("X-Provant-Balance-Remaining") == "" {
			t.Fatalf("after top-up: %d %v %s", r2.Status, r2.Header, r2.Raw)
		}
		r3 := e.chat("dave", "default", "more", nil)
		if r3.Status != 402 {
			t.Fatalf("after spending: %d %s", r3.Status, r3.Raw)
		}
		low := e.waitHooks("balance.low", func(d map[string]any) bool {
			o, _ := d["owner"].(map[string]any)
			return o["scope"] == "user" && o["id"] == "dave"
		}, 1)
		if len(low) != 1 || !low[0].SigValid {
			t.Fatalf("balance.low: %+v", low)
		}
		t.Logf("PASS 402 %s -> credit 10 (repeat op no-op) -> 200 balance left %s -> 402 %s; balance.low delivered",
			errCode(r), r2.Header.Get("X-Provant-Balance-Remaining"), errCode(r3))
	})

	t.Run("f_same_request_id_charged_each_time", func(t *testing.T) {
		// The client's X-Request-Id is not a ledger key; two answers are two charges.
		h := map[string]string{"X-Request-Id": "dup-1"}
		r1 := e.chat("frank", "cheap", "once", h)
		r2 := e.chat("frank", "cheap", "once", h)
		if r1.Status != 200 || r2.Status != 200 || r2.Header.Get("X-Provant-Charged") == "false" ||
			r1.Header.Get("X-Request-Id") == r2.Header.Get("X-Request-Id") || r1.Header.Get("X-Request-Id") == "dup-1" {
			t.Fatalf("dup: %d %d charged %q, ids %q %q", r1.Status, r2.Status, r2.Header.Get("X-Provant-Charged"),
				r1.Header.Get("X-Request-Id"), r2.Header.Get("X-Request-Id"))
		}
		if n, _ := e.rowsOf("dup-1"); n != 2 {
			t.Fatalf("ledger rows with client_request_id dup-1: %d (want 2)", n)
		}
		t.Log("PASS two requests with X-Request-Id dup-1: two gateway request ids, 2 ledger rows, both charged")
	})

	t.Run("g_stream_charged_after_end", func(t *testing.T) {
		for _, route := range []string{"cheap", "default"} {
			id := "stream-" + route
			// The upstream holds the stream after its first content piece until the test has read
			// that piece and checked the ledger: without the hold the mock (no latency) sends the
			// whole stream at once, the gateway writes it all and charges, and the check can run
			// after a charge that rightly followed the stream's end.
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
			b, _ := json.Marshal(chatBody(route, "tokens:5000 stream please", map[string]any{"user": "gina", "stream": true,
				"stream_options": map[string]any{"include_usage": true}}))
			req, _ := http.NewRequest("POST", e.gw.URL+"/v1/chat/completions", bytes.NewReader(b))
			req.Header.Set("Authorization", "Bearer "+appKey)
			req.Header.Set("X-Request-Id", id)
			r, err := http.DefaultClient.Do(req)
			if err != nil {
				t.Fatal(err)
			}
			if r.StatusCode != 200 || !strings.HasPrefix(r.Header.Get("content-type"), "text/event-stream") {
				raw, _ := io.ReadAll(r.Body)
				t.Fatalf("stream %s: %d %s", route, r.StatusCode, raw)
			}
			sc := bufio.NewScanner(r.Body)
			var text strings.Builder
			first := true
			for sc.Scan() {
				line := sc.Text()
				if first && strings.HasPrefix(line, "data:") {
					first = false
					// No ledger row while the stream is open (the upstream is held after this
					// piece): checked now and over the next 100 ms, then the stream goes on.
					for i := 0; i < 5; i++ {
						if n, _ := e.rowsOf(id); n != 0 {
							t.Fatalf("charged before the stream ended")
						}
						time.Sleep(20 * time.Millisecond)
					}
					release()
				}
				if strings.HasPrefix(line, "data: {") {
					var c map[string]any
					json.Unmarshal([]byte(line[6:]), &c)
					if ch, ok := c["choices"].([]any); ok && len(ch) > 0 {
						d, _ := ch[0].(map[string]any)["delta"].(map[string]any)
						s, _ := d["content"].(string)
						text.WriteString(s)
					}
				}
			}
			r.Body.Close()
			var n int
			for i := 0; i < 50; i++ {
				if n, _ = e.rowsOf(id); n == 1 {
					break
				}
				time.Sleep(20 * time.Millisecond)
			}
			rec := e.mustAdmin("GET", "/v1/admin/ledger/"+e.idOf(id), nil, 200)
			tok := rec.Body["metered"].(map[string]any)["tokens"].(map[string]any)
			if n != 1 || tok["input"].(float64) != 5000 {
				t.Fatalf("stream %s ledger: rows %d tokens %v", route, n, tok)
			}
			t.Logf("PASS stream %s via %s: text %q; headers sent first (deployment %s, limit left %s); ledger row after end: charge %v tokens in=%v out=%v",
				route, r.Header.Get("X-Provant-Deployment"), text.String(), r.Header.Get("X-Provant-Deployment"),
				r.Header.Get("X-Provant-Limit-Remaining"), rec.Body["charge"], tok["input"], tok["output"])
		}
	})

	t.Run("h_headers", func(t *testing.T) {
		for _, h := range []string{"X-Provant-Cost", "X-Provant-Charge", "X-Provant-Charge-Unit",
			"X-Provant-Limit-Remaining", "X-Provant-Limit-Reset", "X-Provant-Deployment", "X-Request-Id"} {
			if aliceFirst.Header.Get(h) == "" {
				t.Fatalf("missing %s", h)
			}
		}
		t.Logf("PASS X-Provant-Cost=%s X-Provant-Charge=%s %s X-Provant-Limit-Remaining=%s X-Provant-Limit-Reset=%s X-Provant-Deployment=%s",
			aliceFirst.Header.Get("X-Provant-Cost"), aliceFirst.Header.Get("X-Provant-Charge"),
			aliceFirst.Header.Get("X-Provant-Charge-Unit"), aliceFirst.Header.Get("X-Provant-Limit-Remaining"),
			aliceFirst.Header.Get("X-Provant-Limit-Reset"), aliceFirst.Header.Get("X-Provant-Deployment"))
	})

	t.Run("i_limit_reached_once_signed", func(t *testing.T) {
		bob := func(d map[string]any) bool {
			w, _ := d["window"].(map[string]any)
			return w["owner"] == "bob" && w["limit"] == "5h"
		}
		got := e.waitHooks("limit.reached", bob, 1)
		if len(got) != 1 {
			t.Fatalf("limit.reached for bob/5h delivered %d times", len(got))
		}
		if !got[0].SigValid {
			t.Fatal("signature does not verify")
		}
		warn := e.waitHooks("limit.warning", bob, 1)
		if len(warn) != 1 {
			t.Fatalf("limit.warning for bob/5h delivered %d times", len(warn))
		}
		alice := e.waitHooks("limit.reached", func(d map[string]any) bool { w, _ := d["window"].(map[string]any); return w["owner"] == "alice" }, 1)
		if len(alice) != 1 {
			t.Fatalf("limit.reached for alice delivered %d times", len(alice))
		}
		t.Logf("PASS limit.reached bob/5h x1 (3 charges in the window), alice/month x1, signatures verify; limit.warning x1")
	})

	t.Run("fallback_on_failed_deployment", func(t *testing.T) {
		before := e.up.Fails.Load()
		r := e.chat("frank", "fallback", "fall back", map[string]string{"X-Request-Id": "fb-1"})
		if r.Status != 200 || r.Header.Get("X-Provant-Deployment") != "mockanth/claude-big" || e.up.Fails.Load() != before+1 {
			t.Fatalf("fallback: %d %s fails %d", r.Status, r.Header.Get("X-Provant-Deployment"), e.up.Fails.Load()-before)
		}
		rec := e.mustAdmin("GET", "/v1/admin/ledger/"+e.idOf("fb-1"), nil, 200)
		if rec.Body["deployment"] != "mockanth/claude-big" {
			t.Fatalf("ledger %v", rec.Body["deployment"])
		}
		t.Logf("PASS mockoai/fail-small answered 503 -> router fell back to %s; one ledger row (the answer only)",
			r.Header.Get("X-Provant-Deployment"))
	})

	t.Run("classifier_route", func(t *testing.T) {
		r := e.chat("frank", "smart", "write a go function", nil)
		if r.Status != 200 || r.Header.Get("X-Provant-Deployment") != "mockanth/claude-big" {
			t.Fatalf("smart: %d %s %s", r.Status, r.Header.Get("X-Provant-Deployment"), r.Raw)
		}
		t.Logf("PASS decision_model classifier answered code -> %s", r.Header.Get("X-Provant-Deployment"))
	})

	t.Run("labels_reports_csv", func(t *testing.T) {
		r := e.do("POST", "/v1/chat/completions", chatBody("cheap", "labelled",
			map[string]any{"user": "frank", "metadata": map[string]any{"feature": "search", "team": "meta-team"}}),
			map[string]string{"Authorization": "Bearer " + appKey, "X-Label-Team": "core", "X-Label-Project": "p1",
				"X-Request-Id": "lab-1"})
		if r.Status != 200 {
			t.Fatalf("%d %s", r.Status, r.Raw)
		}
		rec := e.mustAdmin("GET", "/v1/admin/ledger/"+e.idOf("lab-1"), nil, 200)
		lb, _ := json.Marshal(rec.Body["labels"])
		if string(lb) != `[["feature","search"],["project","p1"],["team","core"]]` {
			t.Fatalf("labels %s", lb)
		}
		rep := e.mustAdmin("GET", "/v1/admin/reports/spend?by=label&label=team", nil, 200)
		users := e.mustAdmin("GET", "/v1/admin/reports/spend?by=user&from=2026-12-01", nil, 200)
		for _, by := range []string{"account", "model", "route", "day"} {
			e.mustAdmin("GET", "/v1/admin/reports/spend?by="+by, nil, 200)
		}
		req, _ := http.NewRequest("GET", e.gw.URL+"/v1/admin/ledger.csv", nil)
		req.Header.Set("Authorization", "Bearer "+adminToken)
		cr, _ := http.DefaultClient.Do(req)
		csvb, _ := io.ReadAll(cr.Body)
		cr.Body.Close()
		lines := strings.Count(string(csvb), "\n")
		if lines < 10 || !strings.HasPrefix(string(csvb), "request_id,time,user") {
			t.Fatalf("csv: %d lines", lines)
		}
		t.Logf("PASS labels %s; report by label team: %v; by user rows %d; CSV %d lines",
			lb, rep.Body["rows"], len(users.Body["rows"].([]any)), lines)
	})

	t.Run("reload", func(t *testing.T) {
		good, _ := os.ReadFile(e.cfg)
		os.WriteFile(e.cfg, []byte(strings.Replace(string(good), `"amount": 100}`, `"amount": {"num": 1, "den": 0}}`, 1)), 0600)
		r := e.admin("POST", "/v1/admin/reload", nil)
		if r.Status != 400 || !strings.Contains(r.Raw, "invalid_billing") {
			t.Fatalf("bad reload: %d %s", r.Status, r.Raw)
		}
		ok := e.chat("frank", "cheap", "still serving", nil)
		if ok.Status != 200 {
			t.Fatalf("after bad reload: %d", ok.Status)
		}
		os.WriteFile(e.cfg, good, 0600)
		e.mustAdmin("POST", "/v1/admin/reload", nil, 200)
		t.Logf("PASS bad reload refused (%s), old config kept serving; good reload accepted", r.Raw)
	})
}

func TestBadConfigFailsFast(t *testing.T) {
	t.Setenv("PROVANT_CORE", corePath(t))
	b, _ := os.ReadFile("testdata/e2e.json")
	dir := t.TempDir()
	st, err := store.Open("sqlite:" + filepath.Join(dir, "x.db"))
	if err != nil {
		t.Fatal(err)
	}
	defer st.Close()
	for name, bad := range map[string]string{
		"invalid_billing": strings.Replace(string(b), `"free": {"limits"`, `"free": {"routes": ["nosuch"], "limits"`, 1),
		"invalid_config":  strings.Replace(string(b), `"provider": "mockanth", "name": "claude-big"`, `"provider": "nosuch", "name": "claude-big"`, 1),
	} {
		p := filepath.Join(dir, name+".json")
		os.WriteFile(p, []byte(bad), 0600)
		_, err := gateway.New(p, st, "x", nil)
		ce, ok := err.(*gateway.ConfigError)
		if !ok || ce.Kind != name {
			t.Fatalf("%s: got %v", name, err)
		}
		t.Logf("PASS %s refused at start: %v", name, ce)
	}
}

// dec shows a {num, den} of a JSON answer as the headers show amounts.
func dec(v any) string { return ratOfRecord(v).Decimal() }

// exact is a ledger row's amount in the headers' exact form (num, or num/den).
func exact(v any) string { return ratOfRecord(v).Exact() }

func ratOfRecord(v any) core.Rat {
	m, _ := v.(map[string]any)
	n, _ := m["num"].(float64)
	d, _ := m["den"].(float64)
	return core.Rat{Num: json.Number(strconv.FormatFloat(n, 'f', -1, 64)), Den: json.Number(strconv.FormatFloat(d, 'f', -1, 64))}
}

// ratOfHeader reads an exact amount header ("num" or "num/den").
func ratOfHeader(h string) core.Rat {
	n, d, ok := strings.Cut(h, "/")
	if !ok {
		d = "1"
	}
	return core.Rat{Num: json.Number(n), Den: json.Number(d)}
}

// idOf is the gateway's request id of the (first) ledger row kept with the client's X-Request-Id
// clientID: "" when there is none.
func (e *env) idOf(clientID string) string {
	ids, _ := e.st.RequestIDsOfClient(context.Background(), clientID)
	if len(ids) == 0 {
		return ""
	}
	return ids[0]
}

// rowsOf counts the ledger rows kept with the client's X-Request-Id clientID.
func (e *env) rowsOf(clientID string) (int, error) {
	ids, err := e.st.RequestIDsOfClient(context.Background(), clientID)
	return len(ids), err
}

// rowsOfUser counts the ledger rows of user.
func (e *env) rowsOfUser(user string) (int, error) {
	q := `SELECT count(*) FROM ledger WHERE user_id = ?`
	if e.st.Dialect == "postgres" {
		q = `SELECT count(*) FROM ledger WHERE user_id = $1`
	}
	var n int
	err := e.st.DB.QueryRow(q, user).Scan(&n)
	return n, err
}

// ledgerRows counts every ledger row, in the database: a test that checks the count around each
// of many requests would otherwise reach the admin API's rate limit.
func (e *env) ledgerRows() int {
	var n int
	if err := e.st.DB.QueryRow(`SELECT count(*) FROM ledger`).Scan(&n); err != nil {
		e.t.Fatal(err)
	}
	return n
}
