package gateway_test

import (
	"bytes"
	"context"
	"crypto/ed25519"
	"encoding/base64"
	"encoding/json"
	"fmt"
	"io"
	"net/http"
	"net/http/httptest"
	"os"
	"path/filepath"
	"strings"
	"sync"
	"sync/atomic"
	"testing"
	"time"

	"github.com/SPLOX-HQ/provant/internal/gateway"
)

// A fake wallet persists a debit before losing the response. A repeated
// commit is accepted only with the identical payload and never debits twice.
type testWallet struct {
	mu                  sync.Mutex
	reserves, commits   map[string]string
	releases            map[string]bool
	calls, attempts     int
	lost, deny, unknown bool
	secret              string
	postpaid            bool
	authStatus          int
	admitted            map[string]bool
}

func (x *testWallet) handler(t *testing.T) http.HandlerFunc {
	return func(w http.ResponseWriter, r *http.Request) {
		x.mu.Lock()
		defer x.mu.Unlock()
		body, _ := io.ReadAll(r.Body)
		var req map[string]any
		if r.Method != "POST" || r.Header.Get("X-Gateway-Secret") != x.secret || json.Unmarshal(body, &req) != nil {
			t.Error("bad service request")
			w.WriteHeader(403)
			return
		}
		id, _ := req["id"].(string)
		if !strings.HasPrefix(id, "req_") {
			t.Error("no operation id")
			w.WriteHeader(400)
			return
		}
		reply := map[string]any{"id": id}
		if r.URL.Path != "/authorize" && r.Header.Get("Authorization") != "" {
			t.Error("grant leaked to wallet")
		}
		if x.postpaid && r.URL.Path != "/authorize" && r.URL.Path != "/commit" {
			t.Errorf("unexpected postpaid callback %s", r.URL.Path)
			w.WriteHeader(404)
			return
		}
		switch r.URL.Path {
		case "/authorize":
			x.calls++
			if x.authStatus != 0 {
				w.WriteHeader(x.authStatus)
				return
			}
			if x.postpaid {
				x.admitted[id] = true
			}
			if len(req) != 3 || !strings.HasPrefix(r.Header.Get("Authorization"), "Bearer ") {
				t.Error("authorization context")
			}
			reply = map[string]any{"allowed": true, "user": "a", "account": "org", "attributes": map[string]string{"tenant": "group", "trace": "trusted"}, "model": req["model"]}
		case "/reserve":
			if x.deny {
				w.WriteHeader(402)
				return
			}
			if req["book"] != nil || req["user"] != "a" || req["account"] != "org" || req["model"] != "cheap" || req["pricing_version"] == nil || strings.Contains(string(body), "forged") {
				t.Errorf("invalid binding: %s", body)
			}
			if _, already := x.reserves[id]; already || x.releases[id] {
				t.Error("reserved twice")
			}
			x.reserves[id] = string(body)
			reply["book"] = "included"
			if x.unknown {
				reply["book"] = "unlisted"
			}
		case "/commit":
			x.attempts++
			if x.postpaid {
				_, hasBook := req["book"]
				if !x.admitted[id] || hasBook || req["tokens"] == nil || req["user"] != "a" || req["account"] != "org" || req["model"] != "cheap" || req["pricing_version"] == nil || req["amounts"] == nil || strings.Contains(string(body), "forged") {
					t.Error("postpaid commit missing binding, or contains a selection")
				}
			} else if req["book"] != "included" || x.reserves[id] == "" || x.releases[id] || req["tokens"] == nil {
				t.Error("commit without matching hold")
			}
			if old, ok := x.commits[id]; ok && old != string(body) {
				t.Errorf("commit changed on retry")
			}
			x.commits[id] = string(body)
			if x.lost {
				x.lost = false
				w.WriteHeader(503)
				return
			}
		case "/release":
			if len(req) != 1 || x.commits[id] != "" {
				t.Error("conflicting release")
			}
			x.releases[id] = true
		default:
			t.Errorf("wrong callback %s", r.URL.Path)
			w.WriteHeader(404)
			return
		}
		w.Header().Set("Content-Type", "application/json")
		json.NewEncoder(w).Encode(reply)
	}
}

type pricedEnv struct {
	*env
	wallet        *testWallet
	token         string
	config        map[string]any
	providerCalls atomic.Int64
}

func pricedSetup(t *testing.T) *pricedEnv {
	t.Helper()
	return pricedPolicy(t, "")
}

func pricedPolicy(t *testing.T, policy string) *pricedEnv {
	t.Helper()
	dir := t.TempDir()
	pub, key, err := ed25519.GenerateKey(nil)
	if err != nil {
		t.Fatal(err)
	}
	enc := base64.RawURLEncoding.EncodeToString
	sign := enc([]byte(`{"alg":"EdDSA","kid":"key"}`)) + "." + enc(fmt.Appendf(nil, `{"iss":"local","exp":%d}`, time.Now().Unix()+3600))
	token := sign + "." + enc(ed25519.Sign(key, []byte(sign)))
	jwks := filepath.Join(dir, "jwks")
	secret := filepath.Join(dir, "secret")
	x := &testWallet{reserves: map[string]string{}, commits: map[string]string{}, releases: map[string]bool{}, secret: "synthetic-internal"}
	x.postpaid, x.admitted = policy == "postpaid", map[string]bool{}
	auth := httptest.NewServer(x.handler(t))
	t.Cleanup(auth.Close)
	write := func(path string, data []byte) {
		if err := os.WriteFile(path, data, 0600); err != nil {
			t.Fatal(err)
		}
	}
	write(jwks, fmt.Appendf(nil, `{"keys":[{"kty":"OKP","crv":"Ed25519","kid":"key","x":"%s","use":"sig","alg":"EdDSA"}]}`, enc(pub)))
	write(secret, []byte(x.secret))
	raw, err := os.ReadFile("testdata/e2e.json")
	if err != nil {
		t.Fatal(err)
	}
	var cfg map[string]any
	if err := json.Unmarshal(raw, &cfg); err != nil {
		t.Fatal(err)
	}
	delete(cfg, "classifiers")
	delete(cfg, "webhooks")
	config := cfg["config"].(map[string]any)
	config["routes"] = map[string]any{"cheap": config["routes"].(map[string]any)["cheap"]}
	config["keys"] = map[string]any{appKey: map[string]any{"routes": []string{"cheap"}}}
	cfg["external_auth"] = map[string]any{"issuer": "local", "jwks_file": jwks, "secret_file": secret, "url": auth.URL + "/authorize"}
	cfg["identity_scope"] = []string{"tenant"}
	rates := map[string]int{"input": 140000, "cache_read": 4200, "cache_write": 140000, "output": 420000, "reasoning": 420000}
	books := map[string]any{}
	for _, name := range []string{"meter", "included", "independent"} {
		rounding := "bucket"
		if name == "meter" {
			rounding = "total"
		}
		books[name] = map[string]any{"unit": "micro", "round": rounding, "merge_reasoning": name == "included", "routes": map[string]any{"cheap": rates}}
	}
	cfg["billing"] = map[string]any{"unit": "requests", "default_plan": "open", "plans": map[string]any{"open": map[string]any{}}, "price_books": books, "pricing_version": "v1", "settlement": map[string]any{"mode": "external", "url": auth.URL, "secret_file": secret}}
	if policy != "" {
		at(cfg, "billing", "settlement")["policy"] = policy
	}
	fixture := filepath.Join(dir, "fixture.json")
	raw, _ = json.Marshal(cfg)
	write(fixture, raw)
	e := &pricedEnv{env: setupWith(t, fixture), wallet: x, token: token}
	raw, err = os.ReadFile(e.cfg)
	if err != nil {
		t.Fatal(err)
	}
	if err := json.Unmarshal(raw, &e.config); err != nil {
		t.Fatal(err)
	}
	up := http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		e.providerCalls.Add(1)
		data, _ := io.ReadAll(r.Body)
		if bytes.Contains(data, []byte("forged")) || bytes.Contains(data, []byte("trusted")) || bytes.Contains(data, []byte(token)) || r.Header.Get("X-Gateway-Secret") != "" || r.Header.Get("Authorization") != "Bearer mock-provider-key" {
			t.Error("provider received caller credentials or untrusted metadata")
		}
		w.Header().Set("Content-Type", "application/json")
		io.WriteString(w, `{"id":"abc","object":"chat.completion","model":"gpt-small","choices":[{"index":0,"message":{"role":"assistant","content":"yes"},"finish_reason":"stop"}],"usage":{"prompt_tokens":8,"prompt_tokens_details":{"cached_tokens":1},"completion_tokens":2,"completion_tokens_details":{"reasoning_tokens":1},"total_tokens":10}}`)
	})
	e.override.Store(&up)
	return e
}
func (e *pricedEnv) request(id string) resp {
	return e.do("POST", "/v1/chat/completions", chatBody("cheap", "text", map[string]any{"metadata": map[string]string{"trace": "forged"}}), map[string]string{"Authorization": "Bearer " + e.token, "Idempotency-Key": id, "X-Label-identity.account": "forged"})
}
func (e *pricedEnv) await(t *testing.T, need func(*testWallet) bool) {
	t.Helper()
	end := time.Now().Add(12 * time.Second)
	for time.Now().Before(end) {
		e.wallet.mu.Lock()
		ok := need(e.wallet)
		e.wallet.mu.Unlock()
		if ok {
			return
		}
		time.Sleep(10 * time.Millisecond)
	}
	t.Fatal("wallet delivery not observed")
}
func (e *pricedEnv) reload(t *testing.T) error {
	t.Helper()
	raw, err := json.Marshal(e.config)
	if err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(e.cfg, raw, 0600); err != nil {
		t.Fatal(err)
	}
	return e.srv.Reload()
}
func at(v any, path ...any) map[string]any {
	for _, k := range path {
		switch k := k.(type) {
		case string:
			v = v.(map[string]any)[k]
		case int:
			v = v.([]any)[k]
		}
	}
	return v.(map[string]any)
}

func TestExternalBooks(t *testing.T) {
	e := pricedSetup(t)
	r := e.request("first")
	if r.Status != 200 {
		t.Fatalf("status %d: %s", r.Status, r.Raw)
	}
	if r.Header.Get("X-Provant-Deployment") != "" || r.Header.Get("X-Provant-Charge") != "" || r.Header.Get("X-Provant-Cost") != "" {
		t.Fatal("internal fields in response")
	}
	if r.Body["model"] != "cheap" || strings.Contains(r.Raw, "gpt-small") {
		t.Errorf("internal name in answer: %s", r.Raw)
	}
	id := r.Header.Get("X-Request-ID")
	e.await(t, func(x *testWallet) bool { return x.commits[id] != "" })
	if r := e.request("first"); r.Status != 409 || e.providerCalls.Load() != 1 {
		t.Errorf("duplicate: %d attempts=%d", r.Status, e.providerCalls.Load())
	}
	page := e.mustAdmin("GET", "/v1/admin/usage/export", nil, 200)
	if strings.Contains(page.Raw, "forged") || strings.Contains(page.Raw, e.token) || strings.Contains(page.Raw, e.wallet.secret) {
		t.Fatal("forged label or secret on ledger")
	}
	events := page.Body["data"].([]any)
	if len(events) != 1 {
		t.Fatalf("events %d", len(events))
	}
	row := events[0].(map[string]any)
	p := row["pricing"].(map[string]any)
	if p["book"] != "included" || p["account"] != "org" || at(p, "attributes")["trace"] != "trusted" || row["id"] != id || p["review"] != nil {
		t.Fatalf("bad binding: %v", row)
	}
	// input=7, cache=1, output=1, reasoning=1. Total rounds once;
	// included rounds output and reasoning as one bucket; independent as two.
	for book, want := range map[string]float64{"meter": 2, "included": 3, "independent": 4} {
		if at(p, "amounts", book)["value"] != want {
			t.Errorf("%s: %v", book, p)
		}
	}
}

func TestExternalDeny(t *testing.T) {
	e := pricedSetup(t)
	if r := e.chat("", "cheap", "text", nil); r.Status != 401 {
		t.Fatalf("app key bypass %d", r.Status)
	}
	h := map[string]string{"Authorization": "Bearer " + e.token}
	for _, field := range []string{"user", "safety_identifier", "provider", "payer", "pricing_version", "account"} {
		r := e.do("POST", "/v1/chat/completions", chatBody("cheap", "a", map[string]any{field: "forged"}), h)
		if r.Status != 400 {
			t.Errorf("override %s: %d", field, r.Status)
		}
	}
	if r := e.do("GET", "/v1/models", nil, h); r.Status != 404 {
		t.Errorf("discovery %d", r.Status)
	}
	if code, _ := rawPost(t, e.gw.URL, [][2]string{{"Authorization", h["Authorization"]}}, []byte(`{"model":"other","model":"cheap","messages":[]}`)); code != 400 {
		t.Errorf("duplicate model: %d", code)
	}
	x := e.wallet
	x.mu.Lock()
	if x.calls != 0 {
		t.Error("unexpected authorization")
	}
	x.deny = true
	x.mu.Unlock()
	if r := e.request("denied"); r.Status != 402 {
		t.Fatalf("denial: %d %s", r.Status, r.Raw)
	}
	x.mu.Lock()
	x.unknown = true
	x.deny = false
	x.mu.Unlock()
	if r := e.request("wrong-book"); r.Status != 503 {
		t.Fatalf("book: %d %s", r.Status, r.Raw)
	}
	e.await(t, func(x *testWallet) bool { return len(x.releases) == 2 })
	if e.providerCalls.Load() != 0 {
		t.Fatal("upstream called on denial")
	}
}

func TestExternalDeliveryRetry(t *testing.T) {
	testDeliveryRetry(t, pricedSetup(t), 1)
}

func TestPostpaidDeliveryRetry(t *testing.T) {
	testDeliveryRetry(t, pricedPolicy(t, "postpaid"), 0)
}

func testDeliveryRetry(t *testing.T, e *pricedEnv, wantHolds int) {
	x := e.wallet
	x.mu.Lock()
	x.lost = true
	x.mu.Unlock()
	r := e.request("lost")
	if r.Status != 200 {
		t.Fatalf("%d %s", r.Status, r.Raw)
	}
	e.await(t, func(x *testWallet) bool { return x.attempts == 1 })
	e.gw.Close()
	e.srv.Close()
	next, err := gateway.New(e.cfg, e.st, adminToken, time.Now)
	if err != nil {
		t.Fatal(err)
	}
	defer next.Close()
	e.await(t, func(x *testWallet) bool {
		return x.attempts >= 2 && len(x.commits) == 1 && len(x.reserves) == wantHolds
	})
	if e.providerCalls.Load() != 1 {
		t.Error("replayed provider on lost acknowledgement")
	}
}

func TestExternalReload(t *testing.T) {
	testPricingReload(t, pricedSetup(t))
}

func TestPostpaidReload(t *testing.T) {
	testPricingReload(t, pricedPolicy(t, "postpaid"))
}

func testPricingReload(t *testing.T, e *pricedEnv) {
	gate := make(chan struct{})
	e.gate.Store(&gate)
	done := make(chan resp, 1)
	go func() { done <- e.request("before") }()
	select {
	case <-e.entered:
	case <-time.After(5 * time.Second):
		close(gate)
		t.Fatal("no provider call")
	}
	at(e.config, "billing")["pricing_version"] = "v2"
	at(e.config, "billing", "price_books", "included", "routes", "cheap")["input"] = 1000000
	err := e.reload(t)
	close(gate)
	if err != nil {
		t.Fatal(err)
	}
	if r := <-done; r.Status != 200 {
		t.Fatalf("before: %d %s", r.Status, r.Raw)
	}
	if r := e.request("after"); r.Status != 200 {
		t.Fatalf("after: %d %s", r.Status, r.Raw)
	}
	page := e.mustAdmin("GET", "/v1/admin/usage/export", nil, 200)
	for i, v := range []float64{3, 9} {
		p := at(page.Body, "data", i, "pricing")
		if !strings.HasPrefix(p["pricing_version"].(string), fmt.Sprintf("v%d:", i+1)) || at(p, "amounts", "included")["value"] != v {
			t.Errorf("repriced %d: %v", i, p)
		}
	}
	delete(at(e.config, "billing", "price_books", "included", "routes", "cheap"), "input")
	if e.reload(t) == nil {
		t.Error("accepted missing input price")
	}
}

func TestExternalReviewAndRelease(t *testing.T) {
	e := pricedSetup(t)
	for i, status := range []int{400, 500, 200, 200, 200} {
		up := http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
			w.Header().Set("Content-Type", "application/json")
			w.WriteHeader(status)
			if status == 200 {
				extra := ""
				if i == 3 {
					extra = `,"usage":{"prompt_tokens":1000001,"completion_tokens":2}`
				} else if i == 4 {
					extra = `,"usage":{"prompt_tokens":9000001,"completion_tokens":2}`
				}
				fmt.Fprint(w, `{"choices":[{"index":0,"message":{"role":"assistant","content":"ok"},"finish_reason":"stop"}]`+extra+`}`)
			} else {
				io.WriteString(w, `{"error":{"message":"failed"}}`)
			}
		})
		e.override.Store(&up)
		r := e.request(fmt.Sprintf("r%d", i))
		if (r.Status == 200) != (status == 200) {
			t.Fatalf("%d: %d %s", i, r.Status, r.Raw)
		}
	}
	// The connection is lost after the usage and before the terminal marker.
	cut := http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		io.Copy(io.Discard, r.Body)
		w.Header().Set("Content-Type", "text/event-stream")
		io.WriteString(w, `data: {"choices":[{"index":0,"delta":{"content":"ok"},"finish_reason":"stop"}],"usage":{"prompt_tokens":8,"completion_tokens":2}}`+"\n\n")
		w.(http.Flusher).Flush()
		panic(http.ErrAbortHandler)
	})
	e.override.Store(&cut)
	e.do("POST", "/v1/chat/completions", chatBody("cheap", "text", map[string]any{"stream": true}), map[string]string{"Authorization": "Bearer " + e.token})
	e.await(t, func(x *testWallet) bool { return len(x.releases) == 1 })
	var n int
	if err := e.st.DB.QueryRowContext(context.Background(), `select count(*) from settlements where state='review'`).Scan(&n); err != nil || n != 5 {
		t.Fatalf("review: %d %v", n, err)
	}
	list := e.mustAdmin("GET", "/v1/admin/settlements/review", nil, 200)
	if len(list.Body["data"].([]any)) != 5 || strings.Contains(list.Raw, e.wallet.secret) || strings.Contains(list.Raw, e.token) {
		t.Fatal("wrong review list")
	}
	if r := e.do("GET", "/v1/admin/settlements/review", nil, map[string]string{"Authorization": "Bearer " + e.token}); r.Status == 200 {
		t.Fatal("public grant can see reviews")
	}
	page := e.mustAdmin("GET", "/v1/admin/usage/export", nil, 200)
	for i, v := range []string{"estimated_usage", "usage_outside_contract", "exceeds_reservation", "incomplete_stream"} {
		p := at(page.Body, "data", i, "pricing")
		if p["review"] != v {
			t.Errorf("want %s, got %v", v, p)
		}
	}
	e.wallet.mu.Lock()
	defer e.wallet.mu.Unlock()
	if len(e.wallet.commits) != 0 {
		t.Error("unconfirmed usage charged")
	}
}

// Only a definite refusal lets the route go on to another target, on every path to a provider.
func TestExternalSecondTarget(t *testing.T) {
	for _, policy := range []string{"postpaid", "reserved"} {
		for _, path := range []string{"chat", "chat stream", "responses stream"} {
			for status, want := range map[int]int32{429: 2, 503: 1, 0: 1} {
				e := pricedPolicy(t, policy)
				route := at(e.config, "config", "routes", "cheap")
				route["on"] = []string{"overloaded", "rate_limited", "server_error", "timeout"}
				route["strategy"] = map[string]any{"fallback": []any{map[string]any{"deployment": "mockoai/fail-small"}, map[string]any{"deployment": "mockoai/gpt-small"}}}
				url, body := "/v1/chat/completions", chatBody("cheap", "text", map[string]any{"stream": path != "chat"})
				if path == "responses stream" {
					at(e.config, "config", "providers", "mockoai")["module"] = "responses/openai"
					url, body = "/v1/responses", map[string]any{"model": "cheap", "input": "text", "stream": true}
				}
				if err := e.reload(t); err != nil {
					t.Fatal(err)
				}
				var hits atomic.Int32
				up := http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
					switch {
					case hits.Add(1) > 1:
						e.up.ServeHTTP(w, r)
					case status == 0:
						panic(http.ErrAbortHandler)
					default:
						w.WriteHeader(status)
					}
				})
				e.override.Store(&up)
				r := e.do("POST", url, body, map[string]string{"Authorization": "Bearer " + e.token})
				var state string
				err := e.st.DB.QueryRow(`select state from settlements`).Scan(&state)
				if err != nil || hits.Load() != want || (r.Status == 200) != (want == 2) || (state == "review") != (want == 1) {
					t.Errorf("%s, %s after %d: HTTP %d, %d dispatched, %s, %v", policy, path, status, r.Status, hits.Load(), state, err)
				}
			}
		}
	}
}

func TestExternalStreamAndResponses(t *testing.T) {
	testExternalStreams(t, pricedSetup(t))
}

func TestPostpaidStreamAndResponses(t *testing.T) {
	testExternalStreams(t, pricedPolicy(t, "postpaid"))
}

func testExternalStreams(t *testing.T, e *pricedEnv) {
	e.override.Store(nil)
	h := map[string]string{"Authorization": "Bearer " + e.token}
	for _, stream := range []bool{false, true} {
		for _, kind := range []string{"chat/completions", "responses"} {
			b := chatBody("cheap", "Calculate", map[string]any{"stream": stream})
			if kind == "responses" {
				b = map[string]any{"model": "cheap", "input": "Calculate", "stream": stream}
			}
			r := e.do("POST", "/v1/"+kind, b, h)
			if r.Status != 200 {
				t.Fatalf("%s %v %d %s", kind, stream, r.Status, r.Raw)
			}
			// The synthetic upstream explicitly names itself in the answer text.
			// The envelope must hide the deployment without censoring that text.
			if strings.Contains(r.Raw, `"model":"gpt-small"`) || strings.Contains(r.Raw, "mockoai") {
				t.Errorf("%s stream=%v: internal model in protocol fields", kind, stream)
			}
			if !stream && !strings.Contains(r.Raw, "Hello from mock gpt-small.") {
				t.Error("rewrote assistant text")
			}
			if stream && !strings.Contains(r.Raw, "[DONE]") && !strings.Contains(r.Raw, "response.completed") {
				t.Errorf("missing terminal: %s", r.Raw)
			}
		}
	}
	e.await(t, func(x *testWallet) bool { return len(x.commits) == 4 })
}
