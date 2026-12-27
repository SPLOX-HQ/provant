package gateway_test

import (
	"bytes"
	"context"
	"encoding/json"
	"fmt"
	"io"
	"net/http"
	"strings"
	"sync/atomic"
	"testing"
	"time"
)

func TestPostpaidIntentAndActuals(t *testing.T) {
	e := pricedPolicy(t, "postpaid")
	gate := make(chan struct{})
	e.gate.Store(&gate)
	defer func() {
		select {
		case <-gate:
		default:
			close(gate)
		}
	}()
	done := make(chan resp, 1)
	go func() { done <- e.request("only") }()
	select {
	case <-e.entered:
	case <-time.After(5 * time.Second):
		t.Fatal("not dispatched")
	}
	var id, body string
	err := e.st.DB.QueryRow(`select request_id,payload from settlements where policy='postpaid' and state='admitted' and book=''`).Scan(&id, &body)
	if err != nil {
		t.Fatal(err)
	}
	var p map[string]any
	if json.Unmarshal([]byte(body), &p) != nil || p["id"] != id || p["user"] != "a" || p["account"] != "org" || at(p, "attributes")["trace"] != "trusted" || p["model"] != "cheap" || !strings.HasPrefix(p["pricing_version"].(string), "v1:") || len(p) != 6 || strings.Contains(body, e.token) {
		t.Fatal("predispatch intent must contain the trusted binding and version alone")
	}
	if e.ledgerRows() != 0 {
		t.Fatal("an intent was charged")
	}
	if r := e.request("only"); r.Status != 409 {
		t.Fatalf("in-flight duplicate: %d", r.Status)
	}
	close(gate)
	r := <-done
	if r.Status != 200 || r.Header.Get("X-Request-ID") != id || e.providerCalls.Load() != 1 {
		t.Fatalf("wrong response: %d", r.Status)
	}
	e.await(t, func(x *testWallet) bool { return x.commits[id] != "" })
	e.wallet.mu.Lock()
	defer e.wallet.mu.Unlock()
	var paid map[string]any
	if err := json.Unmarshal([]byte(e.wallet.commits[id]), &paid); err != nil {
		t.Fatal(err)
	}
	if len(paid) != 8 || paid["pricing_version"] != p["pricing_version"] || at(paid, "attributes")["trace"] != "trusted" || len(at(paid, "tokens")) != 5 || len(at(paid, "amounts")) != 3 {
		t.Error("commit lost admission identity or alternatives")
	}
	for key, n := range map[string]float64{"input": 7, "cache_read": 1, "cache_write": 0, "output": 1, "reasoning": 1} {
		if at(paid, "tokens")[key] != n {
			t.Errorf("counter %s", key)
		}
	}
	for key, n := range map[string]float64{"meter": 2, "included": 3, "independent": 4} {
		if at(paid, "amounts", key)["value"] != n {
			t.Errorf("price %s", key)
		}
	}
	event := at(e.mustAdmin("GET", "/v1/admin/usage/export", nil, 200).Body, "data", 0, "pricing")
	if event["policy"] != "postpaid" || event["reserved"] != nil || event["book"] != nil || event["review"] != nil || event["pricing_version"] != p["pricing_version"] {
		t.Error("bad export")
	}
}

func TestPostpaidDenyAndFailClosed(t *testing.T) {
	e := pricedPolicy(t, "postpaid")
	for _, v := range [][2]int{{402, 402}, {403, 403}, {503, 503}, {500, 503}, {302, 503}} {
		e.wallet.mu.Lock()
		e.wallet.authStatus = v[0]
		e.wallet.mu.Unlock()
		if r := e.request("not-claimed"); r.Status != v[1] {
			t.Fatalf("authorize %d -> %d", v[0], r.Status)
		}
	}
	var n int
	if err := e.st.DB.QueryRow(`select count(*) from settlements`).Scan(&n); err != nil || n != 0 || e.providerCalls.Load() != 0 {
		t.Fatal("denial admitted", err)
	}
	e.wallet.mu.Lock()
	e.wallet.authStatus = 0
	e.wallet.mu.Unlock()
	if r := e.request("not-claimed"); r.Status != 200 {
		t.Fatal(r.Status)
	}
	e.await(t, func(x *testWallet) bool { return len(x.commits) == 1 })
	if _, err := e.st.DB.Exec(`ALTER TABLE settlements RENAME TO inaccessible_settlements`); err != nil {
		t.Fatal(err)
	}
	if r := e.request("store-down"); r.Status < 500 || e.providerCalls.Load() != 1 {
		t.Fatal("dispatch without durable intent", r.Status)
	}
}

func TestPostpaidReviewNoReplay(t *testing.T) {
	e := pricedPolicy(t, "postpaid")
	// Let the router retry on errors, to prove uncertain dispatch suppresses it.
	at(e.config, "config", "routes", "cheap")["on"] = []string{"overloaded", "server_error", "timeout"}
	at(e.config, "config", "routes", "cheap")["retries"] = 2
	if err := e.reload(t); err != nil {
		t.Fatal(err)
	}
	var hits atomic.Int32
	for i, status := range []int{400, 500, 200, 200, 200} {
		up := http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
			hits.Add(1)
			if i == 4 {
				w.Header().Set("Content-Type", "text/event-stream")
				io.WriteString(w, `data: {"choices":[{"index":0,"delta":{"content":"partial"}}],"usage":{"prompt_tokens":8,"completion_tokens":2}}`+"\n\n"+`data: {"error":{"code":429,"message":"Rate limit exceeded"}}`+"\n\ndata: [DONE]\n\n")
				return
			}
			w.Header().Set("Content-Type", "application/json")
			w.WriteHeader(status)
			if status != 200 {
				io.WriteString(w, `{"error":{"message":"failed"}}`)
				return
			}
			extra := ""
			if i == 3 {
				extra = `,"usage":{"prompt_tokens":1000001,"completion_tokens":2}`
			}
			fmt.Fprint(w, `{"choices":[{"index":0,"message":{"role":"assistant","content":"ok"},"finish_reason":"stop"}]`+extra+`}`)
		})
		e.override.Store(&up)
		body := chatBody("cheap", "text", map[string]any{"stream": i == 4, "tools": []any{map[string]any{"type": "function", "function": map[string]any{"name": "lookup", "parameters": map[string]any{"type": "object"}}}}})
		h := map[string]string{"Authorization": "Bearer " + e.token, "Idempotency-Key": fmt.Sprint("case-", i)}
		r := e.do("POST", "/v1/chat/completions", body, h)
		if (status == 200) != (r.Status == 200) || hits.Load() != int32(i+1) {
			t.Fatalf("case %d: %d attempts %d %s", i, r.Status, hits.Load(), r.Raw)
		}
		if i == 4 && (!strings.Contains(r.Raw, "partial") || !strings.Contains(r.Raw, "stream_interrupted") || !strings.Contains(r.Raw, `"status":429`)) {
			t.Fatal("bad cut", r.Raw)
		}
		if i == 1 {
			if r := e.do("POST", "/v1/chat/completions", body, h); r.Status != 409 {
				t.Fatal("retry after ambiguity", r.Status)
			}
		}
	}
	var n int
	if err := e.st.DB.QueryRow(`select count(*) from settlements where state='cancelled'`).Scan(&n); err != nil || n != 1 {
		t.Fatal("rejection was not cancelled", n, err)
	}
	list := e.mustAdmin("GET", "/v1/admin/settlements/review", nil, 200)
	if len(list.Body["data"].([]any)) != 4 || strings.Contains(list.Raw, `"book":`) || strings.Contains(list.Raw, e.token) {
		t.Fatal("wrong review list", list.Raw)
	}
	if n := e.ledgerRows(); n != 3 {
		t.Fatalf("local events: %d", n)
	}
	page := e.mustAdmin("GET", "/v1/admin/usage/export", nil, 200)
	for i, why := range []string{"estimated_usage", "usage_outside_contract", "incomplete_stream"} {
		if got := at(page.Body, "data", i, "pricing")["review"]; got != why {
			t.Errorf("case %d: review %v want %s", i, got, why)
		}
	}
	e.wallet.mu.Lock()
	defer e.wallet.mu.Unlock()
	if e.wallet.attempts != 0 {
		t.Fatal("unsafe debit")
	}
}

// A call its client leaves before the usage is known is closed without a debit under postpaid, where
// nothing is held, and waits for a person under reserved, also while the gateway finishes what it has
// before it stops. No other target is asked. A request the gateway cuts itself then is not the client's
// doing.
func TestExternalClientLeaves(t *testing.T) {
	const chat, responses = "/v1/chat/completions", "/v1/responses"
	for _, policy := range []string{"postpaid", "reserved"} {
		for _, c := range []struct {
			name, path     string
			stream, begins bool
			draining       bool
			cut            bool
		}{
			{name: "a whole answer", path: chat},
			{name: "a stream before its content", path: chat, stream: true},
			{name: "a stream after its content", path: chat, stream: true, begins: true},
			{name: "responses before its content", path: responses, stream: true},
			{name: "responses after its content", path: responses, stream: true, begins: true},
			{name: "while the gateway drains, before the content", path: chat, stream: true, draining: true},
			{name: "while the gateway drains, after the content", path: chat, stream: true, begins: true, draining: true},
			{name: "cut by the gateway before the content", path: chat, stream: true, draining: true, cut: true},
			{name: "cut by the gateway after the content", path: chat, stream: true, begins: true, draining: true, cut: true},
		} {
			t.Run(policy+"/"+c.name, func(t *testing.T) {
				e := pricedPolicy(t, policy)
				route := at(e.config, "config", "routes", "cheap")
				route["on"], route["retries"] = []string{"overloaded", "server_error", "timeout"}, 2
				if c.path == responses {
					at(e.config, "config", "providers", "mockoai")["module"] = "responses/openai"
				}
				if err := e.reload(t); err != nil {
					t.Fatal(err)
				}
				var hits atomic.Int32
				asked := make(chan struct{}, 8)
				up := http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
					io.Copy(io.Discard, r.Body)
					hits.Add(1)
					if c.stream {
						w.Header().Set("Content-Type", "text/event-stream")
						if c.begins && c.path == chat {
							io.WriteString(w, `data: {"choices":[{"index":0,"delta":{"content":"partial"}}]}`+"\n\n")
						} else if c.begins {
							io.WriteString(w, "event: response.output_text.delta\ndata: "+`{"type":"response.output_text.delta","item_id":"m","output_index":0,"content_index":0,"delta":"partial"}`+"\n\n")
						}
						w.(http.Flusher).Flush()
					}
					asked <- struct{}{}
					<-r.Context().Done() // the provider has more to say; the gateway hangs up
				})
				e.override.Store(&up)
				logs := captureLogs(t)
				var body any = chatBody("cheap", "text", map[string]any{"stream": c.stream})
				if c.path == responses {
					body = map[string]any{"model": "cheap", "input": "text", "stream": true}
				}
				raw, _ := json.Marshal(body)
				ctx, leave := context.WithCancel(context.Background())
				defer leave()
				req, _ := http.NewRequestWithContext(ctx, "POST", e.gw.URL+c.path, bytes.NewReader(raw))
				req.Header.Set("Authorization", "Bearer "+e.token)
				req.Header.Set("Content-Type", "application/json")
				answer := make(chan string, 1)
				go func() {
					res, err := http.DefaultClient.Do(req)
					if err != nil {
						answer <- ""
						return
					}
					defer res.Body.Close()
					var got strings.Builder
					buf := make([]byte, 4096)
					for !strings.Contains(got.String(), "partial") {
						n, err := res.Body.Read(buf)
						got.Write(buf[:n])
						if err != nil {
							break
						}
					}
					answer <- got.String()
					<-ctx.Done() // it leaves when the test says so
				}()
				<-asked
				if c.begins {
					if got := <-answer; !strings.Contains(got, "partial") {
						t.Fatalf("no content: %q", got)
					}
				}
				if c.draining {
					e.srv.SetDraining()
				}
				if c.cut {
					e.srv.SetCutting()
				}
				leave()
				state, end := "", time.Now().Add(10*time.Second)
				for state = "admitted"; state == "admitted" || state == "held"; time.Sleep(5 * time.Millisecond) {
					if err := e.st.DB.QueryRow(`select state from settlements`).Scan(&state); err != nil || time.Now().After(end) {
						t.Fatal("not closed", state, err)
					}
				}
				want, member, other, why := "cancelled", "cancelled", "review", any("client_left")
				if policy == "reserved" || c.cut {
					want, member, other = "review", "review", "cancelled"
				}
				if c.cut {
					why = "incomplete_stream"
				}
				if s := logs.String(); !c.cut && strings.Contains(s, "route failed") {
					t.Errorf("a client that left is told as a failure of the route: %s", s)
				}
				if state != want || hits.Load() != 1 {
					t.Errorf("state %s, want %s; %d dispatched", state, want, hits.Load())
				}
				rows := 0
				if c.begins {
					rows = 1
				}
				if n := e.ledgerRows(); n != rows {
					t.Fatalf("%d ledger rows, want %d", n, rows)
				}
				if c.begins {
					// The usage event stays, with what the answer would have cost and why it is not debited.
					p := at(e.mustAdmin("GET", "/v1/admin/usage/export", nil, 200).Body, "data", 0, "pricing")
					if p[member] != why || p[other] != nil || len(at(p, "amounts")) != 3 {
						t.Errorf("pricing %v", p)
					}
				}
				list := e.mustAdmin("GET", "/v1/admin/settlements/review", nil, 200)
				if n := len(list.Body["data"].([]any)); (n == 1) != (want == "review") {
					t.Errorf("%d wait for a person", n)
				}
				time.Sleep(100 * time.Millisecond) // nothing is delivered afterwards either
				e.wallet.mu.Lock()
				defer e.wallet.mu.Unlock()
				if e.wallet.attempts != 0 || len(e.wallet.commits) != 0 || len(e.wallet.releases) != 0 {
					t.Errorf("the wallet heard of it: %d debits, %d releases", e.wallet.attempts, len(e.wallet.releases))
				}
			})
		}
	}
}

func TestPostpaidCannotMixPolicies(t *testing.T) {
	e := pricedPolicy(t, "postpaid")
	settlement := at(e.config, "billing", "settlement")
	settlement["text_bound_overhead"] = map[string]int{}
	if e.reload(t) == nil {
		t.Fatal("accepted reserve-specific tuning")
	}
	delete(settlement, "text_bound_overhead")
	settlement["policy"] = "reserved"
	if e.reload(t) == nil {
		t.Fatal("redirected pending work to another protocol")
	}
	reserved := pricedPolicy(t, "reserved")
	if r := reserved.request("explicit"); r.Status != 200 {
		t.Fatal(r.Status)
	}
	reserved.await(t, func(x *testWallet) bool { return len(x.reserves) == 1 && len(x.commits) == 1 })
}
