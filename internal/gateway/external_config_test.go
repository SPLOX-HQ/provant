package gateway_test

import (
	"encoding/json"
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestExternalStrictConfig(t *testing.T) {
	e := pricedSetup(t)
	cfg, _ := json.Marshal(e.config)
	for i, f := range []func(map[string]any){
		func(m map[string]any) { m["external_auth"] = nil },
		func(m map[string]any) { at(m, "external_auth")["audienc"] = "misconfigured" },
		func(m map[string]any) { at(m, "billing", "plans", "open")["prepaid"] = true },
		func(m map[string]any) { at(m, "billing", "settlement")["url"] = "http://example.test/" },
		func(m map[string]any) { at(m, "billing", "settlement")["policy"] = "other" },
		func(m map[string]any) { at(m, "billing", "settlement")["policy"] = nil },
		func(m map[string]any) { at(m, "billing", "settlement")["policy"] = "" },
		func(m map[string]any) { at(m, "billing", "settlement")["policy"] = "postpaid" },
		func(m map[string]any) { at(m, "billing", "settlement")["url"] = "https://example.test/" },
		func(m map[string]any) { delete(at(m, "billing", "price_books", "meter", "routes"), "cheap") },
		func(m map[string]any) { at(m, "billing", "price_books", "meter", "routes", "cheap")["output"] = -1 },
		func(m map[string]any) { at(m, "billing", "price_books", "meter", "routes", "cheap")["input"] = nil },
		func(m map[string]any) { at(m, "billing", "price_books", "included", "routes", "cheap")["output"] = 42 },
		func(m map[string]any) { at(m, "billing", "price_books", "meter")["round"] = "approx" },
		func(m map[string]any) {
			at(m, "billing", "price_books", "meter", "routes", "cheap")["input"] = int64(9223372036854775807)
		},
		func(m map[string]any) { at(m, "billing")["pricing_version"] = "" },
	} {
		e.config = nil
		if err := json.Unmarshal(cfg, &e.config); err != nil {
			t.Fatal(err)
		}
		f(e.config)
		if err := e.reload(t); err == nil {
			t.Errorf("unsafe config %d accepted", i)
		}
	}
	if r := e.request("after-bad-reloads"); r.Status != 200 {
		t.Fatalf("refused reload replaced state: %d %s", r.Status, r.Raw)
	}
	if err := os.Remove(at(e.config, "external_auth")["jwks_file"].(string)); err != nil {
		t.Fatal(err)
	}
	if r := e.request("keys-lost"); r.Status != 503 || e.providerCalls.Load() != 1 {
		t.Errorf("lost keys: %d", r.Status)
	}
}

func TestExternalStandaloneQuotes(t *testing.T) {
	raw, err := os.ReadFile("testdata/e2e.json")
	if err != nil {
		t.Fatal(err)
	}
	var cfg map[string]any
	if err := json.Unmarshal(raw, &cfg); err != nil {
		t.Fatal(err)
	}
	rates := map[string]any{}
	for route := range at(cfg, "config", "routes") {
		rates[route] = map[string]int64{"input": 0, "cache_read": 0, "cache_write": 0, "output": 0, "reasoning": 0}
	}
	at(cfg, "billing")["default_plan"] = "free"
	at(cfg, "billing")["pricing_version"] = "test"
	at(cfg, "billing")["price_books"] = map[string]any{"report": map[string]any{"unit": "credits", "round": "total", "routes": rates}}
	raw, _ = json.Marshal(cfg)
	p := filepath.Join(t.TempDir(), "cfg")
	if err := os.WriteFile(p, raw, 0600); err != nil {
		t.Fatal(err)
	}
	e := setupWith(t, p)
	if r := e.chat("alice", "cheap", "example", nil); r.Status != 200 {
		t.Fatalf("%d %s", r.Status, r.Raw)
	}
	page := e.mustAdmin("GET", "/v1/admin/usage/export", nil, 200)
	snap := at(page.Body, "data", 0, "pricing")
	if snap["book"] != nil || at(snap, "amounts", "report")["value"] != float64(0) {
		t.Fatal(snap)
	}
}

func TestExternalConcurrent(t *testing.T) {
	e := pricedSetup(t)
	n := 10
	ch := make(chan resp, n)
	for i := range n {
		go func() { ch <- e.request(fmt.Sprintf("same-%d", i%2)) }()
	}
	success := 0
	for range n {
		r := <-ch
		if r.Status == 200 {
			success++
		} else if r.Status != 409 {
			t.Errorf("unexpected status %d: %s", r.Status, r.Raw)
		}
	}
	if success != 2 || e.providerCalls.Load() != 2 {
		t.Fatalf("%d successes %d dispatched", success, e.providerCalls.Load())
	}
	e.await(t, func(x *testWallet) bool { return len(x.reserves) == 2 && len(x.commits) == 2 })
	if r := e.do("POST", "/v1/chat/completions", chatBody("cheap", "text", map[string]any{"n": 2}), map[string]string{"Authorization": "Bearer " + e.token}); r.Status != 400 || !strings.Contains(r.Raw, "invalid_request") {
		t.Errorf("multi: %d %s", r.Status, r.Raw)
	}
}
