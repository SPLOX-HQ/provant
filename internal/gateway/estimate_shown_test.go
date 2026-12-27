package gateway_test

import (
	"bytes"
	"context"
	"encoding/json"
	"io"
	"net/http"
	"os"
	"path/filepath"
	"strings"
	"testing"
	"time"

	"github.com/SPLOX-HQ/provant/internal/gateway"
)

// TestEstimateShown: a charge the core estimated (the provider reported no usage) says so
// wherever a charge is shown, and a charge of the provider's counts says nothing: the ledger record
// (GET /v1/admin/ledger/{request_id}), the export API and its MCP tool export_usage, the
// usage.recorded webhook (estimated: true and estimated_parts, as the core's record has them), the
// CSV's estimated_parts column (empty when not estimated), X-Provant-Charge-Estimated on a
// non-stream answer, the request's log line, the Stripe meter event's payload and the Metronome
// event's properties (estimated_parts), and provant_estimated_charges_total{part}.
func TestEstimateShown(t *testing.T) {
	// e2e.json with the usage.recorded webhook on
	b, err := os.ReadFile("testdata/e2e.json")
	if err != nil {
		t.Fatal(err)
	}
	fixture := filepath.Join(t.TempDir(), "e2e-usage-recorded.json")
	os.WriteFile(fixture, bytes.Replace(b, []byte(`"usage_recorded": false`), []byte(`"usage_recorded": true`), 1), 0o600)
	e := setupWith(t, fixture)
	logs := captureLogs(t)
	e.mustAdmin("POST", "/v1/admin/users", map[string]any{"id": "ev", "plan": "pro"}, 201)
	mapCustomers(e, map[string]map[string]any{"ev": {"stripe": "cus_E", "metronome": "m_E"}})
	in0 := e.metric(`provant_estimated_charges_total{part="input"}`)
	out0 := e.metric(`provant_estimated_charges_total{part="output"}`)
	// estimated: a non-stream answer and a stream, both without usage; reported: one with usage
	est := e.chat("ev", "cheap", "hello nousage", nil)
	if est.Status != 200 || est.Header.Get("X-Provant-Charge") == "" || est.Header.Get("X-Provant-Charge-Estimated") != "input,output" {
		t.Fatalf("estimated answer: %d %v", est.Status, est.Header)
	}
	rep := e.chat("ev", "cheap", "hello", nil)
	if rep.Status != 200 || rep.Header.Get("X-Provant-Charge") == "" || rep.Header.Get("X-Provant-Charge-Estimated") != "" {
		t.Fatalf("reported answer: %d %v", rep.Status, rep.Header)
	}
	hr := e.post("/v1/chat/completions", chatBody("cheap", "hello nousage", map[string]any{"user": "ev", "stream": true}),
		map[string]string{"Authorization": "Bearer " + appKey})
	sb, _ := io.ReadAll(hr.Body)
	hr.Body.Close()
	sid := hr.Header.Get("X-Request-Id")
	if hr.StatusCode != 200 || !strings.Contains(string(sb), "data: [DONE]") || hr.Header.Get("X-Provant-Charge") != "" ||
		hr.Header.Get("X-Provant-Charge-Estimated") != "" || strings.Contains(string(sb), "charge") {
		t.Fatalf("stream: %d %v %s (no amount on a stream's headers or terminal event)", hr.StatusCode, hr.Header, sb)
	}
	estID, repID := est.Header.Get("X-Request-Id"), rep.Header.Get("X-Request-Id")
	if _, ok := e.rowOf(sid, 10*time.Second); !ok {
		t.Fatal("the stream's ledger row")
	}
	t.Log("PASS X-Provant-Charge-Estimated: input,output on the estimated answer, absent on the reported one; no amount on the stream")
	// 1. the ledger record
	wantParts := map[string]string{estID: `["input","output"]`, sid: `["input","output"]`, repID: ""}
	shows := func(where string, m map[string]any, id string) {
		t.Helper()
		est, hasEst := m["estimated"]
		parts, hasParts := m["estimated_parts"]
		pj, _ := json.Marshal(parts)
		switch want := wantParts[id]; {
		case want == "" && (hasEst || hasParts):
			t.Fatalf("%s of %s (reported): estimated %v, estimated_parts %s", where, id, est, pj)
		case want != "" && (est != true || string(pj) != want):
			t.Fatalf("%s of %s (estimated): estimated %v, estimated_parts %s, want true and %s", where, id, est, pj, want)
		}
	}
	for id := range wantParts {
		shows("GET /v1/admin/ledger/{id}", e.mustAdmin("GET", "/v1/admin/ledger/"+id, nil, 200).Body, id)
	}
	t.Log("PASS GET /v1/admin/ledger/{request_id}: estimated true and estimated_parts on the estimated records, neither on the reported one")
	// 2. the export API and its MCP tool
	ex := e.mustAdmin("GET", "/v1/admin/usage/export", nil, 200).Body
	found := 0
	for _, x := range ex["data"].([]any) {
		ev := x.(map[string]any)
		if _, ok := wantParts[ev["id"].(string)]; ok {
			shows("GET /v1/admin/usage/export", ev, ev["id"].(string))
			found++
		}
	}
	if found != 3 {
		t.Fatalf("export: %d of the 3 events", found)
	}
	mcp := func(body string) map[string]any {
		req, _ := http.NewRequest("POST", e.gw.URL+"/v1/admin/mcp", strings.NewReader(body))
		req.Header.Set("content-type", "application/json")
		req.Header.Set("accept", "application/json, text/event-stream")
		req.Header.Set("Authorization", "Bearer "+adminToken)
		r, err := http.DefaultClient.Do(req)
		if err != nil {
			t.Fatal(err)
		}
		defer r.Body.Close()
		var m map[string]any
		json.NewDecoder(r.Body).Decode(&m)
		return m
	}
	mcp(`{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"protocolVersion":"2025-06-18","capabilities":{},"clientInfo":{"name":"t","version":"1"}}}`)
	res := mcp(`{"jsonrpc":"2.0","id":2,"method":"tools/call","params":{"name":"export_usage","arguments":{}}}`)
	sc, _ := res["result"].(map[string]any)["structuredContent"].(map[string]any)
	found = 0
	for _, x := range sc["data"].([]any) {
		ev := x.(map[string]any)
		if _, ok := wantParts[ev["id"].(string)]; ok {
			shows("MCP export_usage", ev, ev["id"].(string))
			found++
		}
	}
	if found != 3 {
		t.Fatalf("MCP export_usage: %d of the 3 events", found)
	}
	t.Log("PASS GET /v1/admin/usage/export and MCP export_usage: estimated and estimated_parts exactly on the estimated events")
	// 3. the usage.recorded webhook
	deadline := time.Now().Add(10 * time.Second)
	for id := range wantParts {
		for {
			recOf := func(m map[string]any) map[string]any {
				d, _ := m["data"].(map[string]any)
				r, _ := d["record"].(map[string]any)
				return r
			}
			hs := e.hooks.of("usage.recorded", func(d map[string]any) bool { // d: the delivery's data
				r, _ := d["record"].(map[string]any)
				return r != nil && r["request_id"] == id
			})
			if len(hs) == 1 {
				shows("the usage.recorded webhook's record", recOf(hs[0].Body), id)
				break
			}
			if time.Now().After(deadline) {
				all := e.hooks.of("usage.recorded", func(map[string]any) bool { return true })
				t.Fatalf("usage.recorded for %s: %d deliveries (of %d usage.recorded: %v)", id, len(hs), len(all), all)
			}
			time.Sleep(50 * time.Millisecond)
		}
	}
	t.Log("PASS usage.recorded: the record carries estimated and estimated_parts exactly when estimated")
	// 4. the CSV
	csv := e.mustAdmin("GET", "/v1/admin/ledger.csv", nil, 200).Raw
	lines := strings.Split(strings.TrimSpace(csv), "\n")
	head := strings.Split(lines[0], ",")
	if head[len(head)-1] != "estimated_parts" {
		t.Fatalf("CSV header %q: the last column is not estimated_parts", lines[0])
	}
	for _, l := range lines[1:] {
		for id, want := range wantParts {
			if !strings.Contains(l, id) {
				continue
			}
			w := strings.NewReplacer(`[`, "", `]`, "", `"`, "").Replace(want)
			if w != "" {
				w = `"` + w + `"` // a value with a comma is quoted
			}
			if !strings.HasSuffix(l, ","+w) {
				t.Fatalf("CSV row of %s: %q, want it to end with ,%s", id, l, w)
			}
		}
	}
	t.Log("PASS /v1/admin/ledger.csv: the estimated_parts column (\"input,output\" on the estimated rows, empty on the reported one)")
	// 5. the log line
	var withParts, without int
	for _, l := range strings.Split(logs.String(), "\n") {
		if !strings.Contains(l, "msg=request") {
			continue
		}
		switch {
		case strings.Contains(l, "request_id="+estID) && strings.Contains(l, "estimated_parts=input,output"):
			withParts++
		case strings.Contains(l, "request_id="+repID) && !strings.Contains(l, "estimated_parts"):
			without++
		}
	}
	if withParts != 1 || without != 1 {
		t.Fatalf("log lines: %d with estimated_parts for the estimated request, %d without for the reported one:\n%s", withParts, without, logs.String())
	}
	t.Log("PASS the request log line names estimated_parts=input,output when estimated, nothing otherwise")
	// 6. Stripe and Metronome
	ctx := context.Background()
	mb, url := newBilling(t, "sk_test_mock")
	x, err := e.srv.AddExporter(gateway.ExportConfig{Name: "stripe", URL: url, Key: "sk_test_mock", Meter: "llm_tokens", Value: "tokens",
		Batch: 10, Backoff: time.Millisecond, MaxBackoff: 5 * time.Millisecond})
	if err != nil {
		t.Fatal(err)
	}
	if err := x.RunOnce(ctx); err != nil {
		t.Fatal(err)
	}
	n := 0
	for _, ev := range mb.Stripe() {
		id := ev.Get("identifier")
		want, ok := wantParts[id]
		if !ok {
			continue
		}
		n++
		w := strings.NewReplacer(`[`, "", `]`, "", `"`, "").Replace(want)
		if got := ev.Get("payload[estimated_parts]"); got != w {
			t.Fatalf("Stripe meter event of %s: payload[estimated_parts] %q, want %q", id, got, w)
		}
	}
	if n != 3 {
		t.Fatalf("Stripe: %d of the 3 events", n)
	}
	mm, murl := newBilling(t, "mtr_mock")
	y, _ := e.srv.AddExporter(gateway.ExportConfig{Name: "metronome", URL: murl, Key: "mtr_mock", Event: "llm_usage",
		Batch: 10, Backoff: time.Millisecond, MaxBackoff: 5 * time.Millisecond})
	if err := y.RunOnce(ctx); err != nil {
		t.Fatal(err)
	}
	n = 0
	for id, ev := range mm.Metronome() {
		want, ok := wantParts[id]
		if !ok {
			continue
		}
		n++
		p := ev["properties"].(map[string]any)
		got, has := p["estimated_parts"]
		w := strings.NewReplacer(`[`, "", `]`, "", `"`, "").Replace(want)
		if (w == "" && has) || (w != "" && got != w) {
			t.Fatalf("Metronome event of %s: properties.estimated_parts %v (present %v), want %q", id, got, has, w)
		}
	}
	if n != 3 {
		t.Fatalf("Metronome: %d of the 3 events", n)
	}
	t.Log("PASS Stripe payload[estimated_parts] and Metronome properties.estimated_parts on the estimated events only")
	// 7. the metric
	if e.metric(`provant_estimated_charges_total{part="input"}`) != in0+2 || e.metric(`provant_estimated_charges_total{part="output"}`) != out0+2 {
		t.Fatalf("provant_estimated_charges_total: input %v -> %v, output %v -> %v (want +2 each)", in0,
			e.metric(`provant_estimated_charges_total{part="input"}`), out0, e.metric(`provant_estimated_charges_total{part="output"}`))
	}
	t.Log("PASS provant_estimated_charges_total{part}: +1 per estimated part of each committed estimated charge")
}
