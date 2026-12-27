package gateway_test

import (
	"bufio"
	"bytes"
	"encoding/json"
	"fmt"
	"net"
	"net/http"
	"net/url"
	"strings"
	"sync"
	"testing"
)

// rawPost sends a chat request over a plain TCP connection (rawRequest).
func rawPost(t *testing.T, base string, headers [][2]string, body []byte) (int, string) {
	t.Helper()
	return rawRequest(t, base, "POST", "/v1/chat/completions", headers, body)
}

// rawRequest sends a request over a plain TCP connection, so a header may carry bytes Go's client
// refuses to send (NUL, control characters): the status, or 0 when the server hung up.
func rawRequest(t *testing.T, base, method, path string, headers [][2]string, body []byte) (int, string) {
	t.Helper()
	u, _ := url.Parse(base)
	conn, err := net.Dial("tcp", u.Host)
	if err != nil {
		t.Fatal(err)
	}
	defer conn.Close()
	var b bytes.Buffer
	fmt.Fprintf(&b, "%s %s HTTP/1.1\r\nHost: %s\r\nContent-Type: application/json\r\nContent-Length: %d\r\nConnection: close\r\n", method, path, u.Host, len(body))
	for _, h := range headers {
		b.WriteString(h[0] + ": " + h[1] + "\r\n")
	}
	b.WriteString("\r\n")
	b.Write(body)
	conn.Write(b.Bytes())
	resp, err := http.ReadResponse(bufio.NewReader(conn), nil)
	if err != nil {
		return 0, err.Error()
	}
	defer resp.Body.Close()
	var out bytes.Buffer
	out.ReadFrom(resp.Body)
	return resp.StatusCode, out.String()
}

// gatewayErrCode is the code of a gateway error body ({"error": {"code", ..., "provant": {"origin":
// "gateway"}}}), "" for any other body.
func gatewayErrCode(body string) string {
	var b struct {
		Error struct {
			Code    string `json:"code"`
			Provant struct {
				Origin string `json:"origin"`
			} `json:"provant"`
		} `json:"error"`
	}
	if json.Unmarshal([]byte(body), &b) != nil || b.Error.Provant.Origin != "gateway" {
		return ""
	}
	return b.Error.Code
}

// boundaryVariants are the bad values of the boundary checks: NUL, other control characters
// (TAB is the one net/http lets through in a header), invalid UTF-8 and over-long.
var boundaryVariants = []struct{ name, val string }{
	{"NUL", "a\x00b"}, {"a control character (ESC)", "a\x1bb"}, {"DEL", "a\x7fb"}, {"TAB", "a\tb"},
	{"invalid UTF-8", "a\xffb"}, {"257 bytes", strings.Repeat("v", 257)},
}

// TestBoundaryFields: every request-supplied value that reaches the ledger row (a label from the
// body's metadata or an X-Label-* header, the body's user, X-User-Id, X-Request-Id and
// Idempotency-Key) is tried with NUL, other control characters, invalid UTF-8 and over-long. Every
// bad variant is refused with 400 before admission: no upstream call, no ledger row, no counter
// moved (Postgres refuses to store a NUL, so an answer served with one could not be charged). The
// clean variant answers 200 with its row. Run on Postgres and SQLite.
func TestBoundaryFields(t *testing.T) {
	e := setup(t)
	e.mustAdmin("POST", "/v1/admin/users", map[string]any{"id": "fields", "plan": "pro"}, 201)
	long := strings.Repeat("v", 257)
	variants := boundaryVariants
	type source struct {
		name string
		code string // the refusal's code, naming the field
		// req: the headers and the body for a value
		req func(v string) ([][2]string, []byte)
	}
	body := func(extra string) []byte {
		return []byte(`{"model":"cheap","max_tokens":10,"messages":[{"role":"user","content":"hi"}]` + extra + `}`)
	}
	jsonStr := func(v string) string {
		// a JSON string with v's bytes as they are (invalid UTF-8 kept), control characters escaped
		var b strings.Builder
		b.WriteByte('"')
		for i := 0; i < len(v); i++ {
			c := v[i]
			switch {
			case c < 0x20 || c == 0x7f:
				fmt.Fprintf(&b, `\u%04x`, c)
			case c == '"' || c == '\\':
				b.WriteByte('\\')
				b.WriteByte(c)
			default:
				b.WriteByte(c)
			}
		}
		b.WriteByte('"')
		return b.String()
	}
	auth := [2]string{"Authorization", "Bearer " + appKey}
	sources := []source{
		{"metadata label value", "invalid_label", func(v string) ([][2]string, []byte) {
			return [][2]string{auth}, body(`,"user":"fields","metadata":{"team":` + jsonStr(v) + `}`)
		}},
		{"metadata label name", "invalid_label", func(v string) ([][2]string, []byte) {
			return [][2]string{auth}, body(`,"user":"fields","metadata":{` + jsonStr("t"+v) + `:"x"}`)
		}},
		{"X-Label-Team header", "invalid_label", func(v string) ([][2]string, []byte) {
			return [][2]string{auth, {"X-Label-Team", v}}, body(`,"user":"fields"`)
		}},
		{"body user", "invalid_user", func(v string) ([][2]string, []byte) {
			return [][2]string{auth}, body(`,"user":` + jsonStr("fields"+v))
		}},
		{"X-User-Id header", "invalid_user", func(v string) ([][2]string, []byte) {
			return [][2]string{auth, {"X-User-Id", "fields" + v}}, body(``)
		}},
		{"X-Request-Id header", "invalid_request_id", func(v string) ([][2]string, []byte) {
			return [][2]string{auth, {"X-Request-Id", "r" + v}}, body(`,"user":"fields"`)
		}},
		{"Idempotency-Key header", "invalid_idempotency_key", func(v string) ([][2]string, []byte) {
			return [][2]string{auth, {"Idempotency-Key", "k" + v}}, body(`,"user":"fields"`)
		}},
	}
	ledgerRows := e.ledgerRows
	for _, src := range sources {
		for _, v := range variants {
			calls, rows := e.up.Calls.Load(), ledgerRows()
			h, b := src.req(v.val)
			st, out := rawPost(t, e.gw.URL, h, b)
			if st != 400 {
				t.Fatalf("%s with %s: %d %.300s (want 400)", src.name, v.name, st, out)
			}
			// net/http itself refuses a control character in a header, in plain text; every other
			// refusal is the gateway's, its code naming the field and its origin under error.provant.
			if strings.HasPrefix(out, "{") || !strings.HasSuffix(src.name, " header") {
				if code := gatewayErrCode(out); code != src.code {
					t.Fatalf("%s with %s: %.300s (want code %s, error.provant.origin gateway)", src.name, v.name, out, src.code)
				}
			}
			if e.up.Calls.Load() != calls || ledgerRows() != rows {
				t.Fatalf("%s with %s: refused, but the upstream was called or a ledger row written", src.name, v.name)
			}
		}
		calls, rows := e.up.Calls.Load(), ledgerRows()
		clean := "clean-value_1"
		switch src.name {
		case "metadata label name":
			clean = "eam"
		case "body user", "X-User-Id header":
			clean = "" // the user fields
		}
		h, b := src.req(clean)
		st, out := rawPost(t, e.gw.URL, h, b)
		if st != 200 || e.up.Calls.Load() != calls+1 || ledgerRows() != rows+1 {
			t.Fatalf("%s clean: %d (upstream +%d, rows +%d) %.300s", src.name, st, e.up.Calls.Load()-calls, ledgerRows()-rows, out)
		}
		t.Logf("PASS %s: NUL, ESC, DEL, TAB, invalid UTF-8 and 257 bytes refused with 400 before the upstream (no row); the clean value answered 200 with its row", src.name)
	}
	// The admin API refuses such user ids and key names.
	for _, v := range variants[:2] {
		if r := e.admin("POST", "/v1/admin/users", map[string]any{"id": "u" + v.val, "plan": "pro"}); r.Status != 400 {
			t.Fatalf("admin user id with %s: %d %s", v.name, r.Status, r.Raw)
		}
		if r := e.admin("POST", "/v1/admin/keys", map[string]any{"user": "fields", "name": "k" + v.val}); r.Status != 400 {
			t.Fatalf("admin key name with %s: %d %s", v.name, r.Status, r.Raw)
		}
	}
	if r := e.admin("POST", "/v1/admin/users", map[string]any{"id": long, "plan": "pro"}); r.Status != 400 {
		t.Fatalf("admin user id of 257 bytes: %d", r.Status)
	}
	t.Log("PASS the admin API refuses user ids and key names with control characters or over 256 bytes (400)")
}

// TestBoundaryEndpoints: X-User-Id, X-Request-Id, Idempotency-Key and X-Label-* are checked the same
// way on every client endpoint (/v1/chat/completions, /v1/responses, /v1/embeddings and GET
// /v1/models), before the user is resolved. Every bad variant gets 400 (the gateway's code naming
// the field, or net/http's own refusal of a control character), no upstream call and no ledger row;
// the clean value answers 200. Run on Postgres and SQLite.
func TestBoundaryEndpoints(t *testing.T) {
	e := setupWith(t, "testdata/features.json")
	e.mustAdmin("PUT", "/v1/admin/users/fields", map[string]any{"plan": "pro"}, 201)
	auth := [2]string{"Authorization", "Bearer " + appKey}
	endpoints := []struct {
		method, path string
		body         string
		charged      bool // the clean request calls the upstream and writes its ledger row
	}{
		{"POST", "/v1/chat/completions", `{"model":"cheap","max_tokens":10,"messages":[{"role":"user","content":"hi"}],"user":"fields"}`, true},
		{"POST", "/v1/responses", `{"model":"cheap","input":"hi","max_output_tokens":10,"user":"fields"}`, true},
		{"POST", "/v1/embeddings", `{"model":"embed","input":"hi","user":"fields"}`, true},
		{"GET", "/v1/models", ``, false},
	}
	headers := []struct{ name, clean, code string }{
		{"X-User-Id", "fields", "invalid_user"},
		{"X-Request-Id", "r-clean_1", "invalid_request_id"},
		{"Idempotency-Key", "", "invalid_idempotency_key"},
		{"X-Label-Team", "clean-value_1", "invalid_label"},
	}
	ledgerRows := e.ledgerRows
	n := 0
	for _, ep := range endpoints {
		for _, h := range headers {
			for _, v := range boundaryVariants {
				calls, rows := e.up.Calls.Load(), ledgerRows()
				st, out := rawRequest(t, e.gw.URL, ep.method, ep.path, [][2]string{auth, {h.name, h.clean + v.val}}, []byte(ep.body))
				if st != 400 {
					t.Fatalf("%s %s, %s with %s: %d %.300s (want 400)", ep.method, ep.path, h.name, v.name, st, out)
				}
				if strings.HasPrefix(out, "{") {
					if code := gatewayErrCode(out); code != h.code {
						t.Fatalf("%s %s, %s with %s: %.300s (want code %s, error.provant.origin gateway)", ep.method, ep.path, h.name, v.name, out, h.code)
					}
				}
				if e.up.Calls.Load() != calls || ledgerRows() != rows {
					t.Fatalf("%s %s, %s with %s: refused, but the upstream was called or a ledger row written", ep.method, ep.path, h.name, v.name)
				}
				n++
			}
			clean := h.clean
			if h.name == "Idempotency-Key" {
				clean = fmt.Sprintf("k-%s-%d", strings.Trim(ep.path, "/"), n)
			}
			calls, rows := e.up.Calls.Load(), ledgerRows()
			st, out := rawRequest(t, e.gw.URL, ep.method, ep.path, [][2]string{auth, {h.name, clean}}, []byte(ep.body))
			want := 0
			if ep.charged {
				want = 1
			}
			if st != 200 || e.up.Calls.Load() != calls+int64(want) || ledgerRows() != rows+want {
				t.Fatalf("%s %s, %s clean: %d (upstream +%d, rows +%d) %.300s", ep.method, ep.path, h.name, st, e.up.Calls.Load()-calls, ledgerRows()-rows, out)
			}
			if ep.path == "/v1/models" && !strings.Contains(out, `"cheap"`) {
				t.Fatalf("GET /v1/models, %s clean: %.300s (want the model list)", h.name, out)
			}
		}
		t.Logf("PASS %s %s: X-User-Id, X-Request-Id, Idempotency-Key and X-Label-Team with NUL, ESC, DEL, TAB, invalid UTF-8 and 257 bytes refused with 400 (no upstream call, no row); the clean values answered 200", ep.method, ep.path)
	}
}

// TestNulLabelMoney, with PROVANT_LEDGER_WRITERS=1 and PROVANT_LEDGER_BATCH_WAIT_MS=5 (one writer,
// charges batched): mallory's requests carry a NUL in a label while alice sends 100 clean ones at
// the same time. Every NUL request gets 400 with no upstream call, so none can fail a batch it
// shares with clean charges; alice's 100 answers have 100 ledger rows and none carries
// X-Provant-Charge-Error.
func TestNulLabelMoney(t *testing.T) {
	t.Setenv("PROVANT_LEDGER_WRITERS", "1")
	t.Setenv("PROVANT_LEDGER_BATCH_WAIT_MS", "5")
	e := setup(t)
	e.mustAdmin("POST", "/v1/admin/users", map[string]any{"id": "alice", "plan": "pro"}, 201)
	e.mustAdmin("POST", "/v1/admin/users", map[string]any{"id": "mallory", "plan": "pro"}, 201)
	var mu sync.Mutex
	var bad, chargeErr []string
	calls0 := e.up.Calls.Load()
	var wg sync.WaitGroup
	for i := 0; i < 100; i++ {
		wg.Add(2)
		go func() {
			defer wg.Done()
			r := e.chat("alice", "cheap", "hello", nil)
			mu.Lock()
			defer mu.Unlock()
			if r.Status != 200 {
				bad = append(bad, fmt.Sprintf("alice %d %s", r.Status, r.Raw))
			}
			if v := r.Header.Get("X-Provant-Charge-Error"); v != "" {
				chargeErr = append(chargeErr, v)
			}
		}()
		go func(i int) {
			defer wg.Done()
			b, _ := json.Marshal(chatBody("cheap", "SCN=nul", map[string]any{"user": "mallory", "metadata": map[string]any{"team": fmt.Sprintf("a\x00%d", i)}}))
			st, out := rawPost(t, e.gw.URL, [][2]string{{"Authorization", "Bearer " + appKey}}, b)
			mu.Lock()
			defer mu.Unlock()
			if st != 400 || !strings.Contains(out, "invalid_label") {
				bad = append(bad, fmt.Sprintf("mallory %d %s", st, out))
			}
		}(i)
	}
	wg.Wait()
	if len(bad) > 0 {
		t.Fatalf("%d unexpected answers, first: %s", len(bad), bad[0])
	}
	if len(chargeErr) > 0 {
		t.Fatalf("%d answers carry X-Provant-Charge-Error: %s", len(chargeErr), chargeErr[0])
	}
	csv := e.admin("GET", "/v1/admin/ledger.csv", nil).Raw
	alice, mallory := 0, 0
	for _, l := range strings.Split(csv, "\n") {
		if strings.Contains(l, ",alice,") {
			alice++
		}
		if strings.Contains(l, ",mallory,") {
			mallory++
		}
	}
	if alice != 100 || mallory != 0 || e.up.Calls.Load()-calls0 != 100 {
		t.Fatalf("ledger rows: alice %d (want 100), mallory %d (want 0); upstream calls %d (want 100)", alice, mallory, e.up.Calls.Load()-calls0)
	}
	t.Logf("PASS 100 NUL-label requests: 400 invalid_label, none reached the upstream; alice's 100 concurrent answers: 100 ledger rows, no X-Provant-Charge-Error (PROVANT_LEDGER_WRITERS=1, BATCH_WAIT_MS=5)")
}
