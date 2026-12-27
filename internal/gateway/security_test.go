package gateway_test

import (
	"bytes"
	"crypto/ecdsa"
	"crypto/elliptic"
	"crypto/rand"
	"crypto/sha256"
	"crypto/tls"
	"crypto/x509"
	"crypto/x509/pkix"
	"encoding/hex"
	"encoding/json"
	"encoding/pem"
	"io"
	"log/slog"
	"math/big"
	"net"
	"net/http"
	"net/http/httptest"
	"os"
	"path/filepath"
	"strings"
	"sync"
	"testing"
	"time"

	"github.com/SPLOX-HQ/provant/internal/besttime"
	"github.com/SPLOX-HQ/provant/internal/gateway"
)

// reconfigure merges keys into the test config file and reloads the gateway.
func (e *env) reconfigure(add map[string]any) {
	e.t.Helper()
	b, err := os.ReadFile(e.cfg)
	if err != nil {
		e.t.Fatal(err)
	}
	// Top-level members only: the config and billing sections stay the file's bytes (the core
	// reads members in their order, which re-encoding a map would sort).
	var m map[string]json.RawMessage
	json.Unmarshal(b, &m)
	for k, v := range add {
		if v == nil {
			delete(m, k)
		} else {
			m[k], _ = json.Marshal(v)
		}
	}
	b, _ = json.MarshalIndent(m, "", "  ")
	os.WriteFile(e.cfg, b, 0o600)
	if err := e.srv.Reload(); err != nil {
		e.t.Fatalf("reload: %v", err)
	}
}

func (e *env) as(token, method, path string, body any) resp {
	return e.do(method, path, body, map[string]string{"Authorization": "Bearer " + token})
}

func mcpCall(e *env, token, body string) (int, string) {
	req, _ := http.NewRequest("POST", e.gw.URL+"/v1/admin/mcp", strings.NewReader(body))
	req.Header.Set("content-type", "application/json")
	req.Header.Set("Authorization", "Bearer "+token)
	r, err := http.DefaultClient.Do(req)
	if err != nil {
		e.t.Fatal(err)
	}
	defer r.Body.Close()
	b, _ := io.ReadAll(r.Body)
	return r.StatusCode, string(b)
}

// Admin tokens with ids and scopes: a read token reads and is refused every mutation (REST and
// MCP tools) with 403; a write token's changes are audited with its id; tokens given by file are
// rotated by a reload (the old one 401 at once, the new one works) without a restart; a token kept
// only as its sha256 works; a bad token list is refused and the old tokens stay.
func TestAdminTokenScopes(t *testing.T) {
	e := setup(t)
	dir := t.TempDir()
	writeFile := filepath.Join(dir, "ops-write.token")
	os.WriteFile(writeFile, []byte("write-token-v1-abcdef\n"), 0o600)
	listFile := filepath.Join(dir, "tokens.json")
	os.WriteFile(listFile, []byte(`[{"id":"ci-read","scopes":["read"],"token":"ci-read-token-v1"}]`), 0o600)
	t.Setenv("PROVANT_ADMIN_TOKENS_FILE", listFile)
	hashed := sha256.Sum256([]byte("hashed-only-token"))
	e.reconfigure(map[string]any{"admin_tokens": []any{
		map[string]any{"id": "ops-read", "scopes": []any{"read"}, "token": "read-token-abcdef"},
		map[string]any{"id": "ops-write", "scopes": []any{"read", "write"}, "token_file": writeFile},
		map[string]any{"id": "only-write", "scopes": []any{"write"}, "token": "write-only-token-abcdef"},
		map[string]any{"id": "hashed", "scopes": []any{"read", "write"}, "token_sha256": hex.EncodeToString(hashed[:])},
	}})
	// read scope: reads yes, mutations 403
	if r := e.as("read-token-abcdef", "GET", "/v1/admin/users", nil); r.Status != 200 {
		t.Fatalf("read token GET users: %d %s", r.Status, r.Raw)
	}
	if r := e.as("read-token-abcdef", "POST", "/v1/admin/users", map[string]any{"id": "nope", "plan": "free"}); r.Status != 403 {
		t.Fatalf("read token POST users: %d %s", r.Status, r.Raw)
	}
	if r := e.as("read-token-abcdef", "POST", "/v1/admin/reload", nil); r.Status != 403 {
		t.Fatalf("read token reload: %d", r.Status)
	}
	if st, b := mcpCall(e, "read-token-abcdef", `{"jsonrpc":"2.0","id":1,"method":"tools/call","params":{"name":"create_user","arguments":{"body":{"id":"nope2","plan":"free"}}}}`); st != 403 || !strings.Contains(b, "no write scope") {
		t.Fatalf("read token MCP create_user: %d %s", st, b)
	}
	if st, b := mcpCall(e, "write-only-token-abcdef", `{"jsonrpc":"2.0","id":4,"method":"tools/call","params":{"name":"list_users","arguments":{}}}`); st != 403 || !strings.Contains(b, "no read scope") {
		t.Fatalf("write-only token MCP list_users: %d %s", st, b)
	}
	if st, b := mcpCall(e, "read-token-abcdef", `{"jsonrpc":"2.0","id":2,"method":"tools/call","params":{"name":"list_users","arguments":{}}}`); st != 200 || strings.Contains(b, `"isError":true`) {
		t.Fatalf("read token MCP list_users: %d %s", st, b)
	}
	if r := e.as("ci-read-token-v1", "GET", "/v1/admin/users", nil); r.Status != 200 {
		t.Fatalf("token of PROVANT_ADMIN_TOKENS_FILE: %d", r.Status)
	}
	if r := e.as("ci-read-token-v1", "DELETE", "/v1/admin/users/x", nil); r.Status != 403 {
		t.Fatalf("file read token DELETE: %d", r.Status)
	}
	// write scope: audited with the token id
	e.mustAdminAs("write-token-v1-abcdef", "POST", "/v1/admin/users", map[string]any{"id": "w1", "plan": "free"}, 201)
	e.mustAdminAs("hashed-only-token", "POST", "/v1/admin/users", map[string]any{"id": "w2", "plan": "free"}, 201)
	if st, b := mcpCall(e, "write-token-v1-abcdef", `{"jsonrpc":"2.0","id":3,"method":"tools/call","params":{"name":"create_user","arguments":{"body":{"id":"w3","plan":"free"}}}}`); st != 200 || strings.Contains(b, `"isError":true`) {
		t.Fatalf("write token MCP create_user: %d %s", st, b)
	}
	rows := auditRows(t, e.st)
	byTarget := map[string][2]string{}
	for _, r := range rows {
		var after struct {
			ID string `json:"id"`
		}
		json.Unmarshal(r.After, &after)
		byTarget["user:"+after.ID] = [2]string{r.Actor, r.TokenID}
	}
	if byTarget["user:w1"] != [2]string{"admin:ops-write", "ops-write"} || byTarget["user:w2"] != [2]string{"admin:hashed", "hashed"} ||
		byTarget["user:w3"] != [2]string{"mcp", "ops-write"} {
		t.Fatalf("audit actors/token ids: %v", byTarget)
	}
	// PROVANT_ADMIN_TOKEN is the token "admin" with every scope
	e.mustAdmin("POST", "/v1/admin/users", map[string]any{"id": "w4", "plan": "free"}, 201)
	// rotation without restart
	os.WriteFile(writeFile, []byte("write-token-v2-123456\n"), 0o600)
	os.WriteFile(listFile, []byte(`[{"id":"ci-read","scopes":["read"],"token":"ci-read-token-v2"}]`), 0o600)
	if r := e.as("write-token-v1-abcdef", "GET", "/v1/admin/users", nil); r.Status != 200 {
		t.Fatalf("before the reload the old token still works: %d", r.Status)
	}
	e.mustAdmin("POST", "/v1/admin/reload", nil, 200)
	for tok, want := range map[string]int{"write-token-v1-abcdef": 401, "write-token-v2-123456": 200, "ci-read-token-v1": 401, "ci-read-token-v2": 200} {
		if r := e.as(tok, "GET", "/v1/admin/users", nil); r.Status != want {
			t.Fatalf("after rotation, a token: %d, want %d", r.Status, want)
		}
	}
	// a bad list is refused and the tokens in force stay
	os.WriteFile(listFile, []byte(`[{"id":"bad","scopes":["root"],"token":"x"}]`), 0o600)
	if r := e.admin("POST", "/v1/admin/reload", nil); r.Status == 200 {
		t.Fatalf("a token with an unknown scope was accepted")
	}
	if r := e.as("ci-read-token-v2", "GET", "/v1/admin/users", nil); r.Status != 200 {
		t.Fatalf("after a refused reload the tokens in force stay: %d", r.Status)
	}
	t.Logf("PASS admin tokens: read 403 on REST and MCP mutations, audit token ids %v, rotation by reload (old 401, new 200)", byTarget)
}

func (e *env) mustAdminAs(token, method, path string, body any, want int) resp {
	e.t.Helper()
	r := e.as(token, method, path, body)
	if r.Status != want {
		e.t.Fatalf("%s %s: %d %s", method, path, r.Status, r.Raw)
	}
	return r
}

// The gateway's own limits: body size 413, header size 431, streams per user and in all 429, the
// admin API's rate 429, failed authentications 429 (admin tokens and virtual keys), the upstream
// timeout.
func TestLimits(t *testing.T) {
	e := setup(t)
	e.reconfigure(map[string]any{"limits": map[string]any{"max_body_bytes": 4096, "max_header_bytes": 4096,
		"max_streams_per_user": 1, "max_streams": 2, "upstream_timeout_seconds": 1, "admin_rps": 1, "admin_burst": 1000,
		"auth_fail_max": 3, "auth_fail_window_seconds": 60, "auth_fail_block_seconds": 60}})
	e.mustAdmin("POST", "/v1/admin/users", map[string]any{"id": "alice", "plan": "pro"}, 201)
	e.mustAdmin("POST", "/v1/admin/users", map[string]any{"id": "bob", "plan": "pro"}, 201)
	e.mustAdmin("POST", "/v1/admin/users", map[string]any{"id": "carol", "plan": "pro"}, 201)

	// body
	if r := e.chat("alice", "default", strings.Repeat("x", 5000), nil); r.Status != 413 {
		t.Fatalf("large body: %d %s", r.Status, r.Raw)
	}
	if r := e.chat("alice", "default", "small", nil); r.Status != 200 {
		t.Fatalf("small body: %d %s", r.Status, r.Raw)
	}
	// headers: on a listener made by HTTPServer, as cmd/provant makes it
	hs := e.srv.HTTPServer("127.0.0.1:0", e.srv.Handler())
	ln, _ := net.Listen("tcp", "127.0.0.1:0")
	go hs.Serve(ln)
	defer hs.Close()
	req, _ := http.NewRequest("GET", "http://"+ln.Addr().String()+"/healthz", nil)
	req.Header.Set("X-Big", strings.Repeat("y", 8192))
	if r, err := http.DefaultClient.Do(req); err != nil || r.StatusCode != 431 {
		t.Fatalf("large header: %v %v", r, err)
	}

	// streams: alice holds one, bob holds one (the upstream is held), then alice again (per user)
	// and carol (in all) are refused with 429
	g := make(chan struct{})
	e.gate.Store(&g)
	var wg sync.WaitGroup
	for _, u := range []string{"alice", "bob"} {
		wg.Add(1)
		go func(u string) {
			defer wg.Done()
			r := e.do("POST", "/v1/chat/completions", chatBody("default", "hold", map[string]any{"user": u, "stream": true}),
				map[string]string{"Authorization": "Bearer " + appKey})
			if r.Status != 200 {
				t.Errorf("held stream of %s: %d", u, r.Status)
			}
		}(u)
		<-e.entered
	}
	r1 := e.do("POST", "/v1/chat/completions", chatBody("default", "x", map[string]any{"user": "alice", "stream": true}),
		map[string]string{"Authorization": "Bearer " + appKey})
	r2 := e.do("POST", "/v1/chat/completions", chatBody("default", "x", map[string]any{"user": "carol", "stream": true}),
		map[string]string{"Authorization": "Bearer " + appKey})
	e.gate.Store(nil)
	close(g)
	wg.Wait()
	if r1.Status != 429 || errCode(r1) != "streams_user" || r2.Status != 429 || errCode(r2) != "streams_global" {
		t.Fatalf("stream limits: alice %d %s, carol %d %s", r1.Status, r1.Raw, r2.Status, r2.Raw)
	}
	if r := e.do("POST", "/v1/chat/completions", chatBody("default", "x", map[string]any{"user": "carol", "stream": true}),
		map[string]string{"Authorization": "Bearer " + appKey}); r.Status != 200 {
		t.Fatalf("a stream after the others ended: %d", r.Status)
	}

	// upstream timeout: a held upstream is given up after 1 s (the fastest of up to 3 runs within 5 s)
	var r resp
	took := besttime.Within(t, "a held upstream given up (upstream timeout 1 s)", 5*time.Second, func(run int) time.Duration {
		g2 := make(chan struct{})
		e.gate.Store(&g2)
		t0 := time.Now()
		r = e.chat("bob", "default", "slow", nil)
		took := time.Since(t0)
		e.gate.Store(nil)
		close(g2)
		if r.Status == 200 {
			t.Fatalf("upstream timeout: %d after %v", r.Status, took)
		}
		return took
	})

	// the admin API's rate: 1 per second after a burst of 2
	e.reconfigure(map[string]any{"limits": map[string]any{"admin_rps": 1, "admin_burst": 2,
		"auth_fail_max": 3, "auth_fail_window_seconds": 60, "auth_fail_block_seconds": 60}})
	var codes []int
	for i := 0; i < 4; i++ {
		codes = append(codes, e.admin("GET", "/v1/admin/users", nil).Status)
	}
	if codes[0] != 200 || codes[3] != 429 {
		t.Fatalf("admin rate: %v", codes)
	}
	time.Sleep(1100 * time.Millisecond)

	// failed authentications: 3 wrong admin tokens, then even the right one is 429 from this
	// address; a wrong virtual key counts as well
	var fails []int
	for i := 0; i < 3; i++ {
		fails = append(fails, e.as("wrong-token", "GET", "/v1/admin/users", nil).Status)
	}
	blocked := e.admin("GET", "/v1/admin/users", nil)
	vk := e.as("sk-u-not-a-key", "POST", "/v1/chat/completions", chatBody("default", "x", nil))
	if fails[0] != 401 || fails[2] != 401 || blocked.Status != 429 || errCode(blocked) != "auth_failures" || vk.Status != 429 {
		t.Fatalf("auth failures: %v then %d %s, virtual key %d", fails, blocked.Status, blocked.Raw, vk.Status)
	}
	t.Logf("PASS limits: body 413, header 431, streams 429 (user, global), upstream timeout %v -> %d, admin rate %v, auth failures %v then 429",
		took.Round(time.Millisecond), r.Status, codes, fails)
}

// /healthz is 200 while the process lives; /readyz is 200 with the database, a handle and the
// core, 503 when the database is gone; /metrics needs a token with the metrics (or read) scope and
// has every family after traffic.
func TestMetricsHealth(t *testing.T) {
	e := setup(t)
	t.Setenv("PROVANT_METRICS_TOKEN", "metrics-only-token")
	e.mustAdmin("POST", "/v1/admin/reload", nil, 200)
	e.mustAdmin("POST", "/v1/admin/users", map[string]any{"id": "alice", "plan": "pro"}, 201)
	e.chat("alice", "default", "hello", nil)
	e.do("POST", "/v1/chat/completions", chatBody("default", "s", map[string]any{"user": "alice", "stream": true}),
		map[string]string{"Authorization": "Bearer " + appKey})
	e.chat("nobody", "default", "refused", nil)
	if r := e.do("GET", "/metrics", nil, nil); r.Status != 401 {
		t.Fatalf("/metrics without a token: %d", r.Status)
	}
	if r := e.as(appKey, "GET", "/metrics", nil); r.Status != 401 {
		t.Fatalf("/metrics with an app key: %d", r.Status)
	}
	m := e.as("metrics-only-token", "GET", "/metrics", nil)
	if m.Status != 200 {
		t.Fatalf("/metrics: %d", m.Status)
	}
	if r := e.as("metrics-only-token", "GET", "/v1/admin/users", nil); r.Status != 403 {
		t.Fatalf("a metrics token on the admin API: %d", r.Status)
	}
	for _, f := range []string{"provant_requests_total", "provant_gateway_overhead_seconds_bucket", "provant_upstream_latency_seconds_bucket",
		"provant_streams_active", "provant_streams_total", "provant_core_call_seconds_bucket{command=\"admit_h\"",
		"provant_admit_refusals_total", "provant_ledger_tx_seconds_bucket", "provant_ledger_tx_conflicts_total",
		"provant_webhook_outbox_pending", "provant_webhook_outbox_oldest_age_seconds", "provant_webhook_outbox_dead", "provant_webhook_deliveries_total", "provant_handle_loads_total", "provant_handles_live",
		"provant_config_reloads_total", "go_sql_open_connections", "go_goroutines", "process_resident_memory_bytes"} {
		if f == "go_sql_open_connections" {
			continue // registered by cmd/provant (metrics.RegisterDB); scripts/test-observability.sh checks it on the binary
		}
		if !strings.Contains(m.Raw, f) {
			t.Fatalf("/metrics has no %s", f)
		}
	}
	if r := e.do("GET", "/healthz", nil, nil); r.Status != 200 {
		t.Fatalf("/healthz %d", r.Status)
	}
	if r := e.do("GET", "/readyz", nil, nil); r.Status != 200 {
		t.Fatalf("/readyz %d %s", r.Status, r.Raw)
	}
	e.st.DB.Close()
	r := e.do("GET", "/readyz", nil, nil)
	if r.Status != 503 || !strings.Contains(r.Raw, "unreachable") {
		t.Fatalf("/readyz without the database: %d %s", r.Status, r.Raw)
	}
	if r := e.do("GET", "/healthz", nil, nil); r.Status != 200 {
		t.Fatalf("/healthz without the database %d", r.Status)
	}
	t.Logf("PASS /metrics 401 without token, families present; /readyz 200 then 503 (%s)", r.Raw)
}

// Built-in TLS: the config's tls files serve HTTPS.
func TestTLS(t *testing.T) {
	e := setup(t)
	dir := t.TempDir()
	certFile, keyFile := filepath.Join(dir, "cert.pem"), filepath.Join(dir, "key.pem")
	pool := selfSigned(t, certFile, keyFile)
	e.reconfigure(map[string]any{"tls": map[string]any{"cert_file": certFile, "key_file": keyFile}})
	cert, key := e.srv.TLSFiles()
	hs := e.srv.HTTPServer("127.0.0.1:0", e.srv.Handler())
	ln, _ := net.Listen("tcp", "127.0.0.1:0")
	go hs.ServeTLS(ln, cert, key)
	defer hs.Close()
	c := &http.Client{Transport: &http.Transport{TLSClientConfig: &tls.Config{RootCAs: pool}}}
	r, err := c.Get("https://" + ln.Addr().String() + "/healthz")
	if err != nil || r.StatusCode != 200 || r.TLS == nil {
		t.Fatalf("https: %v %v", r, err)
	}
	r.Body.Close()
	b, _ := os.ReadFile(e.cfg)
	os.WriteFile(e.cfg, bytes.Replace(b, []byte(`"key_file":`), []byte(`"key_file_x":`), 1), 0o600)
	if err := e.srv.Reload(); err == nil || !strings.Contains(err.Error(), "tls needs both") {
		t.Fatalf("a cert without a key: %v", err)
	}
	t.Logf("PASS built-in TLS: %s; a cert without a key is refused", tls.VersionName(r.TLS.Version))
}

func selfSigned(t *testing.T, certFile, keyFile string) *x509.CertPool {
	k, _ := ecdsa.GenerateKey(elliptic.P256(), rand.Reader)
	tpl := &x509.Certificate{SerialNumber: big.NewInt(1), Subject: pkix.Name{CommonName: "127.0.0.1"},
		NotBefore: time.Now().Add(-time.Hour), NotAfter: time.Now().Add(time.Hour), IPAddresses: []net.IP{net.ParseIP("127.0.0.1")},
		KeyUsage: x509.KeyUsageDigitalSignature, ExtKeyUsage: []x509.ExtKeyUsage{x509.ExtKeyUsageServerAuth}}
	der, err := x509.CreateCertificate(rand.Reader, tpl, tpl, &k.PublicKey, k)
	if err != nil {
		t.Fatal(err)
	}
	kb, _ := x509.MarshalECPrivateKey(k)
	os.WriteFile(certFile, pem.EncodeToMemory(&pem.Block{Type: "CERTIFICATE", Bytes: der}), 0o600)
	os.WriteFile(keyFile, pem.EncodeToMemory(&pem.Block{Type: "EC PRIVATE KEY", Bytes: kb}), 0o600)
	c, _ := x509.ParseCertificate(der)
	p := x509.NewCertPool()
	p.AddCert(c)
	return p
}

// syncBuf is a log sink.
type syncBuf struct {
	mu sync.Mutex
	b  bytes.Buffer
}

func (s *syncBuf) Write(p []byte) (int, error) {
	s.mu.Lock()
	defer s.mu.Unlock()
	return s.b.Write(p)
}

func (s *syncBuf) String() string {
	s.mu.Lock()
	defer s.mu.Unlock()
	return s.b.String()
}

// Redaction: a scenario with provider keys, admin tokens, the webhook secret, the state secret
// and virtual keys (good and bad requests, streams, failures, refusals, admin and MCP calls,
// webhooks); then every output is searched for every secret value: the JSON logs, /metrics, the
// webhook payloads, every answer body and header, and every row of every table (ledger, audit,
// keys, ...). The prompt text is searched for too: the logs never carry it. Virtual keys are
// stored as hashes with a shown prefix.
func TestRedaction(t *testing.T) {
	logs := &syncBuf{}
	logTo(t, slog.NewJSONHandler(logs, &slog.HandlerOptions{Level: slog.LevelDebug}))
	e := setup(t)
	dir := t.TempDir()
	tokFile := filepath.Join(dir, "ops.token")
	os.WriteFile(tokFile, []byte("ops-token-SECRET-7f3a9c\n"), 0o600)
	e.reconfigure(map[string]any{"admin_tokens": []any{
		map[string]any{"id": "ops", "scopes": []any{"read", "write", "metrics"}, "token_file": tokFile}}})
	secrets := map[string]string{"admin token": adminToken, "file admin token": "ops-token-SECRET-7f3a9c",
		"provider key": "mock-provider-key", "webhook secret": hookSecret, "state secret": "e2e-state-secret"}
	const prompt = "PROMPT-CANARY-do-not-log-4411"
	var bodies []string
	keep := func(r resp) resp {
		h, _ := json.Marshal(r.Header)
		bodies = append(bodies, r.Raw, string(h))
		return r
	}
	ops := func(method, path string, body any) resp {
		return keep(e.as("ops-token-SECRET-7f3a9c", method, path, body))
	}
	keep(e.mustAdmin("POST", "/v1/admin/users", map[string]any{"id": "alice", "plan": "pro"}, 201))
	ops("POST", "/v1/admin/users", map[string]any{"id": "erin", "plan": "prepaid"})
	ops("POST", "/v1/admin/balances/user:erin/credit", map[string]any{"op_id": "t1", "amount": 1})
	k := ops("POST", "/v1/admin/keys", map[string]any{"user": "alice"})
	vkey, _ := k.Body["key"].(string)
	prefix, _ := k.Body["prefix"].(string)
	if !strings.HasPrefix(vkey, "sk-u-") || prefix == "" || !strings.HasPrefix(vkey, prefix) || len(prefix) >= len(vkey) {
		t.Fatalf("key %q prefix %q", vkey, prefix)
	}
	bodies = bodies[:len(bodies)-2] // the creation answer is where the key is shown, once
	secrets["virtual key"] = vkey
	for i := 0; i < 3; i++ {
		keep(e.as(vkey, "POST", "/v1/chat/completions", chatBody("default", prompt+" tokens:200000", nil)))
	}
	keep(e.as(vkey, "POST", "/v1/chat/completions", chatBody("default", prompt, map[string]any{"stream": true})))
	keep(e.chat("alice", "fallback", prompt, nil))
	keep(e.chat("erin", "default", prompt+" tokens:900000", nil))
	keep(e.chat("nobody", "default", prompt, nil))
	keep(e.as("sk-u-"+strings.Repeat("0", 40), "POST", "/v1/chat/completions", chatBody("default", prompt, nil)))
	keep(e.as("wrong-admin-token", "GET", "/v1/admin/users", nil))
	ops("GET", "/v1/admin/keys", nil)
	ops("GET", "/v1/admin/audit", nil)
	ops("GET", "/v1/admin/reports/spend?by=user", nil)
	ops("GET", "/v1/admin/usage/alice", nil)
	st, b := mcpCall(e, "ops-token-SECRET-7f3a9c", `{"jsonrpc":"2.0","id":1,"method":"tools/call","params":{"name":"list_keys","arguments":{}}}`)
	if st != 200 {
		t.Fatalf("mcp: %d", st)
	}
	bodies = append(bodies, b)
	ops("POST", "/v1/admin/reload", nil)
	e.waitHooks("limit.reached", nil, 1)
	time.Sleep(300 * time.Millisecond)
	metricsBody := ops("GET", "/metrics", nil).Raw

	e.hooks.mu.Lock()
	hooks, _ := json.Marshal(e.hooks.events)
	nHooks := len(e.hooks.events)
	e.hooks.mu.Unlock()
	dump := dumpDB(t, e)
	outputs := map[string]string{"logs": logs.String(), "metrics": metricsBody, "webhooks": string(hooks),
		"answers": strings.Join(bodies, "\n"), "database": dump}
	for oname, out := range outputs {
		for sname, s := range secrets {
			if strings.Contains(out, s) {
				t.Fatalf("the %s is in the %s", sname, oname)
			}
		}
	}
	if strings.Contains(logs.String(), "PROMPT-CANARY") {
		t.Fatal("the prompt is in the logs")
	}
	if !strings.Contains(dump, gateway.KeyHash(vkey)) || !strings.Contains(dump, prefix) {
		t.Fatal("the keys table has no hash or prefix of the key")
	}
	// one JSON line per request with its fields
	var reqLines int
	for _, l := range strings.Split(logs.String(), "\n") {
		var m map[string]any
		if json.Unmarshal([]byte(l), &m) != nil || m["msg"] != "request" {
			continue
		}
		reqLines++
		for _, f := range []string{"request_id", "user", "route", "deployment", "status", "duration_ms", "overhead_ms"} {
			if _, ok := m[f]; !ok {
				t.Fatalf("request log line without %s: %s", f, l)
			}
		}
		if m["status"] == float64(200) && m["charge"] == nil {
			t.Fatalf("a 200 without charge: %s", l)
		}
	}
	if reqLines < 8 {
		t.Fatalf("request log lines: %d", reqLines)
	}
	t.Logf("PASS redaction: %d secrets absent from logs (%d request lines), /metrics, %d webhooks, %d answers, the database dump (%d bytes); prompt not logged",
		len(secrets), reqLines, nHooks, len(bodies), len(dump))
}

// dumpDB is every row of every table as text.
func dumpDB(t *testing.T, e *env) string {
	q := `SELECT name FROM sqlite_master WHERE type = 'table'`
	if e.st.Dialect == "postgres" {
		q = `SELECT tablename FROM pg_tables WHERE schemaname = 'public'`
	}
	rows, err := e.st.DB.Query(q)
	if err != nil {
		t.Fatal(err)
	}
	var tables []string
	for rows.Next() {
		var n string
		rows.Scan(&n)
		tables = append(tables, n)
	}
	rows.Close()
	var b strings.Builder
	for _, tb := range tables {
		rs, err := e.st.DB.Query(`SELECT * FROM ` + tb)
		if err != nil {
			t.Fatal(err)
		}
		cols, _ := rs.Columns()
		for rs.Next() {
			vals := make([]any, len(cols))
			ptrs := make([]any, len(cols))
			for i := range vals {
				ptrs[i] = &vals[i]
			}
			rs.Scan(ptrs...)
			b.WriteString(tb)
			for _, v := range vals {
				switch x := v.(type) {
				case []byte:
					b.WriteString(" " + string(x))
				default:
					b.WriteString(" " + strings.TrimSpace(strings.ReplaceAll(jsonText(x), "\n", " ")))
				}
			}
			b.WriteString("\n")
		}
		rs.Close()
	}
	return b.String()
}

func jsonText(v any) string {
	b, _ := json.Marshal(v)
	s := string(b)
	if len(s) >= 2 && s[0] == '"' {
		var u string
		json.Unmarshal(b, &u)
		return u
	}
	return s
}

var _ = httptest.NewServer
