package gateway_test

import (
	"fmt"
	"os"
	"os/exec"
	"strings"
	"testing"
	"time"

	dto "github.com/prometheus/client_model/go"

	"github.com/SPLOX-HQ/provant/internal/metrics"
)

// authFailures is provant_auth_failures_total summed over the client surfaces.
func authFailures() float64 {
	sum := 0.0
	for _, sf := range []string{"client", "virtual_key"} {
		var m dto.Metric
		metrics.AuthFailures.WithLabelValues(sf).Write(&m)
		sum += m.GetCounter().GetValue()
	}
	return sum
}

// TestAuthFirst: a client request is authenticated before any user step. A bearer that is neither
// a configured app key nor a valid virtual key gets 401 invalid_api_key in OpenAI's error shape on
// /v1/chat/completions, /v1/responses, /v1/embeddings and /v1/models; the answer is the same for
// an existing, a frozen, a limited and an unknown user (another answer would tell which users
// exist), no user is created (also with default_plan), nothing is admitted or charged and no
// request.refused webhook is sent. Revoked and expired virtual keys have 401s of their own,
// key_revoked and key_expired.
func TestAuthFirst(t *testing.T) {
	e := setup(t)
	t.Setenv("PROVANT_TRUST_PROXY", "1") // one client address per part below (X-Forwarded-For)
	e.mustAdmin("POST", "/v1/admin/users", map[string]any{"id": "alice", "plan": "pro"}, 201)
	e.mustAdmin("POST", "/v1/admin/users", map[string]any{"id": "bob", "plan": "pro", "frozen": true}, 201)
	e.mustAdmin("POST", "/v1/admin/users", map[string]any{"id": "dave", "plan": "free"}, 201)
	if r := e.chat("dave", "default", "tokens:300000 hello", nil); r.Status != 200 {
		t.Fatalf("dave's first request: %d %s", r.Status, r.Raw)
	}
	if r := e.chat("dave", "default", "hello", nil); r.Status != 402 {
		t.Fatalf("dave over his limit: %d %s", r.Status, r.Raw)
	}
	// billing.default_plan: an unknown user would be served (and created) on first use.
	b, _ := os.ReadFile(e.cfg)
	os.WriteFile(e.cfg, []byte(strings.Replace(string(b), `"billing": {`, `"billing": {"default_plan": "pro", `, 1)), 0o600)
	if err := e.srv.Reload(); err != nil {
		t.Fatal(err)
	}
	users0 := e.admin("GET", "/v1/admin/users", nil).Raw
	ledger0 := e.admin("GET", "/v1/admin/ledger.csv", nil).Raw
	e.outboxIdle() // dave's refusal webhook delivered before the count is taken
	hooks0 := len(e.hooks.of("request.refused", nil))

	bearers := map[string]string{
		"no bearer":                "",
		"an unknown app key":       "sk-app-wrong",
		"an unknown virtual key":   "sk-u-not-a-key-0123456789",
		"the admin token as a key": adminToken,
		"a key of another shape":   "Bearer-ish garbage",
	}
	users := []string{"alice", "bob", "dave", "nobody-xyz"}
	paths := []string{"/v1/chat/completions", "/v1/responses", "/v1/embeddings", "/v1/models"}
	n := 0
	f0 := authFailures()
	for name, bearer := range bearers {
		for _, path := range paths {
			var answers []resp
			var seen []string
			for _, u := range users {
				hdr := map[string]string{"X-User-Id": u, "X-Forwarded-For": fmt.Sprintf("10.8.0.%d", n%200+1)}
				if bearer != "" {
					hdr["Authorization"] = "Bearer " + bearer
				}
				var body any
				switch path {
				case "/v1/chat/completions":
					body = chatBody("default", "hello", map[string]any{"user": u})
				case "/v1/responses":
					body = respBody("default", "hello", map[string]any{"user": u})
				case "/v1/embeddings":
					body = map[string]any{"model": "embed", "input": "hello", "user": u}
				}
				method := "POST"
				if path == "/v1/models" {
					method = "GET"
				}
				r := e.do(method, path, body, hdr)
				n++
				answers = append(answers, r)
				seen = append(seen, fmt.Sprintf("%s: %d %s", u, r.Status, errCode(r)))
			}
			// The same answer whatever the user.
			for _, r := range answers[1:] {
				if r.Raw != answers[0].Raw {
					t.Fatalf("%s, %s: the answer depends on the user (user enumeration): %s", name, path, strings.Join(seen, "; "))
				}
			}
			r := answers[0]
			if r.Status != 401 || errCode(r) != "invalid_api_key" {
				t.Fatalf("%s, %s: %d %s (want 401 invalid_api_key)", name, path, r.Status, r.Raw)
			}
			er := r.Body["error"].(map[string]any)
			if er["type"] != "invalid_request_error" || er["param"] != nil || er["message"] == "" {
				t.Fatalf("%s: not OpenAI's error shape: %s", name, r.Raw)
			}
			if bearer != "" && strings.Contains(r.Raw, bearer) {
				t.Fatalf("%s: the answer echoes the bearer: %s", name, r.Raw)
			}
		}
	}
	if d := authFailures() - f0; d != float64(n) {
		t.Fatalf("provant_auth_failures_total moved by %v for %d failed authentications (want exactly one each)", d, n)
	}
	time.Sleep(500 * time.Millisecond)
	e.outboxIdle()
	if u := e.admin("GET", "/v1/admin/users", nil).Raw; u != users0 {
		t.Fatalf("users changed after unauthenticated requests:\nbefore %s\nafter  %s", users0, u)
	}
	if l := e.admin("GET", "/v1/admin/ledger.csv", nil).Raw; l != ledger0 {
		t.Fatal("the ledger changed after unauthenticated requests")
	}
	if h := len(e.hooks.of("request.refused", nil)); h != hooks0 {
		t.Fatalf("%d request.refused webhooks for unauthenticated requests", h-hooks0)
	}
	t.Logf("PASS %d unauthenticated requests (5 bearers x 4 endpoints x existing/frozen/limited/unknown user): the same 401 invalid_api_key per bearer, counted once each, no user created (default_plan set), no ledger row, no webhook", n)

	// Revoked and expired virtual keys keep their own 401s.
	k := e.vkey(map[string]any{"user": "alice", "name": "rev"})
	e.mustAdmin("DELETE", "/v1/admin/keys/"+k["id"].(string), nil, 200)
	if r := e.chatKey(k["key"].(string), "default", "hi"); r.Status != 401 || errCode(r) != "key_revoked" {
		t.Fatalf("revoked key: %d %s", r.Status, r.Raw)
	}
	exp := time.Unix(e.clock.Load()+60, 0).UTC().Format(time.RFC3339)
	k2 := e.vkey(map[string]any{"user": "alice", "name": "exp", "expires_at": exp})
	e.clock.Add(120)
	if r := e.chatKey(k2["key"].(string), "default", "hi"); r.Status != 401 || errCode(r) != "key_expired" {
		t.Fatalf("expired key: %d %s", r.Status, r.Raw)
	}
	t.Log("PASS revoked and expired virtual keys: 401 key_revoked, 401 key_expired")

	// The OpenAI Python SDK raises AuthenticationError.
	if _, err := exec.LookPath("python3"); err == nil {
		script := `import openai,sys
c=openai.OpenAI(base_url=sys.argv[1]+"/v1", api_key="sk-app-wrong", max_retries=0)
try:
    c.chat.completions.create(model="default", messages=[{"role":"user","content":"hi"}], user="alice")
    print("NO ERROR")
except openai.AuthenticationError as ex:
    print("AuthenticationError", ex.status_code, ex.code)
`
		out, err := exec.Command("python3", "-c", script, e.gw.URL).CombinedOutput()
		switch {
		case strings.Contains(string(out), "No module named 'openai'") && os.Getenv("PROVANT_REQUIRE_SDK") == "":
			t.Log("the OpenAI Python SDK is not installed: skipped (PROVANT_REQUIRE_SDK=1 makes it a failure)")
		case err != nil || !strings.Contains(string(out), "AuthenticationError 401 invalid_api_key"):
			t.Fatalf("OpenAI Python SDK: %v %s", err, out)
		default:
			t.Logf("PASS the OpenAI Python SDK raises %s", strings.TrimSpace(string(out)))
		}
	}
}

// TestAuthFailBlock: every failed authentication counts exactly once toward its address's block,
// on every surface (no bearer, an unknown app key, an unknown virtual key, the admin token used as
// a client key). auth_fail_max (10) failures from one address block it: then it gets 429
// auth_failures on every client endpoint, whatever bearer it sends (the right app key included),
// while another address is served.
func TestAuthFailBlock(t *testing.T) {
	e := setup(t)
	t.Setenv("PROVANT_TRUST_PROXY", "1")
	e.mustAdmin("POST", "/v1/admin/users", map[string]any{"id": "alice", "plan": "pro"}, 201)
	surfaces := []struct{ name, bearer string }{
		{"no bearer", ""},
		{"an unknown app key", "sk-app-wrong"},
		{"an unknown virtual key", "sk-u-not-a-key-0123456789"},
		{"the admin token as a client key", adminToken},
	}
	for i, sf := range surfaces {
		addr := fmt.Sprintf("10.9.0.%d", i+1)
		f0 := authFailures()
		for j := 1; j <= 10; j++ {
			hdr := map[string]string{"X-Forwarded-For": addr}
			if sf.bearer != "" {
				hdr["Authorization"] = "Bearer " + sf.bearer
			}
			r := e.do("POST", "/v1/chat/completions", chatBody("default", "hi", map[string]any{"user": "alice"}), hdr)
			if r.Status != 401 {
				t.Fatalf("%s, failure %d: %d %s (want 401)", sf.name, j, r.Status, r.Raw)
			}
		}
		if d := authFailures() - f0; d != 10 {
			t.Fatalf("%s: provant_auth_failures_total moved by %v for 10 failures", sf.name, d)
		}
		for _, p := range []struct{ method, path string }{{"POST", "/v1/chat/completions"}, {"POST", "/v1/responses"}, {"POST", "/v1/embeddings"}, {"GET", "/v1/models"}} {
			for _, b := range []string{appKey, sf.bearer} {
				var body any
				if p.method == "POST" {
					body = chatBody("default", "hi", map[string]any{"user": "alice"})
				}
				r := e.do(p.method, p.path, body, map[string]string{"X-Forwarded-For": addr, "Authorization": "Bearer " + b})
				if r.Status != 429 || errCode(r) != "auth_failures" {
					t.Fatalf("%s: after 10 failures, %s %s answered %d %s (want 429 auth_failures)", sf.name, p.method, p.path, r.Status, r.Raw)
				}
			}
		}
		if r := e.do("POST", "/v1/chat/completions", chatBody("default", "hi", map[string]any{"user": "alice"}),
			map[string]string{"X-Forwarded-For": fmt.Sprintf("10.9.1.%d", i+1), "Authorization": "Bearer " + appKey}); r.Status != 200 {
			t.Fatalf("%s: another address: %d %s", sf.name, r.Status, r.Raw)
		}
		t.Logf("PASS %s: 10 failures counted 10 times, then 429 auth_failures on every client endpoint with any bearer; another address served", sf.name)
	}
}
