package gateway_test

import (
	"bytes"
	"encoding/json"
	"io"
	"net/http"
	"net/http/httptest"
	"os"
	"path/filepath"
	"strings"
	"sync"
	"testing"
	"time"

	"github.com/SPLOX-HQ/provant/internal/cloudauth"
	"github.com/SPLOX-HQ/provant/internal/gateway"
	"github.com/SPLOX-HQ/provant/internal/store"
	"github.com/SPLOX-HQ/provant/internal/testdb"
)

// Provider auth against a capturing fake upstream and a fake OAuth server: Vertex (service-account
// key -> OAuth token, cached), Azure OpenAI / Foundry (api-key), Bedrock Invoke / Converse (SigV4).
// No real cloud is called.

type captured struct {
	Method, Host, Path, RawQuery string
	Header                       http.Header
	Body                         []byte
}

type capture struct {
	mu   sync.Mutex
	reqs []captured
}

func (c *capture) ServeHTTP(w http.ResponseWriter, r *http.Request) {
	b, _ := io.ReadAll(r.Body)
	c.mu.Lock()
	c.reqs = append(c.reqs, captured{r.Method, r.Host, r.URL.EscapedPath(), r.URL.RawQuery, r.Header.Clone(), b})
	c.mu.Unlock()
	w.Header().Set("content-type", "application/json")
	p := r.URL.Path
	anth := `{"id":"msg_1","type":"message","role":"assistant","model":"m","content":[{"type":"text","text":"hi"}],"stop_reason":"end_turn","usage":{"input_tokens":10,"output_tokens":5}}`
	switch {
	case strings.HasSuffix(p, ":generateContent"):
		io.WriteString(w, `{"candidates":[{"content":{"role":"model","parts":[{"text":"hi"}]},"finishReason":"STOP"}],"usageMetadata":{"promptTokenCount":10,"candidatesTokenCount":5,"totalTokenCount":15}}`)
	case strings.HasSuffix(p, ":rawPredict"), strings.HasSuffix(p, "/invoke"), strings.HasSuffix(p, "/v1/messages"):
		io.WriteString(w, anth)
	case strings.HasSuffix(p, "/responses"):
		io.WriteString(w, `{"id":"resp_1","object":"response","created_at":1,"status":"completed","model":"m","output":[{"type":"message","id":"msg_1","role":"assistant","status":"completed","content":[{"type":"output_text","text":"hi","annotations":[]}]}],"usage":{"input_tokens":10,"output_tokens":5,"total_tokens":15}}`)
	case strings.HasSuffix(p, "/converse"):
		io.WriteString(w, `{"output":{"message":{"role":"assistant","content":[{"text":"hi"}]}},"stopReason":"end_turn","usage":{"inputTokens":10,"outputTokens":5,"totalTokens":15}}`)
	default:
		w.WriteHeader(404)
		io.WriteString(w, `{"error":{"message":"no such path"}}`)
	}
}

func (c *capture) last(t *testing.T) captured {
	c.mu.Lock()
	defer c.mu.Unlock()
	if len(c.reqs) == 0 {
		t.Fatal("no upstream request")
	}
	return c.reqs[len(c.reqs)-1]
}

type oauthFake struct {
	mu    sync.Mutex
	calls int
	fail  bool
}

func (o *oauthFake) ServeHTTP(w http.ResponseWriter, r *http.Request) {
	r.ParseForm()
	o.mu.Lock()
	defer o.mu.Unlock()
	o.calls++
	if o.fail || r.Form.Get("grant_type") != "urn:ietf:params:oauth:grant-type:jwt-bearer" || strings.Count(r.Form.Get("assertion"), ".") != 2 {
		w.WriteHeader(400)
		io.WriteString(w, `{"error":"invalid_grant","error_description":"refused by the fake"}`)
		return
	}
	io.WriteString(w, `{"access_token":"fake-access-token","expires_in":3600,"token_type":"Bearer"}`)
}

type provEnv struct {
	gw    *httptest.Server
	up    *capture
	oauth *oauthFake
	now   time.Time
}

func provSetup(t *testing.T) *provEnv {
	t.Setenv("PROVANT_CORE_BIN", corePath(t))
	pe := &provEnv{up: &capture{}, oauth: &oauthFake{}, now: time.Date(2026, 12, 10, 12, 0, 0, 0, time.UTC)}
	us := httptest.NewServer(pe.up)
	t.Cleanup(us.Close)
	os_ := httptest.NewServer(pe.oauth)
	t.Cleanup(os_.Close)
	dir := t.TempDir()
	sa, _, err := cloudauth.NewServiceAccountKey(os_.URL + "/token")
	if err != nil {
		t.Fatal(err)
	}
	saFile := filepath.Join(dir, "sa.json")
	os.WriteFile(saFile, sa, 0600)
	studioFile := filepath.Join(dir, "studio.key")
	if err := os.WriteFile(studioFile, []byte("fixture-key\n"), 0600); err != nil {
		t.Fatal(err)
	}
	azFile := filepath.Join(dir, "az.key")
	os.WriteFile(azFile, []byte("azure-test-key\n"), 0600)
	awsFile := filepath.Join(dir, "aws.json")
	os.WriteFile(awsFile, []byte(`{"access_key_id":"AKIDTEST","secret_access_key":"secret/test","session_token":"sess-tok"}`), 0600)
	b, err2 := os.ReadFile("testdata/providers.json")
	if err2 != nil {
		t.Fatal(err2)
	}
	cfg := strings.NewReplacer("CAPTURE_URL", us.URL, "OAUTH_URL", os_.URL, "SA_FILE", saFile, "AZ_FILE", azFile,
		"AWS_FILE", awsFile, "STUDIO_FILE", studioFile).Replace(string(b))
	path := filepath.Join(dir, "provant.json")
	os.WriteFile(path, []byte(cfg), 0600)
	st, err := store.Open(testdb.URL(t))
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { st.Close() })
	srv, err := gateway.New(path, st, adminToken, func() time.Time { return pe.now })
	if err != nil {
		t.Fatalf("gateway: %v", err)
	}
	t.Cleanup(srv.Close)
	pe.gw = httptest.NewServer(srv.Handler())
	t.Cleanup(pe.gw.Close)
	return pe
}

func (pe *provEnv) chat(t *testing.T, route string) (int, http.Header, string) {
	b, _ := json.Marshal(map[string]any{"model": route, "max_tokens": 100, "user": "u1",
		"messages": []any{map[string]any{"role": "user", "content": "hello"}}})
	req, _ := http.NewRequest("POST", pe.gw.URL+"/v1/chat/completions", bytes.NewReader(b))
	req.Header.Set("Authorization", "Bearer sk-app-prov")
	req.Header.Set("content-type", "application/json")
	r, err := http.DefaultClient.Do(req)
	if err != nil {
		t.Fatal(err)
	}
	defer r.Body.Close()
	rb, _ := io.ReadAll(r.Body)
	return r.StatusCode, r.Header, string(rb)
}

// TestStudioKeyAuth: Google reads an API key only from x-goog-api-key; as a bearer token it is refused.
func TestStudioKeyAuth(t *testing.T) {
	pe := provSetup(t)
	for route, path := range map[string]string{"studio": "/v1beta/models/model-x:generateContent", "inter": "/v1beta/interactions"} {
		pe.chat(t, route)
		r := pe.up.last(t)
		if r.Path != path || r.RawQuery != "" || r.Header.Get("x-goog-api-key") != "fixture-key" || r.Header.Get("Authorization") != "" ||
			bytes.Contains(r.Body, []byte("fixture-key")) {
			t.Fatalf("%s: want only a native API-key header and %s, got %s", route, path, r.Path)
		}
	}
	if status, _, _ := pe.chat(t, "studio"); status != 200 {
		t.Fatalf("status %d", status)
	}
}

func TestVertexAuth(t *testing.T) {
	pe := provSetup(t)
	for _, c := range []struct{ route, path string }{
		{"vg", "/v1/projects/p1/locations/us-central1/publishers/google/models/gemini-x:generateContent"},
		{"vc", "/v1/projects/p1/locations/us-east5/publishers/anthropic/models/claude-x:rawPredict"},
		{"vg", "/v1/projects/p1/locations/us-central1/publishers/google/models/gemini-x:generateContent"},
	} {
		st, _, body := pe.chat(t, c.route)
		if st != 200 {
			t.Fatalf("%s: %d %s", c.route, st, body)
		}
		got := pe.up.last(t)
		if got.Path != c.path || got.Header.Get("Authorization") != "Bearer fake-access-token" {
			t.Fatalf("%s: path %s auth %q", c.route, got.Path, got.Header.Get("Authorization"))
		}
	}
	if pe.oauth.calls != 1 {
		t.Fatalf("token exchanged %d times for 3 calls, want 1 (cached)", pe.oauth.calls)
	}
	t.Logf("PASS Vertex Gemini and Claude: Bearer token from the service-account exchange, chat_routed paths, 1 exchange for 3 calls")
}

func TestVertexTokenError(t *testing.T) {
	pe := provSetup(t)
	pe.oauth.fail = true
	st, _, body := pe.chat(t, "vg")
	if st < 400 || !strings.Contains(body, `"error"`) {
		t.Fatalf("token endpoint refusal: %d %s", st, body)
	}
	if strings.Contains(body, "fake-access-token") || strings.Contains(body, "PRIVATE KEY") {
		t.Fatal("secret material in the answer")
	}
	pe.up.mu.Lock()
	n := len(pe.up.reqs)
	pe.up.mu.Unlock()
	if n != 0 {
		t.Fatalf("an unauthenticated request reached the upstream")
	}
	t.Logf("PASS token endpoint refusal -> %d %s", st, strings.TrimSpace(body))
}

func TestAzureShape(t *testing.T) {
	pe := provSetup(t)
	for _, c := range []struct{ route, path string }{{"az", "/openai/v1/responses"}, {"fd", "/anthropic/v1/messages"}} {
		st, _, body := pe.chat(t, c.route)
		if st != 200 {
			t.Fatalf("%s: %d %s", c.route, st, body)
		}
		got := pe.up.last(t)
		if got.Path != c.path || got.Header.Get("api-key") != "azure-test-key" || got.Header.Get("Authorization") != "" ||
			got.Header.Get("x-api-key") != "" {
			t.Fatalf("%s: path %s headers %v", c.route, got.Path, got.Header)
		}
	}
	t.Logf("PASS Azure OpenAI /openai/v1/responses and Foundry /anthropic/v1/messages with api-key, no bearer")
}

func TestBedrockSigV4(t *testing.T) {
	pe := provSetup(t)
	for _, c := range []struct{ route, path, region string }{
		{"bi", "/model/anthropic.claude-x-v1:0/invoke", "us-east-1"},
		{"bc", "/model/amazon.nova-x-v1:0/converse", "us-west-2"},
	} {
		st, _, body := pe.chat(t, c.route)
		got := pe.up.last(t)
		if !strings.HasSuffix(strings.ReplaceAll(got.Path, "%3A", ":"), c.path) {
			t.Fatalf("%s: path %s (answer %d %s)", c.route, got.Path, st, body)
		}
		auth := got.Header.Get("Authorization")
		if !strings.HasPrefix(auth, "AWS4-HMAC-SHA256 Credential=AKIDTEST/20261210/"+c.region+"/bedrock/aws4_request") ||
			got.Header.Get("X-Amz-Security-Token") != "sess-tok" || got.Header.Get("X-Amz-Date") != "20261210T120000Z" {
			t.Fatalf("%s: headers %v", c.route, got.Header)
		}
		// Recompute the signature from what arrived.
		r, _ := http.NewRequest("POST", "http://"+got.Host+got.Path, nil)
		for _, h := range []string{"Content-Type", "Accept"} {
			r.Header.Set(h, got.Header.Get(h))
		}
		sig := cloudauth.SignV4(r, got.Body, cloudauth.AWSCredentials{AccessKeyID: "AKIDTEST", SecretAccessKey: "secret/test",
			SessionToken: "sess-tok"}, "bedrock", c.region, pe.now, true)
		if sig.Authorization != auth {
			t.Fatalf("%s: signature does not verify\n got %s\nwant %s", c.route, auth, sig.Authorization)
		}
		if st != 200 {
			t.Fatalf("%s: %d %s", c.route, st, body)
		}
	}
	t.Logf("PASS Bedrock Invoke and Converse signed with SigV4 (region, session token), signature verified")
}
