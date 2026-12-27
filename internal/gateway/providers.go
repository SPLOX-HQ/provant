package gateway

import (
	"bytes"
	"context"
	"encoding/json"
	"fmt"
	"net/http"
	"os"
	"strings"
	"time"

	"github.com/SPLOX-HQ/provant/internal/cloudauth"
	"github.com/SPLOX-HQ/provant/internal/outbound"
)

// CloudAuth is per-provider auth settings beyond the provider's key (config file "cloud": {name: ...}).
//
//   - Vertex (modules gemini/vertex, anthropic/vertex; endpoint {"project", "region"}): the
//     provider's key names a secret file holding a Google service-account key (JSON). It is
//     exchanged for an OAuth access token, cached and refreshed before expiry. token_url replaces
//     the key file's token_uri; base_url replaces https://{region}-aiplatform.googleapis.com (tests,
//     private endpoints).
//   - Bedrock (anthropic/bedrock_invoke, bedrock_converse; endpoint {"url"}): requests are signed
//     with SigV4 (service "bedrock"). The provider's key names a secret file holding
//     {"access_key_id", "secret_access_key", "session_token"?}; when the key has no secret file,
//     AWS_ACCESS_KEY_ID / AWS_SECRET_ACCESS_KEY / AWS_SESSION_TOKEN are read. The region is the
//     one in the endpoint host (bedrock-runtime.<region>.amazonaws.com), else region below.
//   - Azure OpenAI (responses/azure) and Foundry (anthropic/foundry): the key is sent as `api-key`.
type CloudAuth struct {
	BaseURL  string `json:"base_url,omitempty"`
	TokenURL string `json:"token_url,omitempty"`
	Region   string `json:"region,omitempty"`
}

type cloudAuth struct {
	tokens *cloudauth.TokenSource
}

// The cloud names internal/cloudauth does not know (provider names stay in this adapter layer):
// Google's token endpoint for a service-account key without token_uri and the scope its tokens are
// asked for, and the AWS host suffixes a Bedrock endpoint's region is read from.
const (
	googleTokenURL           = "https://oauth2.googleapis.com/token"
	googleCloudPlatformScope = "https://www.googleapis.com/auth/cloud-platform"
)

var awsHostSuffixes = []string{".amazonaws.com", ".amazonaws.com.cn", ".api.aws"}

// googleTokenSource is a token source for Vertex providers.
func googleTokenSource() *cloudauth.TokenSource {
	ts := cloudauth.NewTokenSource(outbound.Client(30 * time.Second))
	ts.DefaultTokenURL, ts.Scope = googleTokenURL, googleCloudPlatformScope
	return ts
}

func newCloudAuth(s *Server) *cloudAuth {
	return &cloudAuth{tokens: googleTokenSource()}
}

// upstreamError is a failure to authenticate a provider request (no credentials, token endpoint
// refused): the attempt fails as an authentication error, never a crash.
type upstreamError struct{ msg string }

func (e *upstreamError) Error() string { return e.msg }

func vertexBase(region, project, publisher string) string {
	host := region + "-aiplatform.googleapis.com"
	if region == "global" {
		host = "aiplatform.googleapis.com"
	}
	return fmt.Sprintf("https://%s/v1/projects/%s/locations/%s/publishers/%s", host, project, region, publisher)
}

// providerURL is the URL a provider request goes to: the provider's url (or, for a cloud
// endpoint, the Vertex base of its project and region) followed by the path chat_routed returned.
func providerURL(prov map[string]any, ca CloudAuth, path string) string {
	mod, _ := prov["module"].(string)
	if u, ok := prov["url"].(string); ok {
		return strings.TrimRight(u, "/") + path
	}
	project, _ := prov["project"].(string)
	region, _ := prov["region"].(string)
	publisher := "google"
	if strings.HasPrefix(mod, "anthropic/") {
		publisher = "anthropic"
	}
	base := vertexBase(region, project, publisher)
	if ca.BaseURL != "" {
		base = strings.TrimRight(ca.BaseURL, "/") + fmt.Sprintf("/v1/projects/%s/locations/%s/publishers/%s", project, region, publisher)
	}
	return base + path
}

func (s *Server) openProvider(ctx context.Context, ns *state, provName, keyRef, path, body string, pinned []byte) (*http.Response, error) {
	prov, _ := ns.cfg["providers"].(map[string]any)[provName].(map[string]any)
	if prov == nil {
		return nil, fmt.Errorf("unknown provider %s", provName)
	}
	ca := ns.file.Cloud[provName]
	target := providerURL(prov, ca, path)
	hr, err := http.NewRequestWithContext(ctx, "POST", target, strings.NewReader(body))
	if err != nil {
		return nil, err
	}
	hr.Header.Set("content-type", "application/json")
	secret := func() string {
		if pinned != nil {
			return strings.TrimSpace(string(pinned))
		}
		return s.secret(ns, keyRef)
	}
	mod, _ := prov["module"].(string)
	switch mod {
	case "gemini/ai_studio", "gemini_interactions":
		hr.Header.Set("x-goog-api-key", secret())
	case "gemini/vertex", "anthropic/vertex":
		ts := s.auth.tokens
		if ca.TokenURL != "" {
			ts = s.tokenSourceFor(ca.TokenURL)
		}
		path, ok := ns.file.Secrets[keyRef]
		if !ok {
			return nil, &upstreamError{fmt.Sprintf("vertex provider %s: secret %q has no file", provName, keyRef)}
		}
		keyJSON := pinned
		if pinned == nil {
			keyJSON, err = readFileBytes(path)
		}
		if err != nil {
			return nil, &upstreamError{fmt.Sprintf("vertex provider %s: service account key unreadable", provName)}
		}
		tok, err := ts.Token(ctx, keyJSON)
		if err != nil {
			return nil, &upstreamError{fmt.Sprintf("vertex provider %s: %v", provName, err)}
		}
		hr.Header.Set("authorization", "Bearer "+tok)
	case "anthropic/bedrock_invoke", "bedrock_converse":
		creds, err := s.awsCreds(ns, keyRef, pinned)
		if err != nil {
			return nil, &upstreamError{fmt.Sprintf("bedrock provider %s: %v", provName, err)}
		}
		region := cloudauth.RegionOfHost(hr.URL.Host, awsHostSuffixes)
		if region == "" {
			region = ca.Region
		}
		if region == "" {
			return nil, &upstreamError{fmt.Sprintf("bedrock provider %s: no region in %s and none in cloud.%s.region", provName, hr.URL.Host, provName)}
		}
		hr.Header.Set("accept", "application/json")
		if strings.HasSuffix(path, "-with-response-stream") || strings.HasSuffix(path, "/converse-stream") {
			hr.Header.Set("accept", "application/vnd.amazon.eventstream")
		}
		cloudauth.SignV4(hr, []byte(body), creds, "bedrock", region, s.Now(), true)
	case "responses/azure", "anthropic/foundry":
		hr.Header.Set("api-key", secret())
		if mod == "anthropic/foundry" {
			hr.Header.Set("anthropic-version", "2023-06-01")
		}
	default:
		if strings.HasPrefix(mod, "anthropic/") {
			hr.Header.Set("x-api-key", secret())
			hr.Header.Set("anthropic-version", "2023-06-01")
		} else {
			hr.Header.Set("authorization", "Bearer "+secret())
		}
	}
	return s.Client.Do(hr)
}

func (s *Server) tokenSourceFor(tokenURL string) *cloudauth.TokenSource {
	s.mu.Lock()
	defer s.mu.Unlock()
	if s.tokenSources == nil {
		s.tokenSources = map[string]*cloudauth.TokenSource{}
	}
	ts := s.tokenSources[tokenURL]
	if ts == nil {
		ts = googleTokenSource()
		ts.TokenURL = tokenURL
		s.tokenSources[tokenURL] = ts
	}
	return ts
}

// awsCreds reads the access key of a Bedrock provider: its key's secret file (JSON), else the env.
func (s *Server) awsCreds(ns *state, keyRef string, pinned []byte) (cloudauth.AWSCredentials, error) {
	if path, ok := ns.file.Secrets[keyRef]; ok {
		b := pinned
		var err error
		if pinned == nil {
			b, err = readFileBytes(path)
		}
		if err != nil {
			return cloudauth.AWSCredentials{}, fmt.Errorf("credentials file unreadable")
		}
		var c cloudauth.AWSCredentials
		if json.Unmarshal(bytes.TrimSpace(b), &c) != nil || c.AccessKeyID == "" || c.SecretAccessKey == "" {
			return cloudauth.AWSCredentials{}, fmt.Errorf("credentials file must be {access_key_id, secret_access_key, session_token?}")
		}
		return c, nil
	}
	if c, ok := cloudauth.AWSFromEnv(); ok {
		return c, nil
	}
	return cloudauth.AWSCredentials{}, fmt.Errorf("no credentials: no secret file for %q and AWS_ACCESS_KEY_ID/AWS_SECRET_ACCESS_KEY unset", keyRef)
}

func readFileBytes(path string) ([]byte, error) { return os.ReadFile(path) }
