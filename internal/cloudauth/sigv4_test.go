package cloudauth

import (
	"net/http"
	"os"
	"path/filepath"
	"strings"
	"testing"
	"time"
)

// AWS's published Signature Version 4 test suite (aws4_testsuite, as botocore ships it), in
// testdata/aws4: for each case the raw request (.req) and the expected canonical request (.creq),
// string to sign (.sts) and Authorization header (.authz).
var v4Cases = []string{
	"get-vanilla", "post-vanilla", "get-header-key-duplicate", "get-header-value-trim",
	"get-header-value-multiline", "post-header-key-sort", "get-vanilla-query-order-key-case",
	"post-x-www-form-urlencoded", "post-sts-header-before",
}

var v4Creds = AWSCredentials{AccessKeyID: "AKIDEXAMPLE", SecretAccessKey: "wJalrXUtnFEMI/K7MDENG+bPxRfiCYEXAMPLEKEY"}

// parseReq reads a .req file: request line, headers (continuation lines folded with a space),
// blank line, body.
func parseReq(t *testing.T, raw string) (*http.Request, []byte) {
	head, body, _ := strings.Cut(raw, "\n\n")
	lines := strings.Split(head, "\n")
	f := strings.Fields(lines[0])
	method, target := f[0], f[1]
	var names []string
	vals := map[string][]string{}
	var last string
	for _, l := range lines[1:] {
		if strings.HasPrefix(l, " ") || strings.HasPrefix(l, "\t") {
			vs := vals[last]
			vs[len(vs)-1] += " " + strings.TrimSpace(l)
			continue
		}
		k, v, _ := strings.Cut(l, ":")
		if _, ok := vals[k]; !ok {
			names = append(names, k)
		}
		vals[k] = append(vals[k], v)
		last = k
	}
	host := vals["Host"][0]
	r, err := http.NewRequest(method, "https://"+host+target, strings.NewReader(body))
	if err != nil {
		t.Fatal(err)
	}
	r.Host = host
	for _, k := range names {
		if k == "Host" {
			continue
		}
		for _, v := range vals[k] {
			r.Header.Add(k, v)
		}
	}
	return r, []byte(body)
}

func TestSigV4Vectors(t *testing.T) {
	at := time.Date(2015, 8, 30, 12, 36, 0, 0, time.UTC)
	for _, name := range v4Cases {
		t.Run(name, func(t *testing.T) {
			read := func(ext string) string {
				b, err := os.ReadFile(filepath.Join("testdata", "aws4", name+"."+ext))
				if err != nil {
					t.Fatal(err)
				}
				return strings.ReplaceAll(string(b), "\r\n", "\n")
			}
			r, body := parseReq(t, read("req"))
			creds := v4Creds
			if tok := r.Header.Get("X-Amz-Security-Token"); tok != "" {
				creds.SessionToken = tok
			}
			sig := SignV4(r, body, creds, "service", "us-east-1", at, false)
			if sig.CanonicalRequest != read("creq") {
				t.Errorf("canonical request:\n%s\nwant:\n%s", sig.CanonicalRequest, read("creq"))
			}
			if sig.StringToSign != read("sts") {
				t.Errorf("string to sign:\n%s\nwant:\n%s", sig.StringToSign, read("sts"))
			}
			if sig.Authorization != strings.TrimSpace(read("authz")) {
				t.Errorf("authorization:\n%s\nwant:\n%s", sig.Authorization, read("authz"))
			}
		})
	}
}

func TestRegionOfHost(t *testing.T) {
	for h, want := range map[string]string{
		"bedrock-runtime.us-east-1.amazonaws.com":      "us-east-1",
		"bedrock-runtime.eu-central-1.amazonaws.com":   "eu-central-1",
		"bedrock-runtime-fips.us-west-2.amazonaws.com": "us-west-2",
		"bedrock-mantle.us-east-1.api.aws":             "us-east-1",
		"127.0.0.1:8099":                               "",
	} {
		if got := RegionOfHost(h, []string{".amazonaws.com", ".amazonaws.com.cn", ".api.aws"}); got != want {
			t.Errorf("%s: %q want %q", h, got, want)
		}
	}
}

// Bedrock paths carry ':' in model ids (anthropic.claude-...-v1:0); the signed path encodes it
// twice, as AWS's SDKs do for non-S3 services.
func TestSigV4BedrockPath(t *testing.T) {
	r, _ := http.NewRequest("POST", "https://bedrock-runtime.us-east-1.amazonaws.com/model/anthropic.claude-x-v1:0/invoke", nil)
	sig := SignV4(r, []byte("{}"), v4Creds, "bedrock", "us-east-1", time.Unix(0, 0), true)
	if !strings.Contains(sig.CanonicalRequest, "/model/anthropic.claude-x-v1%253A0/invoke\n") {
		t.Fatalf("canonical path: %s", sig.CanonicalRequest)
	}
	if r.Header.Get("X-Amz-Content-Sha256") == "" || !strings.HasPrefix(r.Header.Get("Authorization"), "AWS4-HMAC-SHA256 Credential=AKIDEXAMPLE/19700101/us-east-1/bedrock/aws4_request") {
		t.Fatalf("headers: %v", r.Header)
	}
}
