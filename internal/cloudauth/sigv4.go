// Package cloudauth signs requests for the clouds whose providers the core addresses by
// project/region or by a cloud URL: AWS (Signature Version 4, for Bedrock Invoke and Converse) and
// Google (a service-account key exchanged for an OAuth access token, for Vertex Gemini and Vertex
// Claude). Azure needs no signing: an `api-key` header.
package cloudauth

import (
	"crypto/hmac"
	"crypto/sha256"
	"encoding/hex"
	"fmt"
	"net/http"
	"net/url"
	"os"
	"sort"
	"strings"
	"time"
)

// AWSCredentials are an access key, its secret and an optional session token.
type AWSCredentials struct {
	AccessKeyID     string `json:"access_key_id"`
	SecretAccessKey string `json:"secret_access_key"`
	SessionToken    string `json:"session_token,omitempty"`
}

// AWSFromEnv reads AWS_ACCESS_KEY_ID, AWS_SECRET_ACCESS_KEY and AWS_SESSION_TOKEN.
func AWSFromEnv() (AWSCredentials, bool) {
	c := AWSCredentials{os.Getenv("AWS_ACCESS_KEY_ID"), os.Getenv("AWS_SECRET_ACCESS_KEY"), os.Getenv("AWS_SESSION_TOKEN")}
	return c, c.AccessKeyID != "" && c.SecretAccessKey != ""
}

// RegionOfHost reads the region of an endpoint host <service>.<region><suffix>, for one of the
// cloud's host suffixes (the provider adapter names them). "" when the host has none of them.
func RegionOfHost(host string, suffixes []string) string {
	h := strings.ToLower(host)
	if i := strings.IndexByte(h, ':'); i >= 0 {
		h = h[:i]
	}
	for _, suf := range suffixes {
		if strings.HasSuffix(h, suf) {
			parts := strings.Split(strings.TrimSuffix(h, suf), ".")
			if len(parts) >= 2 {
				return parts[len(parts)-1]
			}
		}
	}
	return ""
}

func hmacSHA256(key []byte, data string) []byte {
	m := hmac.New(sha256.New, key)
	m.Write([]byte(data))
	return m.Sum(nil)
}

func hashHex(b []byte) string {
	h := sha256.Sum256(b)
	return hex.EncodeToString(h[:])
}

// uriEncode is SigV4's encoding: every byte but A-Z a-z 0-9 - _ . ~ as %XX; "/" kept when path.
func uriEncode(s string, path bool) string {
	var b strings.Builder
	for i := 0; i < len(s); i++ {
		c := s[i]
		switch {
		case c >= 'A' && c <= 'Z', c >= 'a' && c <= 'z', c >= '0' && c <= '9', c == '-', c == '_', c == '.', c == '~':
			b.WriteByte(c)
		case c == '/' && path:
			b.WriteByte(c)
		default:
			fmt.Fprintf(&b, "%%%02X", c)
		}
	}
	return b.String()
}

// canonicalPath normalizes the path (dot segments, repeated slashes) unless raw, then encodes each
// segment. For services other than S3 the encoding is applied twice (the path is already
// encoded once on the wire), as AWS's test suite (normalize-path cases) and Bedrock expect.
func canonicalPath(u *url.URL, doubleEncode bool) string {
	p := u.EscapedPath()
	if p == "" {
		return "/"
	}
	segs := strings.Split(p, "/")
	var out []string
	for _, s := range segs[1:] {
		switch s {
		case "", ".":
			continue
		case "..":
			if len(out) > 0 {
				out = out[:len(out)-1]
			}
			continue
		}
		out = append(out, s)
	}
	trailing := strings.HasSuffix(p, "/") && len(out) > 0
	for i, s := range out {
		dec, err := url.PathUnescape(s)
		if err != nil {
			dec = s
		}
		e := uriEncode(dec, false)
		if doubleEncode {
			e = uriEncode(e, false)
		}
		out[i] = e
	}
	r := "/" + strings.Join(out, "/")
	if trailing {
		r += "/"
	}
	return r
}

func canonicalQuery(u *url.URL) string {
	type kv struct{ k, v string }
	var kvs []kv
	for _, part := range strings.Split(u.RawQuery, "&") {
		if part == "" {
			continue
		}
		k, v, _ := strings.Cut(part, "=")
		dk, err := url.QueryUnescape(k)
		if err != nil {
			dk = k
		}
		dv, err := url.QueryUnescape(v)
		if err != nil {
			dv = v
		}
		kvs = append(kvs, kv{uriEncode(dk, false), uriEncode(dv, false)})
	}
	sort.Slice(kvs, func(i, j int) bool {
		if kvs[i].k != kvs[j].k {
			return kvs[i].k < kvs[j].k
		}
		return kvs[i].v < kvs[j].v
	})
	parts := make([]string, len(kvs))
	for i, x := range kvs {
		parts[i] = x.k + "=" + x.v
	}
	return strings.Join(parts, "&")
}

func trimAll(v string) string { return strings.Join(strings.Fields(v), " ") }

// Signature is what signing computed, kept for tests.
type Signature struct {
	CanonicalRequest string
	StringToSign     string
	Signature        string
	Authorization    string
}

// SignV4 signs r in place for service and region at time t, with the payload body: it sets
// X-Amz-Date, X-Amz-Security-Token (with a session token), X-Amz-Content-Sha256 when
// contentHeader, and Authorization. Every header already on the request (and Host) is signed.
func SignV4(r *http.Request, body []byte, creds AWSCredentials, service, region string, t time.Time, contentHeader bool) Signature {
	t = t.UTC()
	amzDate := t.Format("20060102T150405Z")
	day := t.Format("20060102")
	r.Header.Set("X-Amz-Date", amzDate)
	if creds.SessionToken != "" {
		r.Header.Set("X-Amz-Security-Token", creds.SessionToken)
	}
	payload := hashHex(body)
	if contentHeader {
		r.Header.Set("X-Amz-Content-Sha256", payload)
	}
	host := r.Host
	if host == "" {
		host = r.URL.Host
	}
	hdrs := map[string][]string{"host": {host}}
	for k, vs := range r.Header {
		lk := strings.ToLower(k)
		if lk == "authorization" || lk == "user-agent" {
			continue
		}
		hdrs[lk] = append(hdrs[lk], vs...)
	}
	names := make([]string, 0, len(hdrs))
	for k := range hdrs {
		names = append(names, k)
	}
	sort.Strings(names)
	var ch strings.Builder
	for _, k := range names {
		vals := make([]string, len(hdrs[k]))
		for i, v := range hdrs[k] {
			vals[i] = trimAll(v)
		}
		ch.WriteString(k + ":" + strings.Join(vals, ",") + "\n")
	}
	signed := strings.Join(names, ";")
	creq := strings.Join([]string{r.Method, canonicalPath(r.URL, service != "s3"), canonicalQuery(r.URL),
		ch.String(), signed, payload}, "\n")
	scope := day + "/" + region + "/" + service + "/aws4_request"
	sts := "AWS4-HMAC-SHA256\n" + amzDate + "\n" + scope + "\n" + hashHex([]byte(creq))
	k := hmacSHA256([]byte("AWS4"+creds.SecretAccessKey), day)
	k = hmacSHA256(k, region)
	k = hmacSHA256(k, service)
	k = hmacSHA256(k, "aws4_request")
	sig := hex.EncodeToString(hmacSHA256(k, sts))
	auth := "AWS4-HMAC-SHA256 Credential=" + creds.AccessKeyID + "/" + scope + ", SignedHeaders=" + signed + ", Signature=" + sig
	r.Header.Set("Authorization", auth)
	return Signature{creq, sts, sig, auth}
}
