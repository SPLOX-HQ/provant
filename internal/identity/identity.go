// Package identity verifies the signature of externally issued grants and asks a fixed authority about
// their bearers. What the claims and the authority's answer say is the core's to judge
// (core/Impl/Edge/Access.lean).
package identity

import (
	"bytes"
	"context"
	"encoding/json"
	"errors"
	"io"
	"net"
	"net/http"
	"net/netip"
	"net/url"
	"os"
	"regexp"
	"strconv"
	"strings"
	"time"

	"github.com/SPLOX-HQ/provant/internal/outbound"
)

type Config struct {
	Issuer     string `json:"issuer"`
	Audience   string `json:"audience,omitempty"`
	JWKSFile   string `json:"jwks_file"`
	URL        string `json:"url"`
	SecretFile string `json:"secret_file"`
}

// Judge is the core: it answers a command.
type Judge interface {
	RunJSON(cmd string, in, out any) error
}

// Client is safe for concurrent use. Replace the JWKS file atomically for
// rotation; create a new client when the shared secret changes.
type Client struct {
	config Config
	judge  Judge
	secret string
	jwks   keySet
	http   *http.Client
}

const maxResponse = 16 << 10

var dnsLabel = regexp.MustCompile(`^[A-Za-z0-9]([A-Za-z0-9-]{0,61}[A-Za-z0-9])?$`)

// New checks both mounted files without contacting the authority. Never put
// credential, URL or untrusted file contents in a diagnostic.
func New(c Config, judge Judge) (*Client, error) {
	if !validText(c.Issuer, 1024) || (c.Audience != "" && !validText(c.Audience, 1024)) {
		return nil, errors.New("identity: invalid issuer or audience")
	}
	if !ValidServiceURL(c.URL) {
		return nil, errors.New("identity: invalid authorization URL")
	}
	info, err := os.Stat(c.SecretFile)
	if err != nil {
		return nil, errors.New("identity: unavailable secret file")
	}
	b, ok := readFile(c.SecretFile, info, maxSecret)
	secret, newline := strings.CutSuffix(string(b), "\n")
	if newline {
		secret = strings.TrimSuffix(secret, "\r")
	}
	if !ok || secret == "" || strings.IndexFunc(secret, func(r rune) bool { return r < '!' || r > '~' }) >= 0 {
		return nil, errors.New("identity: invalid secret file")
	}
	client := &Client{config: c, judge: judge, secret: secret, jwks: keySet{path: c.JWKSFile}}
	if client.jwks.current() == nil {
		return nil, errKeys
	}
	// Use the common no-redirect policy but not the default transport (it
	// honors environment proxies). Bound dials, connections, headers and body.
	client.http = outbound.Client(3 * time.Second)
	client.http.Transport = &http.Transport{
		DialContext:            (&net.Dialer{Timeout: 2 * time.Second}).DialContext,
		TLSHandshakeTimeout:    2 * time.Second,
		IdleConnTimeout:        30 * time.Second,
		MaxConnsPerHost:        64,
		MaxIdleConnsPerHost:    8,
		MaxResponseHeaderBytes: maxResponse,
		DisableCompression:     true,
	}
	return client, nil
}

// ValidServiceURL accepts a fixed HTTPS endpoint, or literal loopback for local services.
func ValidServiceURL(raw string) bool {
	if !validText(raw, 4096) || strings.ContainsAny(raw, "?# \\") {
		return false
	}
	u, err := url.Parse(raw)
	if err != nil || u.User != nil || u.Hostname() == "" || strings.HasSuffix(u.Host, ":") ||
		(u.Path != "" && !validText(u.Path, 4096)) {
		return false
	}
	if port := u.Port(); port != "" {
		if n, err := strconv.ParseUint(port, 10, 16); err != nil || n == 0 {
			return false
		}
	}
	host := u.Hostname()
	ip, err := netip.ParseAddr(host)
	if err == nil {
		if ip.Zone() != "" || ip.Is6() != strings.HasPrefix(u.Host, "[") {
			return false
		}
		return u.Scheme == "https" || (u.Scheme == "http" && ip.IsLoopback())
	}
	if u.Scheme != "https" || strings.ContainsAny(u.Host, "[]") || len(host) > 254 {
		return false
	}
	for _, label := range strings.Split(strings.TrimSuffix(host, "."), ".") {
		if !dnsLabel.MatchString(label) {
			return false
		}
	}
	return true
}

// Authorize asks the authority about the bearer of raw: the status of its answer, 0 when none came,
// and its body, nil when that cannot be read in one way only. It never sends a bearer that fails local
// verification, even if a caller skipped Verify or the grant expired while reading the request body.
func (c *Client) Authorize(ctx context.Context, raw, id, model, api string) (int, map[string]any) {
	if ctx.Err() != nil {
		return 0, nil
	}
	if err := c.Verify(raw, time.Now()); err != nil {
		if Unavailable(err) {
			return 0, nil
		}
		return http.StatusUnauthorized, nil
	}
	body, _ := json.Marshal(map[string]string{"id": id, "model": model, "api": api})
	req, err := http.NewRequestWithContext(ctx, http.MethodPost, c.config.URL, bytes.NewReader(body))
	if err != nil {
		return 0, nil
	}
	req.Header.Set("Content-Type", "application/json")
	req.Header.Set("Authorization", "Bearer "+raw)
	req.Header.Set("X-Gateway-Secret", c.secret)
	res, err := c.http.Do(req)
	if err != nil {
		return 0, nil
	}
	defer res.Body.Close()
	b, err := io.ReadAll(io.LimitReader(res.Body, maxResponse+1))
	if err != nil || len(b) > maxResponse {
		return res.StatusCode, nil
	}
	return res.StatusCode, parseObject(b)
}
