package gateway

import (
	"context"
	"crypto/sha256"
	"crypto/subtle"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"net"
	"net/http"
	"os"
	"strings"
	"sync"
	"time"

	"github.com/SPLOX-HQ/provant/internal/metrics"
)

// ---------------------------------------------------------------- admin tokens

// AdminTokenConfig is one admin token of the config file ("admin_tokens") or of the file
// PROVANT_ADMIN_TOKENS_FILE names (a JSON list of the same). The secret is given one of three
// ways: token (inline), token_file (a file holding it) or token_sha256 (only its hash: the secret
// itself is then kept nowhere on the server). Scopes: "read" (GET admin routes, read MCP tools),
// "write" (mutating routes and tools; write does not imply read), "metrics" (GET /metrics).
// Tokens are read again at every reload, so a token is rotated by editing the file and reloading.
type AdminTokenConfig struct {
	ID          string   `json:"id"`
	Scopes      []string `json:"scopes"`
	Token       string   `json:"token,omitempty"`
	TokenFile   string   `json:"token_file,omitempty"`
	TokenSHA256 string   `json:"token_sha256,omitempty"`
}

// adminToken is a loaded token: its id, scopes and the sha256 of its secret.
type adminToken struct {
	id     string
	scopes map[string]bool
	hash   [32]byte
}

func (t *adminToken) can(scope string) bool { return t != nil && t.scopes[scope] }

var validScopes = map[string]bool{"read": true, "write": true, "metrics": true}

// loadTokens builds the token table of a state: the file's admin_tokens, the list in
// PROVANT_ADMIN_TOKENS_FILE, the token of PROVANT_ADMIN_TOKEN_FILE, else PROVANT_ADMIN_TOKEN
// (id "admin", read+write+metrics; the token New was given) and PROVANT_METRICS_TOKEN (id
// "metrics", metrics only). Every file is read again at each load.
func loadTokens(f *File, single string) ([]adminToken, error) {
	list := append([]AdminTokenConfig{}, f.AdminTokens...)
	if p := os.Getenv("PROVANT_ADMIN_TOKENS_FILE"); p != "" {
		b, err := os.ReadFile(p)
		if err != nil {
			return nil, fmt.Errorf("PROVANT_ADMIN_TOKENS_FILE: %v", errors.Unwrap(err))
		}
		var more []AdminTokenConfig
		if err := json.Unmarshal(b, &more); err != nil {
			return nil, fmt.Errorf("PROVANT_ADMIN_TOKENS_FILE: not a JSON list of {id, scopes, token|token_file|token_sha256}")
		}
		list = append(list, more...)
	}
	// PROVANT_ADMIN_TOKEN_FILE is read here, at start and at every reload and SIGHUP, so the token
	// is rotated by rewriting the file and reloading. A file that cannot be read, or is empty,
	// refuses the load: the old tokens and config stay.
	if p := os.Getenv("PROVANT_ADMIN_TOKEN_FILE"); p != "" {
		v, err := readSecretFile(p)
		switch {
		case err != nil:
			return nil, fmt.Errorf("PROVANT_ADMIN_TOKEN_FILE: unreadable: %v", errors.Unwrap(err))
		case v == "":
			return nil, fmt.Errorf("PROVANT_ADMIN_TOKEN_FILE: the file is empty")
		}
		single = v
	}
	if single != "" {
		list = append(list, AdminTokenConfig{ID: "admin", Scopes: []string{"read", "write", "metrics"}, Token: single})
	}
	if m := os.Getenv("PROVANT_METRICS_TOKEN"); m != "" {
		list = append(list, AdminTokenConfig{ID: "metrics", Scopes: []string{"metrics"}, Token: m})
	}
	var out []adminToken
	seen := map[string]bool{}
	for i, c := range list {
		if c.ID == "" || strings.ContainsAny(c.ID, " \t\n:") {
			return nil, fmt.Errorf("admin_tokens[%d]: id is required (no spaces or colons)", i)
		}
		if seen[c.ID] {
			return nil, fmt.Errorf("admin_tokens: id %q twice", c.ID)
		}
		seen[c.ID] = true
		t := adminToken{id: c.ID, scopes: map[string]bool{}}
		for _, sc := range c.Scopes {
			if !validScopes[sc] {
				return nil, fmt.Errorf("admin_tokens %q: unknown scope %q (read, write, metrics)", c.ID, sc)
			}
			t.scopes[sc] = true
		}
		n := 0
		for _, v := range []string{c.Token, c.TokenFile, c.TokenSHA256} {
			if v != "" {
				n++
			}
		}
		if n != 1 {
			return nil, fmt.Errorf("admin_tokens %q: give exactly one of token, token_file, token_sha256", c.ID)
		}
		switch {
		case c.Token != "":
			t.hash = sha256.Sum256([]byte(c.Token))
		case c.TokenFile != "":
			v, err := readSecretFile(c.TokenFile)
			if err != nil || v == "" {
				return nil, fmt.Errorf("admin_tokens %q: token_file unreadable or empty", c.ID)
			}
			t.hash = sha256.Sum256([]byte(v))
		default:
			b, err := hex.DecodeString(strings.TrimPrefix(c.TokenSHA256, "sha256:"))
			if err != nil || len(b) != 32 {
				return nil, fmt.Errorf("admin_tokens %q: token_sha256 must be 64 hex digits", c.ID)
			}
			copy(t.hash[:], b)
		}
		if len(t.scopes) == 0 {
			return nil, fmt.Errorf("admin_tokens %q: no scopes", c.ID)
		}
		out = append(out, t)
	}
	return out, nil
}

// bearer is the request's bearer token.
func bearer(r *http.Request) string {
	h := r.Header.Get("Authorization")
	if len(h) > 7 && strings.EqualFold(h[:7], "Bearer ") {
		return strings.TrimSpace(h[7:])
	}
	return ""
}

// authenticate finds the admin token of a request. Every token's hash is compared, in constant
// time, whatever matches: the time does not depend on which token (or how much of one) matched.
func (s *Server) authenticate(r *http.Request) *adminToken {
	tok := bearer(r)
	if tok == "" {
		return nil
	}
	h := sha256.Sum256([]byte(tok))
	ts := s.state().tokens
	var found *adminToken
	for i := range ts {
		if subtle.ConstantTimeCompare(h[:], ts[i].hash[:]) == 1 {
			found = &ts[i]
		}
	}
	return found
}

// ---------------------------------------------------------------- the actor of an admin call

type actorKey struct{}

// actor is who makes an admin call: its audit name ("admin:<token id>", "mcp") and token.
type actor struct {
	name    string
	tokenID string
	scopes  map[string]bool
}

func withActor(ctx context.Context, a *actor) context.Context {
	return context.WithValue(ctx, actorKey{}, a)
}

func actorOf(ctx context.Context) *actor {
	a, _ := ctx.Value(actorKey{}).(*actor)
	return a
}

// mcpActor is the stdio MCP server: whoever runs `provant mcp` holds the database already.
var mcpActor = &actor{name: "mcp", tokenID: "mcp", scopes: map[string]bool{"read": true, "write": true}}

func tokenActor(t *adminToken, name string) *actor {
	return &actor{name: name, tokenID: t.id, scopes: t.scopes}
}

// ---------------------------------------------------------------- limits

// Limits are the gateway's own limits (config "limits"; every field optional). The listener's
// (max_header_bytes and the *_timeout_seconds of the HTTP server) are read at start; the others
// at every request, so a reload changes them.
type Limits struct {
	MaxBodyBytes          int64   `json:"max_body_bytes"`                  // default 32 MiB: 413 above
	MaxHeaderBytes        int     `json:"max_header_bytes"`                // default 64 KiB: 431 above
	ReadHeaderTimeoutSecs int     `json:"read_header_timeout_seconds"`     // default 30
	ReadTimeoutSecs       int     `json:"read_timeout_seconds"`            // default 120 (headers and body)
	IdleTimeoutSecs       int     `json:"idle_timeout_seconds"`            // default 120 (keep-alive)
	LivenessOnly          bool    `json:"liveness_only"`                   // omit absolute generation deadlines
	UpstreamTimeoutSecs   int     `json:"upstream_timeout_seconds"`        // default 600: a non-stream attempt
	UpstreamHeaderSecs    int     `json:"upstream_header_timeout_seconds"` // default 120: a stream's first byte
	StreamIdleSecs        int     `json:"stream_idle_timeout_seconds"`     // default 120: between stream bytes
	StreamMaxSecs         int     `json:"stream_max_seconds"`              // default 3600: a whole stream
	MaxStreamsPerUser     int     `json:"max_streams_per_user"`            // default 50: 429 above
	MaxStreams            int     `json:"max_streams"`                     // default 10000: 429 above
	AdminRPS              float64 `json:"admin_rps"`                       // default 50 per token
	AdminBurst            int     `json:"admin_burst"`                     // default 100
	AuthFailMax           int     `json:"auth_fail_max"`                   // default 10 failures per window and client
	AuthFailWindowSecs    int     `json:"auth_fail_window_seconds"`        // default 60
	AuthFailBlockSecs     int     `json:"auth_fail_block_seconds"`         // default 60: 429 while blocked
}

// Check explicit overrides before applying defaults, including on standalone listeners.
func (l *Limits) UnmarshalJSON(data []byte) error {
	type plain Limits
	if err := json.Unmarshal(data, (*plain)(l)); err != nil {
		return err
	}
	if l.LivenessOnly && (l.UpstreamTimeoutSecs != 0 || l.StreamMaxSecs != 0) {
		return errors.New("limits.liveness_only conflicts with nonzero upstream_timeout_seconds or stream_max_seconds")
	}
	return nil
}

func orInt(v, def int) int {
	if v > 0 {
		return v
	}
	return def
}

// withDefaults is l with every unset field at its default.
func (l Limits) withDefaults() Limits {
	if l.MaxBodyBytes <= 0 {
		l.MaxBodyBytes = 32 << 20
	}
	l.MaxHeaderBytes = orInt(l.MaxHeaderBytes, 64<<10)
	l.ReadHeaderTimeoutSecs = orInt(l.ReadHeaderTimeoutSecs, 30)
	l.ReadTimeoutSecs = orInt(l.ReadTimeoutSecs, 120)
	l.IdleTimeoutSecs = orInt(l.IdleTimeoutSecs, 120)
	if !l.LivenessOnly {
		l.UpstreamTimeoutSecs = orInt(l.UpstreamTimeoutSecs, 600)
		l.StreamMaxSecs = orInt(l.StreamMaxSecs, 3600)
	}
	l.UpstreamHeaderSecs = orInt(l.UpstreamHeaderSecs, 120)
	l.StreamIdleSecs = orInt(l.StreamIdleSecs, 120)
	l.MaxStreamsPerUser = orInt(l.MaxStreamsPerUser, 50)
	l.MaxStreams = orInt(l.MaxStreams, 10000)
	if l.AdminRPS <= 0 {
		l.AdminRPS = 50
	}
	l.AdminBurst = orInt(l.AdminBurst, 100)
	l.AuthFailMax = orInt(l.AuthFailMax, 10)
	l.AuthFailWindowSecs = orInt(l.AuthFailWindowSecs, 60)
	l.AuthFailBlockSecs = orInt(l.AuthFailBlockSecs, 60)
	return l
}

func secs(n int) time.Duration { return time.Duration(n) * time.Second }

// HTTPServer is the listener's settings from the limits of the loaded config.
func (s *Server) HTTPServer(addr string, h http.Handler) *http.Server {
	l := s.state().limits
	return &http.Server{Addr: addr, Handler: h, MaxHeaderBytes: l.MaxHeaderBytes,
		ReadHeaderTimeout: secs(l.ReadHeaderTimeoutSecs), ReadTimeout: secs(l.ReadTimeoutSecs),
		IdleTimeout: secs(l.IdleTimeoutSecs)}
}

// guard holds the per-process counters of the gateway's own limits: streams in flight (per user
// and in all), admin call buckets (per token) and failed authentications (per client address).
type guard struct {
	mu      sync.Mutex
	streams map[string]int
	total   int
	buckets map[string]*bucket
	fails   map[string]*failures
	pruned  time.Time
}

type bucket struct {
	tokens float64
	at     time.Time
}

type failures struct {
	n            int
	since, until time.Time
}

func newGuard() *guard {
	return &guard{streams: map[string]int{}, buckets: map[string]*bucket{}, fails: map[string]*failures{}}
}

// openStream counts one stream of user; false (and the limit's name) when a limit is reached.
func (g *guard) openStream(user string, l Limits) (bool, string) {
	g.mu.Lock()
	defer g.mu.Unlock()
	if g.streams[user] >= l.MaxStreamsPerUser {
		return false, "streams_user"
	}
	if g.total >= l.MaxStreams {
		return false, "streams_global"
	}
	g.total++
	g.streams[user]++
	return true, ""
}

func (g *guard) closeStream(user string) {
	g.mu.Lock()
	defer g.mu.Unlock()
	g.total--
	if g.streams[user]--; g.streams[user] <= 0 {
		delete(g.streams, user)
	}
}

// allowAdmin takes one call from the token's bucket.
func (g *guard) allowAdmin(id string, l Limits, now time.Time) bool {
	g.mu.Lock()
	defer g.mu.Unlock()
	b := g.buckets[id]
	if b == nil {
		b = &bucket{tokens: float64(l.AdminBurst), at: now}
		g.buckets[id] = b
	}
	b.tokens += now.Sub(b.at).Seconds() * l.AdminRPS
	if b.tokens > float64(l.AdminBurst) {
		b.tokens = float64(l.AdminBurst)
	}
	b.at = now
	if b.tokens < 1 {
		return false
	}
	b.tokens--
	return true
}

// blocked tells whether a client address is blocked after too many failed authentications.
func (g *guard) blocked(addr string, now time.Time) bool {
	g.mu.Lock()
	defer g.mu.Unlock()
	f := g.fails[addr]
	return f != nil && now.Before(f.until)
}

// failed counts one failed authentication of addr; the N-th in a window blocks it.
func (g *guard) failed(addr string, l Limits, now time.Time) {
	g.mu.Lock()
	defer g.mu.Unlock()
	if now.Sub(g.pruned) > time.Minute {
		for k, f := range g.fails {
			if now.After(f.until) && now.Sub(f.since) > secs(l.AuthFailWindowSecs) {
				delete(g.fails, k)
			}
		}
		g.pruned = now
	}
	f := g.fails[addr]
	if f == nil || now.Sub(f.since) > secs(l.AuthFailWindowSecs) {
		f = &failures{since: now}
		g.fails[addr] = f
	}
	f.n++
	if f.n >= l.AuthFailMax {
		f.until = now.Add(secs(l.AuthFailBlockSecs))
		f.n, f.since = 0, now
	}
}

// clientAddr is the client's IP: the connection's peer, or with PROVANT_TRUST_PROXY=1 the first
// address of X-Forwarded-For (set it only behind a reverse proxy that writes that header).
func clientAddr(r *http.Request) string {
	if os.Getenv("PROVANT_TRUST_PROXY") == "1" {
		if xf := r.Header.Get("X-Forwarded-For"); xf != "" {
			a, _, _ := strings.Cut(xf, ",")
			return strings.TrimSpace(a)
		}
	}
	h, _, err := net.SplitHostPort(r.RemoteAddr)
	if err != nil {
		return r.RemoteAddr
	}
	return h
}

func tooMany(w http.ResponseWriter, limit, msg string, retryAfter int) {
	metrics.RateLimited.WithLabelValues(limit).Inc()
	if retryAfter > 0 {
		w.Header().Set("Retry-After", fmt.Sprint(retryAfter))
	}
	writeJSON(w, 429, map[string]any{"error": map[string]any{"message": msg, "type": "rate_limited", "code": limit,
		"param": nil, "provant": map[string]any{"origin": "gateway"}}})
}

// authAdmin authenticates an admin-surface request (admin API, MCP over HTTP, /metrics) and
// answers the refusal itself: 429 while the client is blocked for failed attempts, 401 without a
// known token, 403 without the scope. surface names it in the metrics.
func (s *Server) authAdmin(w http.ResponseWriter, r *http.Request, surface, scope string) *adminToken {
	l := s.state().limits
	addr, now := clientAddr(r), time.Now()
	if s.guard.blocked(addr, now) {
		tooMany(w, "auth_failures", "too many failed authentications from this address; try again later", l.AuthFailBlockSecs)
		return nil
	}
	t := s.authenticate(r)
	if t == nil {
		metrics.AuthFailures.WithLabelValues(surface).Inc()
		s.guard.failed(addr, l, now)
		jsonErr(w, 401, "authentication", "admin token required")
		return nil
	}
	if scope != "" && !t.can(scope) {
		jsonErr(w, 403, "permission", "this admin token has no "+scope+" scope")
		return nil
	}
	return t
}
