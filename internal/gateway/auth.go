package gateway

import (
	"context"
	"crypto/sha256"
	"crypto/subtle"
	"net/http"
	"strings"
	"time"

	"github.com/SPLOX-HQ/provant/internal/identity"
	"github.com/SPLOX-HQ/provant/internal/metrics"
	"github.com/SPLOX-HQ/provant/internal/store"
)

// clientAuth is a client request's authenticated bearer: a configured app key, or a virtual key
// (its hash, and its row when the database holds it; a key of the file's billing section has
// none).
type clientAuth struct {
	bearer  string
	keyHash string
	key     *store.Key
}

// invalidKey is the one answer every failed client authentication gets: 401 in OpenAI's error
// shape, the same whatever the request carries, never echoing the bearer.
func invalidKey(w http.ResponseWriter) {
	writeJSON(w, 401, map[string]any{"error": map[string]any{"message": "Incorrect API key provided.",
		"type": "invalid_request_error", "param": nil, "code": "invalid_api_key"}})
}

func bearerOf(r *http.Request) string {
	return strings.TrimSpace(strings.TrimPrefix(r.Header.Get("Authorization"), "Bearer "))
}

// appKey tells whether bearer is one of the config's app keys (the core config's "keys"),
// comparing SHA-256 hashes in constant time against every key.
func (ns *state) appKey(bearer string) bool {
	if bearer == "" {
		return false
	}
	h := sha256.Sum256([]byte(bearer))
	ok := 0
	for _, k := range ns.appKeys {
		ok |= subtle.ConstantTimeCompare(h[:], k[:])
	}
	return ok == 1
}

// authClient runs first on every client endpoint, before the body is read and before any user
// step. An address blocked after too many failed authentications gets 429 auth_failures whatever
// it sends. A virtual key (sk-u-) must be in the database or the file's billing section and be
// neither revoked nor expired (401 key_revoked, key_expired); any other bearer must be a
// configured app key. Anything else is 401 invalid_api_key. Every failure counts once toward the
// address's block and once in provant_auth_failures_total; nothing else happens for it: no user is
// resolved or created, nothing is admitted, no webhook is sent. It answers the caller, or the
// refusal it wrote (for the request log).
func (s *Server) authClient(ctx context.Context, w http.ResponseWriter, ns *state, r *http.Request) (*clientAuth, string) {
	addr := clientAddr(r)
	now := time.Now()
	if s.guard.blocked(addr, now) {
		tooMany(w, "auth_failures", "too many failed authentications from this address; try again later", ns.limits.AuthFailBlockSecs)
		return nil, "auth_failures"
	}
	failed := func(surface string) {
		metrics.AuthFailures.WithLabelValues(surface).Inc()
		s.guard.failed(addr, ns.limits, now)
	}
	if ns.authority != nil {
		token := bearer(r)
		err := ns.authority.Verify(token, now)
		if identity.Unavailable(err) {
			jsonErr(w, 503, "authorization_unavailable", "Authorization unavailable.")
			return nil, "authorization_unavailable"
		}
		if len(r.Header.Values("Authorization")) != 1 || token == "" || err != nil {
			failed("client")
			invalidKey(w)
			return nil, "invalid_api_key"
		}
		return &clientAuth{bearer: token}, ""
	}
	bearer := bearerOf(r)
	if strings.HasPrefix(bearer, "sk-u-") {
		h := KeyHash(bearer)
		k, err := s.Store.KeyByHash(ctx, h)
		if err != nil {
			s.dbErr(w, err)
			return nil, "database"
		}
		if _, inFile := copyMap(ns.billing["keys"])[h]; k == nil && !inFile {
			failed("virtual_key")
			invalidKey(w)
			return nil, "invalid_api_key"
		}
		if code, msg := keyRefusal(k, s.Now().Unix()); code != "" {
			failed("virtual_key")
			writeKeyRefusal(w, code, msg)
			return nil, code
		}
		return &clientAuth{bearer: bearer, keyHash: h, key: k}, ""
	}
	if !ns.appKey(bearer) {
		failed("client")
		invalidKey(w)
		return nil, "invalid_api_key"
	}
	return &clientAuth{bearer: bearer}, ""
}
