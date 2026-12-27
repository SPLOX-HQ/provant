package gateway

import (
	"context"
	"log/slog"
	"net/http"
	"time"

	"github.com/SPLOX-HQ/provant/internal/envint"
)

// Idempotent retries. The ledger is keyed by the gateway's own request id, so a client's
// X-Request-Id never deduplicates a charge. A client that wants a retry not to be served twice
// sends Idempotency-Key: the key, scoped to the request's user, is recorded at admission, before
// the upstream call, for at least PROVANT_IDEMPOTENCY_TTL_S seconds (default 86400).
func idempotencyTTL() int64 {
	return int64(envint.Get("PROVANT_IDEMPOTENCY_TTL_S", 86400, 1))
}

// claimIdempotency records the request's Idempotency-Key for its user before the upstream call.
// When another request holds the key and its record has not expired (in flight or completed, on any
// replica), the request is refused with 409 idempotency_key_reused naming that request: no upstream
// call, nothing charged. false when it answered the client.
func (s *Server) claimIdempotency(w http.ResponseWriter, c *call) bool {
	if c.ns.wallet != nil && c.ns.wallet.postpaid {
		return true // beginSettlement claims and admits atomically
	}
	user := c.who.userID
	if c.principal != nil {
		user = c.scope
	}
	if user == "" {
		user = "key:" + c.keyHash
	}
	holder, err := s.Store.ClaimIdempotency(context.Background(), user, c.idemKey, c.requestID, c.now, idempotencyTTL())
	return s.checkClaim(w, c, holder, err)
}

func (s *Server) checkClaim(w http.ResponseWriter, c *call, holder string, err error) bool {
	if err != nil {
		s.dbErr(w, err)
		return false
	}
	if holder == c.requestID {
		return true
	}
	c.log.refusal = "idempotency_key_reused"
	writeJSON(w, 409, map[string]any{"error": map[string]any{
		"message": "Idempotency-Key already used by request " + holder + "; the original request is not repeated",
		"type":    "invalid_request_error", "param": nil, "code": "idempotency_key_reused",
		"provant": map[string]any{"origin": "gateway", "original_request_id": holder}}})
	return false
}

// housekeeping deletes the Idempotency-Key records past their expiry, every 10 minutes, until ctx
// ends.
func (s *Server) housekeeping(ctx context.Context) {
	t := time.NewTicker(10 * time.Minute)
	defer t.Stop()
	for {
		select {
		case <-ctx.Done():
			return
		case <-t.C:
			if _, err := s.Store.PurgeTurns(ctx, s.Now().Unix()); err != nil {
				slog.Warn("turn expiry cleanup failed")
			}
			if n, err := s.Store.PurgeIdempotency(ctx, s.Now().Unix()); err != nil {
				slog.Warn("idempotency purge failed", "error", err)
			} else if n > 0 {
				slog.Debug("idempotency keys purged", "rows", n)
			}
		}
	}
}
