package store

import "context"

// Both cleanup and replacement must respect unresolved settlement, even after a crash.
const expiredClaim = `expires_at <= ? AND NOT EXISTS (
	SELECT 1 FROM settlements WHERE request_id = idempotency_keys.request_id AND state IN ('admitted','review'))`

// ClaimIdempotency records that request requestID holds the Idempotency-Key key of user until
// now+ttl or longer if settlement is unresolved. It answers the request
// that holds the key after the call: requestID when the claim took, else the earlier one. The row
// is unique per (user, key), so two replicas claiming at once cannot both take it.
func (s *Store) ClaimIdempotency(ctx context.Context, user, key, requestID string, now, ttl int64) (string, error) {
	ctx, cancel := s.bound(ctx)
	defer cancel()
	var holder string
	err := s.ledgerOnce(ctx, nil, func(t *Tx) error {
		var err error
		holder, err = t.claimIdempotency(user, key, requestID, now, ttl)
		return err
	})
	return holder, err
}

// Replace by delete + insert, not ON CONFLICT DO UPDATE: a Postgres statement
// waiting for a concurrent insert can see the conflicting key but not its new
// settlement in the statement snapshot. Never overwrite that unseen admission.
func (t *Tx) claimIdempotency(user, key, id string, now, ttl int64) (string, error) {
	if _, err := t.tx.ExecContext(t.ctx, t.s.q(`DELETE FROM idempotency_keys WHERE user_id = ? AND idem_key = ? AND `+expiredClaim), user, key, now); err != nil {
		return "", err
	}
	res, err := t.tx.ExecContext(t.ctx, t.s.q(`INSERT INTO idempotency_keys (user_id, idem_key, request_id, created_at, expires_at)
		VALUES (?,?,?,?,?) ON CONFLICT (user_id, idem_key) DO NOTHING`), user, key, id, now, now+ttl)
	if err != nil {
		return "", err
	}
	if n, err := res.RowsAffected(); err != nil || n == 1 {
		return id, err
	}
	var holder string
	err = t.tx.QueryRowContext(t.ctx, t.s.q(`SELECT request_id FROM idempotency_keys WHERE user_id = ? AND idem_key = ?`), user, key).Scan(&holder)
	return holder, err
}

// PurgeIdempotency deletes the records that expired before now.
func (s *Store) PurgeIdempotency(ctx context.Context, now int64) (int64, error) {
	r, err := s.DB.ExecContext(ctx, s.q(`DELETE FROM idempotency_keys WHERE `+expiredClaim), now)
	if err != nil {
		return 0, err
	}
	return r.RowsAffected()
}
