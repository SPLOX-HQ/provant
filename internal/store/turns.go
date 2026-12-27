package store

import (
	"context"
	"crypto/aes"
	"crypto/cipher"
	"crypto/hkdf"
	"crypto/sha256"
	"database/sql"
	"encoding/binary"
	"errors"
)

const (
	maxTurnDepth = 2048
	maxTurnBytes = 32 << 20 // plaintext for the entire branch, not for each row
	turnOverhead = 12 + 16  // random GCM nonce and tag
)

// ErrTurnUnavailable deliberately does not distinguish an absent branch from one
// in a different scope, one that expired, or one that failed authentication.
var ErrTurnUnavailable = errors.New("conversation turn unavailable")
var ErrTurnLimit = errors.New("conversation branch exceeds its limit")

// Turn is a committed response and the input delta that led to it. Data is opaque
// to the store. A branch is identified by its last response, not a mutable head.
type Turn struct {
	Scope, ID, Parent, RequestID string
	ExpiresAt                    int64
	Data                         []byte
}

// TurnCipher holds the dedicated history key outside the database.
type TurnCipher struct {
	key   [32]byte
	ready bool
}

func NewTurnCipher(key []byte) (*TurnCipher, error) {
	if len(key) != 32 {
		return nil, errors.New("history requires a 32-byte key")
	}
	return &TurnCipher{key: [32]byte(key), ready: true}, nil
}

// binding derives a separate key per response, and the data its encryption
// authenticates: the entire link, including the branch limits and deadline, not
// just the opaque segment.
func (c *TurnCipher) binding(t Turn, depth, size int) (cipher.AEAD, []byte, error) {
	if c == nil || !c.ready || t.Scope == "" || t.ID == "" || t.RequestID == "" || t.Parent == t.ID {
		return nil, nil, ErrTurnUnavailable
	}
	b := []byte("provant/turn/v1")
	for _, v := range []string{t.Scope, t.ID, t.Parent, t.RequestID} {
		b = binary.AppendUvarint(b, uint64(len(v)))
		b = append(b, v...)
	}
	b = binary.AppendVarint(b, t.ExpiresAt)
	b = binary.AppendVarint(b, int64(depth))
	b = binary.AppendVarint(b, int64(size))
	k, err := hkdf.Key(sha256.New, c.key[:], nil, string(b), 32)
	if err != nil {
		return nil, nil, err
	}
	block, err := aes.NewCipher(k)
	clear(k)
	if err != nil {
		return nil, nil, err
	}
	aead, err := cipher.NewGCMWithRandomNonce(block)
	return aead, b, err
}

func (c *TurnCipher) open(t *Turn, depth, size int, payload []byte) error {
	aead, aad, err := c.binding(*t, depth, size)
	if err != nil {
		return err
	}
	if len(payload) <= aead.Overhead() {
		return ErrTurnUnavailable
	}
	t.Data, err = aead.Open(payload[:0], nil, payload, aad)
	if err != nil {
		return ErrTurnUnavailable
	}
	return nil
}

// AppendTurn inserts a new immutable segment in the charge transaction. Never
// upsert: two continuations of the same parent get distinct response IDs.
func (tx *Tx) AppendTurn(c *TurnCipher, t Turn, now int64) error {
	if t.ExpiresAt <= now || len(t.Data) == 0 {
		return ErrTurnUnavailable
	}
	if len(t.Data) > maxTurnBytes {
		return ErrTurnLimit
	}
	depth, size := 1, len(t.Data)
	if t.Parent != "" {
		p := Turn{Scope: t.Scope, ID: t.Parent}
		var d, n int
		var payload []byte
		q := `SELECT parent_id, request_id, expires_at, depth, chain_bytes, payload
			FROM conversation_turns WHERE scope=? AND response_id=? AND expires_at>?
			AND length(payload) BETWEEN ? AND ?`
		if tx.s.Dialect == "postgres" {
			q += " FOR SHARE"
		}
		err := tx.tx.QueryRowContext(tx.ctx, tx.s.q(q), t.Scope, t.Parent, now, turnOverhead+1, maxTurnBytes+turnOverhead).
			Scan(&p.Parent, &p.RequestID, &p.ExpiresAt, &d, &n, &payload)
		if errors.Is(err, sql.ErrNoRows) {
			return ErrTurnUnavailable
		}
		if err != nil {
			return err
		}
		if err := c.open(&p, d, n, payload); err != nil {
			return err
		}
		clear(p.Data)
		depth, size = d+1, n+len(t.Data)
		if depth > maxTurnDepth || size > maxTurnBytes {
			return ErrTurnLimit
		}
		t.ExpiresAt = min(t.ExpiresAt, p.ExpiresAt)
	}
	aead, aad, err := c.binding(t, depth, size)
	if err != nil {
		return err
	}
	body := aead.Seal(nil, nil, t.Data, aad)
	_, err = tx.tx.ExecContext(tx.ctx, tx.s.q(`INSERT INTO conversation_turns
		(scope,response_id,parent_id,request_id,expires_at,depth,chain_bytes,payload)
		VALUES (?,?,?,?,?,?,?,?)`), t.Scope, t.ID, t.Parent, t.RequestID, t.ExpiresAt, depth, size, body)
	return err
}

// LoadTurns reads a single snapshot, oldest first. Recurse over metadata only.
// Decreasing depth prevents cycles and the remaining-byte check bounds even a
// corrupt chain before fetching ciphertext. Never return a partial history.
func (s *Store) LoadTurns(ctx context.Context, c *TurnCipher, scope, id string, now int64) ([]Turn, error) {
	if scope == "" || id == "" {
		return nil, ErrTurnUnavailable
	}
	ctx, cancel := s.bound(ctx)
	defer cancel()
	q := `WITH RECURSIVE branch(scope,response_id,parent_id,depth,expires_at,remaining) AS (
		SELECT scope,response_id,parent_id,depth,expires_at,chain_bytes-(length(payload)-?)
		FROM conversation_turns WHERE scope=? AND response_id=? AND expires_at>?
		AND depth BETWEEN 1 AND ? AND chain_bytes BETWEEN 1 AND ?
		AND length(payload) BETWEEN ? AND chain_bytes+?
		UNION ALL
		SELECT p.scope,p.response_id,p.parent_id,p.depth,p.expires_at,p.chain_bytes-(length(p.payload)-?)
		FROM conversation_turns p JOIN branch b ON p.scope=b.scope AND p.response_id=b.parent_id
		WHERE p.depth=b.depth-1 AND p.depth>=1 AND p.expires_at>=b.expires_at
		AND p.chain_bytes=b.remaining AND length(p.payload) BETWEEN ? AND p.chain_bytes+?
	) SELECT t.response_id,t.parent_id,t.request_id,t.expires_at,t.depth,t.chain_bytes,t.payload
	FROM branch b JOIN conversation_turns t ON b.scope=t.scope AND b.response_id=t.response_id
	ORDER BY b.depth`
	rows, err := s.DB.QueryContext(ctx, s.q(q), turnOverhead, scope, id, now, maxTurnDepth, maxTurnBytes,
		turnOverhead+1, turnOverhead, turnOverhead, turnOverhead+1, turnOverhead)
	if err != nil {
		return nil, err
	}
	defer rows.Close()
	var out []Turn
	parent, total := "", 0
	for rows.Next() {
		t := Turn{Scope: scope}
		var depth, size int
		var payload []byte
		if err := rows.Scan(&t.ID, &t.Parent, &t.RequestID, &t.ExpiresAt, &depth, &size, &payload); err != nil {
			return nil, err
		}
		if t.Parent != parent || depth != len(out)+1 || size != total+len(payload)-turnOverhead || t.ExpiresAt <= now {
			return nil, ErrTurnUnavailable
		}
		if err := c.open(&t, depth, size, payload); err != nil {
			return nil, err
		}
		out = append(out, t)
		parent, total = t.ID, size
	}
	if err := rows.Err(); err != nil {
		return nil, err
	}
	if parent != id {
		return nil, ErrTurnUnavailable
	}
	return out, nil
}

// PurgeTurns cannot orphan a live branch: a child never outlives its parent.
func (s *Store) PurgeTurns(ctx context.Context, now int64) (int64, error) {
	ctx, cancel := s.bound(ctx)
	defer cancel()
	r, err := s.DB.ExecContext(ctx, s.q(`DELETE FROM conversation_turns WHERE expires_at<=?`), now)
	if err != nil {
		return 0, err
	}
	return r.RowsAffected()
}
