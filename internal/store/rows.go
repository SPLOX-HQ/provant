package store

import (
	"context"
	"database/sql"
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"strconv"
	"strings"

	"github.com/SPLOX-HQ/provant/internal/core"
)

// ---------------------------------------------------------------- ledger reads

// Row is one ledger row as reports and the CSV read it.
type Row struct {
	RequestID  string
	Time       int64
	User       string
	Plan       string
	Account    string
	Route      string
	Deployment string
	Model      string
	Tokens     Tokens
	Cost       core.Rat // as stored, exact
	Charge     core.Rat
	Unit       string
	Labels     [][2]string
	Stream     bool
	// ClientRequestID is the client's X-Request-Id ("" when none): kept, never a key.
	ClientRequestID string
	// EstimatedParts are the parts the core estimated, comma-separated ("input", "output",
	// "input,output"); "" when the provider's counts were used.
	EstimatedParts string
}

// Ledger reads the rows with from <= time < to, in time order.
func (s *Store) Ledger(ctx context.Context, from, to int64) ([]Row, error) {
	rows, err := s.DB.QueryContext(ctx, s.q(`SELECT request_id, time, user_id, plan, COALESCE(account, ''), route,
		deployment, model, input_tokens, cache_read, cache_write, output_tokens, reasoning_tokens,
		cost_num, cost_den, charge_num, charge_den, unit, labels, stream, client_request_id, estimated_parts
		FROM ledger WHERE time >= ? AND time < ? ORDER BY time, request_id`), from, to)
	if err != nil {
		return nil, err
	}
	defer rows.Close()
	var out []Row
	for rows.Next() {
		var r Row
		var cn, cd, chn, chd, unit, labels string
		if err := rows.Scan(&r.RequestID, &r.Time, &r.User, &r.Plan, &r.Account, &r.Route, &r.Deployment, &r.Model,
			&r.Tokens.Input, &r.Tokens.CacheRead, &r.Tokens.CacheWrite, &r.Tokens.Output, &r.Tokens.Reasoning,
			&cn, &cd, &chn, &chd, &unit, &labels, &r.Stream, &r.ClientRequestID, &r.EstimatedParts); err != nil {
			return nil, err
		}
		r.Cost, r.Charge, r.Unit = ratText(cn, cd), ratText(chn, chd), unit
		json.Unmarshal([]byte(labels), &r.Labels)
		out = append(out, r)
	}
	return out, rows.Err()
}

// BillingRev is the billing section's revision (see BumpBillingRev).
func (s *Store) BillingRev(ctx context.Context) (int64, error) {
	ctx, cancel := s.bound(ctx)
	defer cancel()
	var n int64
	err := s.DB.QueryRowContext(ctx, `SELECT rev FROM billing_rev WHERE id = 1`).Scan(&n)
	return n, err
}

// BumpBillingRev marks a change of the database's billing rows (users, accounts, keys): every
// replica sees the new revision on its next request and loads its core handle again. It answers
// the new revision.
func (s *Store) BumpBillingRev(ctx context.Context) (int64, error) {
	ctx, cancel := s.bound(ctx)
	defer cancel()
	var n int64
	err := s.DB.QueryRowContext(ctx, `UPDATE billing_rev SET rev = rev + 1 WHERE id = 1 RETURNING rev`).Scan(&n)
	return n, err
}

// NotesOf is what the ledger row of a request id keeps beside the core's record: the client's
// X-Request-Id ("" when none) and why a streamed answer ended ("" when it was not streamed); both ""
// when there is no row.
func (s *Store) NotesOf(ctx context.Context, id string) (clientRequestID, streamEnd string, err error) {
	ctx, cancel := s.bound(ctx)
	defer cancel()
	err = s.DB.QueryRowContext(ctx, s.q(`SELECT client_request_id, stream_end FROM ledger WHERE request_id = ?`), id).
		Scan(&clientRequestID, &streamEnd)
	if errors.Is(err, sql.ErrNoRows) {
		return "", "", nil
	}
	return clientRequestID, streamEnd, err
}

// RecordOf is the stored charge record of a request id (nil when none).
func (s *Store) RecordOf(ctx context.Context, id string) (json.RawMessage, error) {
	ctx, cancel := s.bound(ctx)
	defer cancel()
	var rec string
	err := s.DB.QueryRowContext(ctx, s.q(`SELECT record FROM ledger WHERE request_id = ?`), id).Scan(&rec)
	if errors.Is(err, sql.ErrNoRows) {
		return nil, nil
	}
	return json.RawMessage(rec), err
}

// LedgerCount counts the ledger rows of a request id (0 or 1).
func (s *Store) LedgerCount(ctx context.Context, id string) (int, error) {
	ctx, cancel := s.bound(ctx)
	defer cancel()
	var n int
	err := s.DB.QueryRowContext(ctx, s.q(`SELECT COUNT(*) FROM ledger WHERE request_id = ?`), id).Scan(&n)
	return n, err
}

// RequestIDsOfClient are the gateway's request ids of the ledger rows kept with the client's
// X-Request-Id clientID, in ledger order.
func (s *Store) RequestIDsOfClient(ctx context.Context, clientID string) ([]string, error) {
	ctx, cancel := s.bound(ctx)
	defer cancel()
	rows, err := s.DB.QueryContext(ctx, s.q(`SELECT request_id FROM ledger WHERE client_request_id = ? ORDER BY time, request_id`), clientID)
	if err != nil {
		return nil, err
	}
	defer rows.Close()
	var out []string
	for rows.Next() {
		var id string
		if err := rows.Scan(&id); err != nil {
			return nil, err
		}
		out = append(out, id)
	}
	return out, rows.Err()
}

// ---------------------------------------------------------------- admin rows

// Doc is an admin-managed billing row: its id and its billing-section JSON.
type Doc struct {
	ID        string          `json:"id"`
	Doc       json.RawMessage `json:"doc"`
	CreatedAt int64           `json:"created_at"`
}

func (s *Store) table(kind string) string {
	if kind == "users" {
		return "users"
	}
	return "accounts"
}

// PutDoc inserts or replaces a user or account row.
func (s *Store) PutDoc(ctx context.Context, kind, id string, doc json.RawMessage, now int64) error {
	ctx, cancel := s.bound(ctx)
	defer cancel()
	_, err := s.DB.ExecContext(ctx, s.q(`INSERT INTO `+s.table(kind)+` (id, doc, created_at) VALUES (?,?,?)
		ON CONFLICT (id) DO UPDATE SET doc = excluded.doc`), id, string(doc), now)
	return err
}

// GetDoc reads one user or account row.
func (s *Store) GetDoc(ctx context.Context, kind, id string) (*Doc, error) {
	ctx, cancel := s.bound(ctx)
	defer cancel()
	var d Doc
	var doc string
	err := s.DB.QueryRowContext(ctx, s.q(`SELECT id, doc, created_at FROM `+s.table(kind)+` WHERE id = ?`), id).
		Scan(&d.ID, &doc, &d.CreatedAt)
	if errors.Is(err, sql.ErrNoRows) {
		return nil, nil
	}
	if err != nil {
		return nil, err
	}
	d.Doc = json.RawMessage(doc)
	return &d, nil
}

// ListDocs lists users or accounts.
func (s *Store) ListDocs(ctx context.Context, kind string) ([]Doc, error) {
	ctx, cancel := s.bound(ctx)
	defer cancel()
	rows, err := s.DB.QueryContext(ctx, `SELECT id, doc, created_at FROM `+s.table(kind)+` ORDER BY id`)
	if err != nil {
		return nil, err
	}
	defer rows.Close()
	var out []Doc
	for rows.Next() {
		var d Doc
		var doc string
		if err := rows.Scan(&d.ID, &doc, &d.CreatedAt); err != nil {
			return nil, err
		}
		d.Doc = json.RawMessage(doc)
		out = append(out, d)
	}
	return out, rows.Err()
}

// DeleteDoc deletes a user or account row; false when there was none.
func (s *Store) DeleteDoc(ctx context.Context, kind, id string) (bool, error) {
	ctx, cancel := s.bound(ctx)
	defer cancel()
	res, err := s.DB.ExecContext(ctx, s.q(`DELETE FROM `+s.table(kind)+` WHERE id = ?`), id)
	if err != nil {
		return false, err
	}
	n, _ := res.RowsAffected()
	return n > 0, nil
}

// Key is a virtual key; the secret itself is never stored, only its hash. Name, ExpiresAt, Limits,
// RPM and TPM are optional; RevokedAt is set by a revocation (the row is kept so that its name, usage
// and audit stay readable).
type Key struct {
	ID         string          `json:"id"`
	Hash       string          `json:"-"`
	User       string          `json:"user"`
	Routes     []string        `json:"routes,omitempty"`
	Prefix     string          `json:"prefix"`
	CreatedAt  int64           `json:"created_at"`
	Name       *string         `json:"name"`
	ExpiresAt  *int64          `json:"expires_at"`
	Limits     json.RawMessage `json:"limits"`
	RPM        *int64          `json:"rpm"`
	TPM        *int64          `json:"tpm"`
	LastUsedAt *int64          `json:"last_used_at"`
	RevokedAt  *int64          `json:"revoked_at"`
}

// HasLimits says whether the key has limits of its own (window limits, rpm or tpm).
func (k *Key) HasLimits() bool {
	return (len(k.Limits) > 0 && string(k.Limits) != "null" && string(k.Limits) != "[]") || k.RPM != nil || k.TPM != nil
}

const keyCols = `id, hash, user_id, routes, prefix, created_at, name, expires_at, limits, rpm, tpm, last_used_at, revoked_at`

func nullStr(p *string) any {
	if p == nil {
		return nil
	}
	return *p
}

func nullInt(p *int64) any {
	if p == nil {
		return nil
	}
	return *p
}

func nullRaw(b json.RawMessage) any {
	if len(b) == 0 || string(b) == "null" {
		return nil
	}
	return string(b)
}

// PutKey stores a new key.
func (s *Store) PutKey(ctx context.Context, k Key) error {
	ctx, cancel := s.bound(ctx)
	defer cancel()
	var routes any
	if k.Routes != nil {
		routes = jsonText(k.Routes)
	}
	_, err := s.DB.ExecContext(ctx, s.q(`INSERT INTO keys (`+keyCols+`) VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?)`),
		k.ID, k.Hash, k.User, routes, k.Prefix, k.CreatedAt, nullStr(k.Name), nullInt(k.ExpiresAt), nullRaw(k.Limits),
		nullInt(k.RPM), nullInt(k.TPM), nullInt(k.LastUsedAt), nullInt(k.RevokedAt))
	if err != nil && isUnique(err) {
		return ErrDuplicateName
	}
	return err
}

// UpdateKey writes a key's changeable fields: hash and prefix (rotation), routes, name, expiry,
// limits, rpm, tpm and the revocation time. Same id, user and creation time.
func (s *Store) UpdateKey(ctx context.Context, k Key) (bool, error) {
	ctx, cancel := s.bound(ctx)
	defer cancel()
	var routes any
	if k.Routes != nil {
		routes = jsonText(k.Routes)
	}
	res, err := s.DB.ExecContext(ctx, s.q(`UPDATE keys SET hash = ?, prefix = ?, routes = ?, name = ?, expires_at = ?,
		limits = ?, rpm = ?, tpm = ?, revoked_at = ? WHERE id = ?`),
		k.Hash, k.Prefix, routes, nullStr(k.Name), nullInt(k.ExpiresAt), nullRaw(k.Limits), nullInt(k.RPM), nullInt(k.TPM),
		nullInt(k.RevokedAt), k.ID)
	if err != nil {
		if isUnique(err) {
			return false, ErrDuplicateName
		}
		return false, err
	}
	n, _ := res.RowsAffected()
	return n > 0, nil
}

// ErrDuplicateName is a key name already used by another live key of the same user.
var ErrDuplicateName = errors.New("duplicate key name")

func isUnique(err error) bool {
	m := err.Error()
	return strings.Contains(m, "UNIQUE constraint failed: keys.user_id, keys.name") || strings.Contains(m, "keys_user_name") ||
		(strings.Contains(m, "23505") && strings.Contains(m, "keys_user_name"))
}

// TouchKey records a use of the key (at most one write per key and minute is made by the caller).
func (s *Store) TouchKey(ctx context.Context, id string, at int64) error {
	ctx, cancel := s.bound(ctx)
	defer cancel()
	_, err := s.DB.ExecContext(ctx, s.q(`UPDATE keys SET last_used_at = ? WHERE id = ? AND (last_used_at IS NULL OR last_used_at < ?)`), at, id, at)
	return err
}

func scanKey(sc interface{ Scan(...any) error }) (*Key, error) {
	var k Key
	var routes, name, limits sql.NullString
	var exp, rpm, tpm, used, rev sql.NullInt64
	if err := sc.Scan(&k.ID, &k.Hash, &k.User, &routes, &k.Prefix, &k.CreatedAt, &name, &exp, &limits, &rpm, &tpm, &used, &rev); err != nil {
		return nil, err
	}
	if routes.Valid {
		json.Unmarshal([]byte(routes.String), &k.Routes)
	}
	if name.Valid {
		k.Name = &name.String
	}
	if limits.Valid {
		k.Limits = json.RawMessage(limits.String)
	}
	for _, p := range []struct {
		v   sql.NullInt64
		dst **int64
	}{{exp, &k.ExpiresAt}, {rpm, &k.RPM}, {tpm, &k.TPM}, {used, &k.LastUsedAt}, {rev, &k.RevokedAt}} {
		if p.v.Valid {
			x := p.v.Int64
			*p.dst = &x
		}
	}
	return &k, nil
}

// KeyByHash finds a key by the hash of its secret (revoked keys too: the caller refuses them).
func (s *Store) KeyByHash(ctx context.Context, hash string) (*Key, error) {
	ctx, cancel := s.bound(ctx)
	defer cancel()
	k, err := scanKey(s.DB.QueryRowContext(ctx, s.q(`SELECT `+keyCols+` FROM keys WHERE hash = ?`), hash))
	if errors.Is(err, sql.ErrNoRows) {
		return nil, nil
	}
	return k, err
}

// KeyByID reads a key.
func (s *Store) KeyByID(ctx context.Context, id string) (*Key, error) {
	ctx, cancel := s.bound(ctx)
	defer cancel()
	k, err := scanKey(s.DB.QueryRowContext(ctx, s.q(`SELECT `+keyCols+` FROM keys WHERE id = ?`), id))
	if errors.Is(err, sql.ErrNoRows) {
		return nil, nil
	}
	return k, err
}

// ListKeys lists keys, of one user when user != "".
func (s *Store) ListKeys(ctx context.Context, user string) ([]Key, error) {
	ctx, cancel := s.bound(ctx)
	defer cancel()
	q, args := `SELECT `+keyCols+` FROM keys ORDER BY id`, []any{}
	if user != "" {
		q, args = `SELECT `+keyCols+` FROM keys WHERE user_id = ? ORDER BY id`, []any{user}
	}
	rows, err := s.DB.QueryContext(ctx, s.q(q), args...)
	if err != nil {
		return nil, err
	}
	defer rows.Close()
	out := []Key{}
	for rows.Next() {
		k, err := scanKey(rows)
		if err != nil {
			return nil, err
		}
		out = append(out, *k)
	}
	return out, rows.Err()
}

// DeleteKey deletes a key row (tests and tools; the admin API revokes instead).
func (s *Store) DeleteKey(ctx context.Context, id string) (bool, error) {
	ctx, cancel := s.bound(ctx)
	defer cancel()
	res, err := s.DB.ExecContext(ctx, s.q(`DELETE FROM keys WHERE id = ?`), id)
	if err != nil {
		return false, err
	}
	n, _ := res.RowsAffected()
	return n > 0, nil
}

// Backup writes a consistent copy of a SQLite database to path (VACUUM INTO: it runs while the
// gateway serves). Postgres is backed up with pg_dump (scripts/backup.sh).
func (s *Store) Backup(ctx context.Context, path string) error {
	if s.Dialect != "sqlite" {
		return fmt.Errorf("provant backup is for SQLite; back up Postgres with pg_dump (scripts/backup.sh)")
	}
	if _, err := os.Stat(path); err == nil {
		return fmt.Errorf("%s exists", path)
	}
	_, err := s.DB.ExecContext(ctx, `VACUUM INTO ?`, path)
	return err
}

// ReportKeyColumns are the ledger columns the spend report's groups follow: the rows of one group
// come together when the rows are read in this column's order. by=day follows time; by=label has
// no column (the labels are JSON), its rows come in time order.
var ReportKeyColumns = map[string]string{"user": "user_id", "account": "account", "plan": "plan",
	"model": "model", "route": "route", "deployment": "deployment", "key": "key_id"}

// KeyedRecord is a charge record with its group key as the database has it ("" for a NULL
// account; the day number for by=day; "" for by=label).
type KeyedRecord struct {
	RecordRow
	Key string
}

// EachLedgerRecordOfKey calls fn on the period's ledger rows of one virtual key ("" for rows of
// no key), in time order.
func (s *Store) EachLedgerRecordOfKey(ctx context.Context, from, to int64, key string, fn func(KeyedRecord) error) error {
	rows, err := s.DB.QueryContext(ctx, s.q(`SELECT record, time FROM ledger
		WHERE time >= ? AND time < ? AND COALESCE(key_id, '') = ? ORDER BY time, request_id`), from, to, key)
	if err != nil {
		return err
	}
	defer rows.Close()
	for rows.Next() {
		var rec string
		r := KeyedRecord{Key: key}
		if err := rows.Scan(&rec, &r.Time); err != nil {
			return err
		}
		r.Record = json.RawMessage(rec)
		if err := fn(r); err != nil {
			return err
		}
	}
	return rows.Err()
}

// LedgerKeys are the virtual keys of the period's ledger rows, in order ("" first: rows of no key).
func (s *Store) LedgerKeys(ctx context.Context, from, to int64) ([]string, error) {
	rows, err := s.DB.QueryContext(ctx, s.q(`SELECT DISTINCT COALESCE(key_id, '') FROM ledger WHERE time >= ? AND time < ?
		ORDER BY 1`), from, to)
	if err != nil {
		return nil, err
	}
	defer rows.Close()
	out := []string{}
	for rows.Next() {
		var k string
		if err := rows.Scan(&k); err != nil {
			return nil, err
		}
		out = append(out, k)
	}
	return out, rows.Err()
}

// EachLedgerRecord reads the charge records of [from, to) in the order of the column by names
// (ReportKeyColumns; time otherwise), then time and request id, from one query, and hands them to
// fn one at a time: memory holds one row, not the period. (Keyset paging, one query per page, would
// sort the period again for every page.)
func (s *Store) EachLedgerRecord(ctx context.Context, from, to int64, by string, fn func(KeyedRecord) error) error {
	keyExpr := "''"
	if c, ok := ReportKeyColumns[by]; ok {
		keyExpr = c
		if c == "account" || c == "key_id" {
			keyExpr = "COALESCE(" + c + ", '')"
		}
	}
	// Postgres refuses a constant in ORDER BY: by=day and by=label read in time order.
	order := "time, request_id"
	if keyExpr != "''" {
		order = keyExpr + ", " + order
	}
	rows, err := s.DB.QueryContext(ctx, s.q(`SELECT record, time, `+keyExpr+` FROM ledger
		WHERE time >= ? AND time < ? ORDER BY `+order), from, to)
	if err != nil {
		return err
	}
	defer rows.Close()
	for rows.Next() {
		var rec string
		var r KeyedRecord
		if err := rows.Scan(&rec, &r.Time, &r.Key); err != nil {
			return err
		}
		r.Record = json.RawMessage(rec)
		if by == "day" {
			r.Key = strconv.FormatInt(r.Time/86400, 10)
		}
		if err := fn(r); err != nil {
			return err
		}
	}
	return rows.Err()
}
