package store

import (
	"context"
	"database/sql"
	"encoding/json"
	"errors"
	"strings"
)

// ---------------------------------------------------------------- billing export
//
// The billing exporters read the ledger in seq order. A row's seq is assigned in its writing
// transaction; ExportHorizon is a seq below which every row is committed, so a page read up to it
// never skips a row of a transaction still open. Nothing here computes an amount: an event
// carries the ledger's columns, which are the strings the core's ledger_step returned.

// ExportEvent is one charged ledger row as the exporters and the export endpoint show it.
type ExportEvent struct {
	Seq        int64           `json:"seq"`
	ID         string          `json:"id"`
	Time       int64           `json:"time"`
	User       string          `json:"user"`
	Key        *string         `json:"key_id"`
	Plan       string          `json:"plan"`
	Account    *string         `json:"account"`
	Route      string          `json:"route"`
	Deployment string          `json:"deployment"`
	Model      string          `json:"model"`
	Tokens     ExportTokens    `json:"tokens"`
	Images     int64           `json:"images"`
	Cost       ExportAmount    `json:"cost"`
	Charge     ExportAmount    `json:"charge"`
	Unit       json.RawMessage `json:"unit"`
	Stream     bool            `json:"stream"`
	Labels     json.RawMessage `json:"labels"`
	// ClientRequestID is the client's X-Request-Id ("" when none); ID is the gateway's.
	ClientRequestID string `json:"client_request_id"`
	// Estimated and EstimatedParts are as the core's record has them: present only when a part
	// of the charge was estimated (the provider did not report it).
	Estimated      bool     `json:"estimated,omitempty"`
	EstimatedParts []string `json:"estimated_parts,omitempty"`
	// StreamEnd is why a streamed answer ended ("clean", "cut", "too_large"); absent for an answer
	// that was not streamed.
	StreamEnd string `json:"stream_end,omitempty"`
	// Pricing is the immutable price-book result, absent for unpriced rows.
	Pricing json.RawMessage `json:"pricing,omitempty"`
}

// ExportTokens are the metered token counts of a row (integers the core returned).
type ExportTokens struct {
	Input      int64 `json:"input"`
	CacheRead  int64 `json:"cache_read"`
	CacheWrite int64 `json:"cache_write"`
	Output     int64 `json:"output"`
	Reasoning  int64 `json:"reasoning"`
	Total      int64 `json:"total"`
}

// ExportAmount is an exact amount as the ledger stores it: the core's numerator and denominator
// strings, verbatim.
type ExportAmount struct {
	Num string `json:"num"`
	Den string `json:"den"`
}

// ExportHorizon is the highest seq below or at which every ledger row is committed. On Postgres
// it is read under a SHARE lock of the ledger (which waits for the writing transactions in
// flight, so every seq handed out before it is committed or rolled back); SQLite has one writer.
func (s *Store) ExportHorizon(ctx context.Context) (int64, error) {
	var h int64
	if s.Dialect != "postgres" {
		err := s.DB.QueryRowContext(ctx, `SELECT COALESCE(MAX(seq), 0) FROM ledger`).Scan(&h)
		return h, err
	}
	tx, err := s.DB.BeginTx(ctx, nil)
	if err != nil {
		return 0, err
	}
	defer tx.Rollback()
	if _, err := tx.ExecContext(ctx, `LOCK TABLE ledger IN SHARE MODE`); err != nil {
		return 0, err
	}
	if err := tx.QueryRowContext(ctx, `SELECT COALESCE(MAX(seq), 0) FROM ledger`).Scan(&h); err != nil {
		return 0, err
	}
	return h, tx.Commit()
}

// ExportPage reads up to limit ledger rows with after < seq <= horizon, in seq order.
func (s *Store) ExportPage(ctx context.Context, after, horizon int64, limit int) ([]ExportEvent, error) {
	rows, err := s.DB.QueryContext(ctx, s.q(`SELECT seq, request_id, time, user_id, key_id, plan, account, route,
		deployment, model, input_tokens, cache_read, cache_write, output_tokens, reasoning_tokens, tokens_total, images,
		cost_num, cost_den, charge_num, charge_den, unit, stream, labels, client_request_id, estimated_parts,
		stream_end, pricing FROM ledger WHERE seq > ? AND seq <= ? ORDER BY seq LIMIT ?`), after, horizon, limit)
	if err != nil {
		return nil, err
	}
	defer rows.Close()
	out := []ExportEvent{}
	for rows.Next() {
		var e ExportEvent
		var key, account sql.NullString
		var unit, labels, est string
		if err := rows.Scan(&e.Seq, &e.ID, &e.Time, &e.User, &key, &e.Plan, &account, &e.Route, &e.Deployment, &e.Model,
			&e.Tokens.Input, &e.Tokens.CacheRead, &e.Tokens.CacheWrite, &e.Tokens.Output, &e.Tokens.Reasoning, &e.Tokens.Total,
			&e.Images, &e.Cost.Num, &e.Cost.Den, &e.Charge.Num, &e.Charge.Den, &unit, &e.Stream, &labels, &e.ClientRequestID, &est,
			&e.StreamEnd, (*[]byte)(&e.Pricing)); err != nil {
			return nil, err
		}
		if est != "" {
			e.Estimated, e.EstimatedParts = true, strings.Split(est, ",")
		}
		if key.Valid {
			e.Key = &key.String
		}
		if account.Valid {
			e.Account = &account.String
		}
		e.Unit, e.Labels = json.RawMessage(unit), json.RawMessage(labels)
		out = append(out, e)
	}
	return out, rows.Err()
}

// ---------------------------------------------------------------- customer mapping

// SetCustomer maps a user to its customer id in an exporter's billing system ("" removes it).
func (s *Store) SetCustomer(ctx context.Context, user, exporter, customer string) error {
	ctx, cancel := s.bound(ctx)
	defer cancel()
	if customer == "" {
		_, err := s.DB.ExecContext(ctx, s.q(`DELETE FROM billing_customers WHERE user_id = ? AND exporter = ?`), user, exporter)
		return err
	}
	_, err := s.DB.ExecContext(ctx, s.q(`INSERT INTO billing_customers (user_id, exporter, customer) VALUES (?,?,?)
		ON CONFLICT (user_id, exporter) DO UPDATE SET customer = excluded.customer`), user, exporter, customer)
	return err
}

// Customers are a user's customer ids, by exporter.
func (s *Store) Customers(ctx context.Context, user string) (map[string]string, error) {
	ctx, cancel := s.bound(ctx)
	defer cancel()
	rows, err := s.DB.QueryContext(ctx, s.q(`SELECT exporter, customer FROM billing_customers WHERE user_id = ?`), user)
	if err != nil {
		return nil, err
	}
	defer rows.Close()
	out := map[string]string{}
	for rows.Next() {
		var e, c string
		if err := rows.Scan(&e, &c); err != nil {
			return nil, err
		}
		out[e] = c
	}
	return out, rows.Err()
}

// Customer is a user's customer id in one exporter's system ("" when unmapped).
func (s *Store) Customer(ctx context.Context, user, exporter string) (string, error) {
	ctx, cancel := s.bound(ctx)
	defer cancel()
	var c string
	err := s.DB.QueryRowContext(ctx, s.q(`SELECT customer FROM billing_customers WHERE user_id = ? AND exporter = ?`),
		user, exporter).Scan(&c)
	if errors.Is(err, sql.ErrNoRows) {
		return "", nil
	}
	return c, err
}

// ---------------------------------------------------------------- exporter cursors

// ExportCursor is an exporter's durable state.
type ExportCursor struct {
	Exporter      string  `json:"exporter"`
	Cursor        int64   `json:"cursor"`
	UpdatedAt     int64   `json:"updated_at"`
	LastSuccessAt *int64  `json:"last_success_at"`
	LastError     *string `json:"last_error"`
	LastErrorAt   *int64  `json:"last_error_at"`
	Exported      int64   `json:"exported"`
	Failed        int64   `json:"failed"`
	Skipped       int64   `json:"skipped"`
}

// Cursor reads (creating when missing) an exporter's cursor row.
func (s *Store) Cursor(ctx context.Context, exporter string) (*ExportCursor, error) {
	if _, err := s.DB.ExecContext(ctx, s.q(`INSERT INTO export_cursors (exporter) VALUES (?) ON CONFLICT (exporter) DO NOTHING`),
		exporter); err != nil {
		return nil, err
	}
	var c ExportCursor
	var ls, le sql.NullInt64
	var lerr sql.NullString
	err := s.DB.QueryRowContext(ctx, s.q(`SELECT exporter, cursor, updated_at, last_success_at, last_error, last_error_at,
		exported, failed, skipped FROM export_cursors WHERE exporter = ?`), exporter).
		Scan(&c.Exporter, &c.Cursor, &c.UpdatedAt, &ls, &lerr, &le, &c.Exported, &c.Failed, &c.Skipped)
	if err != nil {
		return nil, err
	}
	if ls.Valid {
		c.LastSuccessAt = &ls.Int64
	}
	if le.Valid {
		c.LastErrorAt = &le.Int64
	}
	if lerr.Valid {
		c.LastError = &lerr.String
	}
	return &c, nil
}

// ErrCursorMoved is a cursor commit whose expected position was not the stored one (another
// replica or a reset moved it): the caller re-reads it.
var ErrCursorMoved = errors.New("export cursor moved")

// ExportCarry is the carry of one customer on one meter: the exact remainder (below one unit) of
// the amounts an exporter has turned into whole meter values, as the core's meter_value wrote it.
type ExportCarry struct {
	Customer string `json:"customer"`
	Meter    string `json:"meter"`
	Num      string `json:"num"`
	Den      string `json:"den"`
}

// Carries reads an exporter's committed carries on one meter, by customer.
func (s *Store) Carries(ctx context.Context, exporter, meter string) (map[string]ExportCarry, error) {
	rows, err := s.DB.QueryContext(ctx, s.q(`SELECT customer, carry_num, carry_den FROM export_carries
		WHERE exporter = ? AND meter = ?`), exporter, meter)
	if err != nil {
		return nil, err
	}
	defer rows.Close()
	out := map[string]ExportCarry{}
	for rows.Next() {
		c := ExportCarry{Meter: meter}
		if err := rows.Scan(&c.Customer, &c.Num, &c.Den); err != nil {
			return nil, err
		}
		out[c.Customer] = c
	}
	return out, rows.Err()
}

// AdvanceCursor moves an exporter's cursor from `from` to `to` (compare-and-set) and counts the
// rows it delivered and skipped; the skips and the carries the page left are written in the same
// transaction, so a carry is always the one of the committed cursor.
func (s *Store) AdvanceCursor(ctx context.Context, exporter string, from, to, exported int64, skips []ExportSkip, carries []ExportCarry, now int64) error {
	tx, err := s.DB.BeginTx(ctx, nil)
	if err != nil {
		return err
	}
	defer tx.Rollback()
	res, err := tx.ExecContext(ctx, s.q(`UPDATE export_cursors SET cursor = ?, updated_at = ?, last_success_at = ?,
		exported = exported + ?, skipped = skipped + ? WHERE exporter = ? AND cursor = ?`),
		to, now, now, exported, int64(len(skips)), exporter, from)
	if err != nil {
		return err
	}
	if n, _ := res.RowsAffected(); n == 0 {
		return ErrCursorMoved
	}
	for _, sk := range skips {
		if _, err := tx.ExecContext(ctx, s.q(`INSERT INTO export_skips (exporter, event_id, seq, reason, at) VALUES (?,?,?,?,?)
			ON CONFLICT (exporter, event_id) DO UPDATE SET reason = excluded.reason, at = excluded.at`),
			exporter, sk.EventID, sk.Seq, sk.Reason, now); err != nil {
			return err
		}
	}
	for _, c := range carries {
		if _, err := tx.ExecContext(ctx, s.q(`INSERT INTO export_carries (exporter, customer, meter, carry_num, carry_den)
			VALUES (?,?,?,?,?) ON CONFLICT (exporter, customer, meter) DO UPDATE SET carry_num = excluded.carry_num,
			carry_den = excluded.carry_den`), exporter, c.Customer, c.Meter, c.Num, c.Den); err != nil {
			return err
		}
	}
	return tx.Commit()
}

// CursorFailed records a failed delivery attempt (the cursor does not move).
func (s *Store) CursorFailed(ctx context.Context, exporter, msg string, now int64) error {
	_, err := s.DB.ExecContext(ctx, s.q(`UPDATE export_cursors SET last_error = ?, last_error_at = ?, failed = failed + 1
		WHERE exporter = ?`), msg, now, exporter)
	return err
}

// ResetCursor sets an exporter's cursor (0: from the start of the ledger), forgets its skips
// at or after it, so they are tried again, and forgets its carries: the events from the cursor on
// are turned into meter values again from a carry of 0.
func (s *Store) ResetCursor(ctx context.Context, exporter string, to, now int64) error {
	if _, err := s.Cursor(ctx, exporter); err != nil {
		return err
	}
	tx, err := s.DB.BeginTx(ctx, nil)
	if err != nil {
		return err
	}
	defer tx.Rollback()
	if _, err := tx.ExecContext(ctx, s.q(`UPDATE export_cursors SET cursor = ?, updated_at = ?, last_error = NULL,
		last_error_at = NULL WHERE exporter = ?`), to, now, exporter); err != nil {
		return err
	}
	if _, err := tx.ExecContext(ctx, s.q(`DELETE FROM export_skips WHERE exporter = ? AND seq > ?`), exporter, to); err != nil {
		return err
	}
	if _, err := tx.ExecContext(ctx, s.q(`DELETE FROM export_carries WHERE exporter = ?`), exporter); err != nil {
		return err
	}
	return tx.Commit()
}

// ExportSkip is a ledger row an exporter did not deliver, and why.
type ExportSkip struct {
	EventID string `json:"event_id"`
	Seq     int64  `json:"seq"`
	Reason  string `json:"reason"`
	At      int64  `json:"at"`
}

// Skips lists an exporter's undelivered rows, newest first.
func (s *Store) Skips(ctx context.Context, exporter string, limit int) ([]ExportSkip, error) {
	rows, err := s.DB.QueryContext(ctx, s.q(`SELECT event_id, seq, reason, at FROM export_skips WHERE exporter = ?
		ORDER BY seq DESC LIMIT ?`), exporter, limit)
	if err != nil {
		return nil, err
	}
	defer rows.Close()
	out := []ExportSkip{}
	for rows.Next() {
		var k ExportSkip
		if err := rows.Scan(&k.EventID, &k.Seq, &k.Reason, &k.At); err != nil {
			return nil, err
		}
		out = append(out, k)
	}
	return out, rows.Err()
}

// TakeLease makes owner the one replica exporting for an exporter until `until` (true), unless
// another owner's lease still holds at now.
func (s *Store) TakeLease(ctx context.Context, exporter, owner string, now, until int64) (bool, error) {
	if _, err := s.Cursor(ctx, exporter); err != nil {
		return false, err
	}
	res, err := s.DB.ExecContext(ctx, s.q(`UPDATE export_cursors SET lease_owner = ?, lease_until = ?
		WHERE exporter = ? AND (lease_owner IS NULL OR lease_owner = ? OR lease_until < ?)`), owner, until, exporter, owner, now)
	if err != nil {
		return false, err
	}
	n, _ := res.RowsAffected()
	return n > 0, nil
}

// RenewLease extends owner's lease to until: false when owner no longer holds it (another replica
// took it after it ran out, or a reset of the lease). A run renews after each commit and stops
// when this is false.
func (s *Store) RenewLease(ctx context.Context, exporter, owner string, until int64) (bool, error) {
	res, err := s.DB.ExecContext(ctx, s.q(`UPDATE export_cursors SET lease_until = ? WHERE exporter = ? AND lease_owner = ?`),
		until, exporter, owner)
	if err != nil {
		return false, err
	}
	n, _ := res.RowsAffected()
	return n > 0, nil
}

// ReleaseLease ends owner's lease (a run that ended); a crashed run's lease ends at its time.
func (s *Store) ReleaseLease(ctx context.Context, exporter, owner string) error {
	_, err := s.DB.ExecContext(ctx, s.q(`UPDATE export_cursors SET lease_owner = NULL, lease_until = 0
		WHERE exporter = ? AND lease_owner = ?`), exporter, owner)
	return err
}
