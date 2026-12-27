package store

import (
	"bytes"
	"context"
	"database/sql"
	"encoding/json"
	"errors"
	"slices"
	"strings"
	"time"
	"unicode/utf8"
)

// PendingSettlement carries the exact stored body. Only commit sends Payload:
// release sends just the id. Destination is a wallet fingerprint, not a URL or secret.
type PendingSettlement struct {
	ID, Destination, State, Book string
	Payload                      json.RawMessage
}

// ErrSettlementConflict means a missing prerequisite or a conflicting replay.
// Never include the wallet body in an error.
var ErrSettlementConflict = errors.New("settlement: missing row, invalid transition or conflicting replay")

func jsonObject(b json.RawMessage) bool {
	return utf8.Valid(b) && json.Valid(b) && bytes.TrimSpace(b)[0] == '{'
}

// SettlementIdentity is server-owned. It contains neither a grant nor a quote.
type SettlementIdentity struct {
	ID         string            `json:"id"`
	Account    string            `json:"account"`
	User       string            `json:"user"`
	Model      string            `json:"model"`
	Attributes map[string]string `json:"attributes,omitempty"`
	Version    string            `json:"pricing_version"`
}

// AdmitPostpaid grants a single caller permission to dispatch. Even a byte-identical
// second insert must not start another generation after a lost response or a crash.
func (s *Store) AdmitPostpaid(ctx context.Context, destination string, p SettlementIdentity) error {
	_, err := s.AdmitPostpaidWithKey(ctx, destination, p, "", "", 0, 0)
	return err
}

// AdmitPostpaidWithKey claims the optional key and admits in one transaction.
// A different holder means no admission. Even a very short TTL cannot leave a
// window for cleanup or another replica between the two writes.
func (s *Store) AdmitPostpaidWithKey(ctx context.Context, destination string, p SettlementIdentity, scope, key string, now, ttl int64) (string, error) {
	if p.User == "" || p.Account == "" || p.Model == "" || p.Version == "" {
		return "", ErrSettlementConflict
	}
	payload, err := json.Marshal(p)
	if err != nil {
		return "", err
	}
	ctx, cancel := s.bound(ctx)
	defer cancel()
	holder := p.ID
	err = s.ledgerOnce(ctx, []string{RecordKey(p.ID)}, func(t *Tx) error {
		if key != "" {
			var err error
			holder, err = t.claimIdempotency(scope, key, p.ID, now, ttl)
			if err != nil || holder != p.ID {
				return err
			}
		}
		return t.beginSettlement(p.ID, destination, "postpaid", "admitted", payload)
	})
	return holder, err
}

// PrepareSettlement persists the intent before reserve.
func (s *Store) PrepareSettlement(ctx context.Context, id, destination string, payload json.RawMessage) error {
	ctx, cancel := s.bound(ctx)
	defer cancel()
	return s.ledgerOnce(ctx, []string{RecordKey(id)}, func(t *Tx) error {
		return t.beginSettlement(id, destination, "reserved", "preparing", payload)
	})
}

// Use one clock for admission, heartbeat and the recovery cutoff. Replicas
// must not age another replica's active call using their own wall clocks.
func (s *Store) settlementClock() string {
	if s.Dialect == "postgres" {
		return `floor(extract(epoch from statement_timestamp()))::bigint`
	}
	return `unixepoch()`
}

// Both callers serialize with the ledger's record key, even before either row exists.
func (t *Tx) beginSettlement(id, destination, policy, state string, payload json.RawMessage) error {
	var body struct{ ID string }
	if strings.TrimSpace(id) == "" || strings.TrimSpace(destination) == "" || !jsonObject(payload) ||
		json.Unmarshal(payload, &body) != nil || body.ID != id {
		return ErrSettlementConflict
	}
	res, err := t.tx.ExecContext(t.ctx, t.s.q(`INSERT INTO settlements (request_id, destination, policy, state, payload, updated_at)
		SELECT ?, ?, ?, ?, ?, `+t.s.settlementClock()+` WHERE NOT EXISTS (SELECT 1 FROM ledger WHERE request_id = ?)
		ON CONFLICT (request_id) DO NOTHING`), id, destination, policy, state, string(payload), id)
	if policy == "postpaid" {
		return settlementChanged(res, err)
	}
	if err != nil {
		return err
	}
	if n, err := res.RowsAffected(); err != nil || n == 1 {
		return err
	}
	return t.matchSettlement(id, "preparing", destination, payload)
}

// HeartbeatPostpaid renews only live admissions. A concurrent terminal write
// wins: the heartbeat never changes state, payload or delivery times.
func (s *Store) HeartbeatPostpaid(ctx context.Context, id string) error {
	ctx, cancel := s.bound(ctx)
	defer cancel()
	_, err := s.DB.ExecContext(ctx, s.q(`UPDATE settlements SET updated_at = `+s.settlementClock()+`
		WHERE request_id = ? AND state = 'admitted'`), id)
	return err
}

// A retry may observe exactly the result of its own transition. Do not rewrite
// timestamps, reset a retry delay or allow a stale confirmation to resume work.
func (s *Store) transition(ctx context.Context, id, target, book, query string, args ...any) error {
	ctx, cancel := s.bound(ctx)
	defer cancel()
	res, err := s.DB.ExecContext(ctx, s.q(query), args...)
	if err != nil {
		return err
	}
	if n, err := res.RowsAffected(); err != nil || n == 1 {
		return err
	}
	var state, pinned string
	err = s.DB.QueryRowContext(ctx, s.q(`SELECT state, book FROM settlements WHERE request_id = ?`), id).Scan(&state, &pinned)
	if err != nil && !errors.Is(err, sql.ErrNoRows) {
		return err
	}
	if (state == target || target == "release" && state == "released") && (book == "" || pinned == book) {
		return nil
	}
	return ErrSettlementConflict
}

// ConfirmSettlement pins the wallet's choice before generation.
func (s *Store) ConfirmSettlement(ctx context.Context, id, book string) error {
	if strings.TrimSpace(book) == "" {
		return ErrSettlementConflict
	}
	return s.transition(ctx, id, "held", book, `UPDATE settlements SET state = 'held', book = ?, updated_at = `+s.settlementClock()+`
		WHERE request_id = ? AND state = 'preparing'`, book, id)
}

// CancelSettlement is an explicit pre-provider cancellation, never crash recovery.
func (s *Store) CancelSettlement(ctx context.Context, id string) error {
	now := time.Now().Unix()
	return s.transition(ctx, id, "release", "", `UPDATE settlements SET state = 'release', updated_at = ?, next_due = ?
		WHERE request_id = ? AND state IN ('preparing','held')`, now, now, id)
}

// CancelPostpaid closes a definitive rejection locally. There are no funds to release.
func (s *Store) CancelPostpaid(ctx context.Context, id string) error {
	return s.transition(ctx, id, "cancelled", "", `UPDATE settlements SET state = 'cancelled', updated_at = ?
		WHERE request_id = ? AND state = 'admitted'`, time.Now().Unix(), id)
}

// ReviewSettlement preserves the binding and original body when usage is unknown.
func (s *Store) ReviewSettlement(ctx context.Context, id string) error {
	return s.transition(ctx, id, "review", "", `UPDATE settlements SET state = 'review', updated_at = ?
		WHERE request_id = ? AND state IN ('held','admitted')`, time.Now().Unix(), id)
}

// FinishSettlement acknowledges only the operation actually delivered.
func (s *Store) FinishSettlement(ctx context.Context, id, operation string) error {
	var target string
	switch operation {
	case "commit":
		target = "committed"
	case "release":
		target = "released"
	default:
		return ErrSettlementConflict
	}
	return s.transition(ctx, id, target, "", `UPDATE settlements SET state = ?, updated_at = ?
		WHERE request_id = ? AND state = ?`, target, time.Now().Unix(), id, operation)
}

// DeferSettlement durably moves a failed delivery behind other due work. A
// slower worker cannot shorten another worker's backoff or reopen an ack.
func (s *Store) DeferSettlement(ctx context.Context, id string, until int64) error {
	ctx, cancel := s.bound(ctx)
	defer cancel()
	res, err := s.DB.ExecContext(ctx, s.q(`UPDATE settlements SET next_due = CASE WHEN next_due < ? THEN ? ELSE next_due END
		WHERE request_id = ? AND state IN ('commit','release')`), until, until, id)
	return settlementChanged(res, err)
}

func settlementChanged(res sql.Result, err error) error {
	if err != nil {
		return err
	}
	n, err := res.RowsAffected()
	if err == nil && n != 1 {
		return ErrSettlementConflict
	}
	return err
}

// RecoverStaleSettlements measures inactivity against the database clock.
func (s *Store) RecoverStaleSettlements(ctx context.Context, destination string, age time.Duration) error {
	ctx, cancel := s.bound(ctx)
	defer cancel()
	var now int64
	if err := s.DB.QueryRowContext(ctx, `SELECT `+s.settlementClock()).Scan(&now); err != nil {
		return err
	}
	return s.RecoverSettlements(ctx, destination, now-int64(age/time.Second))
}

// RecoverSettlements only releases unconfirmed intents. Lock short batches in
// indexed age order, each chosen once (MATERIALIZED, as in ClaimOutbox). Skip
// busy Postgres rows until the next recovery pass.
func (s *Store) RecoverSettlements(ctx context.Context, destination string, before int64) error {
	ctx, cancel := s.bound(ctx)
	defer cancel()
	const batch = 256
	lock := ""
	if s.Dialect == "postgres" {
		lock = " FOR UPDATE SKIP LOCKED"
	}
	q := s.q(`WITH stale AS MATERIALIZED (
			SELECT request_id FROM settlements WHERE destination = ? AND state IN ('preparing','held','admitted') AND updated_at < ?
			ORDER BY updated_at, request_id LIMIT ?` + lock + `)
		UPDATE settlements SET state = CASE WHEN state = 'preparing' THEN 'release' ELSE 'review' END,
		updated_at = ?, next_due = ? WHERE request_id IN (SELECT request_id FROM stale)
		AND state IN ('preparing','held','admitted') AND updated_at < ?`)
	for {
		now := time.Now().Unix()
		res, err := s.DB.ExecContext(ctx, q, s.replan(destination, before, batch, now, now, before)...)
		if err != nil {
			return err
		}
		if n, err := res.RowsAffected(); err != nil || n < batch {
			return err
		}
	}
}

// PendingSettlements returns due wallet operations, oldest due first. New
// arrivals have real due times so they cannot starve a previously deferred row.
func (s *Store) PendingSettlements(ctx context.Context, destination string, limit int) ([]PendingSettlement, error) {
	return s.settlements(ctx, destination, limit, `state IN ('commit','release') AND next_due <= ? ORDER BY next_due, request_id`, time.Now().Unix())
}

// ReviewSettlements pages manual reconciliation by request id (after="" for
// the first page). These rows never enter the delivery queue.
func (s *Store) ReviewSettlements(ctx context.Context, destination, after string, limit int) ([]PendingSettlement, error) {
	return s.settlements(ctx, destination, limit, `state = 'review' AND request_id > ? ORDER BY request_id`, after)
}

func (s *Store) settlements(ctx context.Context, destination string, limit int, filter string, arg any) ([]PendingSettlement, error) {
	if limit <= 0 {
		return nil, nil
	}
	ctx, cancel := s.bound(ctx)
	defer cancel()
	rows, err := s.DB.QueryContext(ctx, s.q(`SELECT request_id, destination, state, book, payload FROM settlements
		WHERE destination = ? AND `+filter+` LIMIT ?`), destination, arg, limit)
	if err != nil {
		return nil, err
	}
	defer rows.Close()
	var out []PendingSettlement
	for rows.Next() {
		var p PendingSettlement
		if err := rows.Scan(&p.ID, &p.Destination, &p.State, &p.Book, (*[]byte)(&p.Payload)); err != nil {
			return nil, err
		}
		out = append(out, p)
	}
	return out, rows.Err()
}

// RecordPricing runs after Apply. A first write must belong to this transaction:
// adding a price to a previously unpriced row would change an exported page.
// Return the error to the ledger callback to roll back all writes together.
func (t *Tx) RecordPricing(id string, pricing json.RawMessage, operation string, payload json.RawMessage) error {
	if id == "" || !jsonObject(pricing) {
		return ErrSettlementConflict
	}
	var body struct {
		SettlementIdentity
		Book string
	}
	switch operation {
	case "":
		if len(payload) != 0 {
			return ErrSettlementConflict
		}
	case "commit", "review", "cancel":
		if !jsonObject(payload) || json.Unmarshal(payload, &body) != nil || body.ID != id ||
			operation == "cancel" && body.Book != "" {
			return ErrSettlementConflict
		}
	default:
		return ErrSettlementConflict
	}
	var old sql.NullString
	var estimated string
	err := t.tx.QueryRowContext(t.ctx, t.s.q(`SELECT pricing, estimated_parts FROM ledger WHERE request_id = ?`+t.s.forUpdate()), id).Scan(&old, &estimated)
	if err != nil && !errors.Is(err, sql.ErrNoRows) {
		return err
	}
	if err != nil || operation == "commit" && estimated != "" {
		return ErrSettlementConflict
	}
	if old.Valid {
		if old.String != string(pricing) {
			return ErrSettlementConflict
		}
		return t.matchSettlement(id, pricedState(operation), "", payload)
	}
	if !slices.Contains(t.inserted, id) {
		return ErrSettlementConflict
	}
	if operation == "" {
		if err := t.matchSettlement(id, "", "", nil); err != nil {
			return err
		}
	} else if body.Book == "" {
		if err := t.recordPostpaid(body.SettlementIdentity, operation, pricing, payload); err != nil {
			return err
		}
	} else {
		now := time.Now().Unix()
		if err := settlementChanged(t.tx.ExecContext(t.ctx, t.s.q(`UPDATE settlements SET state = ?, payload = ?, updated_at = ?, next_due = ?
			WHERE request_id = ? AND state = 'held' AND book = ?`), operation, string(payload), now, now, id, body.Book)); err != nil {
			return err
		}
	}
	return settlementChanged(t.tx.ExecContext(t.ctx, t.s.q(`UPDATE ledger SET pricing = ? WHERE request_id = ? AND pricing IS NULL`), string(pricing), id))
}

// pricedState is the state a priced call is left in. A cancelled one is closed: it keeps its usage, for
// the record, and is never delivered.
func pricedState(operation string) string {
	if operation == "cancel" {
		return "cancelled"
	}
	return operation
}

// Bind the actual payload to the exact identity/version persisted before dispatch,
// the immutable price snapshot and the five disjoint counters in this ledger row.
// A late observation cannot reopen a cancelled or recovered operation.
func (t *Tx) recordPostpaid(p SettlementIdentity, op string, pricing, payload json.RawMessage) error {
	var snapshot struct {
		Version                            string `json:"pricing_version"`
		Account, Policy, Review, Cancelled string
		Amounts                            json.RawMessage
	}
	var actual struct {
		Amounts, Book json.RawMessage
		Tokens        map[string]*int64
	}
	if json.Unmarshal(pricing, &snapshot) != nil || json.Unmarshal(payload, &actual) != nil ||
		snapshot.Policy != "postpaid" || snapshot.Account != p.Account || snapshot.Version != p.Version ||
		(op == "review") != (snapshot.Review != "") || (op == "cancel") != (snapshot.Cancelled != "") || actual.Book != nil ||
		!jsonObject(actual.Amounts) || !bytes.Equal(snapshot.Amounts, actual.Amounts) || len(actual.Tokens) != 5 {
		return ErrSettlementConflict
	}
	for _, key := range []string{"input", "cache_read", "cache_write", "output", "reasoning"} {
		if n := actual.Tokens[key]; n == nil || *n < 0 {
			return ErrSettlementConflict
		}
	}
	binding, err := json.Marshal(p)
	if err != nil {
		return err
	}
	now := time.Now().Unix()
	return settlementChanged(t.tx.ExecContext(t.ctx, t.s.q(`UPDATE settlements SET state = ?, payload = ?, updated_at = ?, next_due = ?
		WHERE request_id = ? AND state = 'admitted' AND payload = ? AND EXISTS (
			SELECT 1 FROM ledger WHERE request_id = ? AND user_id = ? AND route = ?
			AND input_tokens = ? AND cache_read = ? AND cache_write = ? AND output_tokens = ? AND reasoning_tokens = ?
			AND (? <> 'commit' OR stream_end IN ('','clean'))
		)`), pricedState(op), string(payload), now, now, p.ID, string(binding), p.ID, p.User, p.Model,
		actual.Tokens["input"], actual.Tokens["cache_read"], actual.Tokens["cache_write"], actual.Tokens["output"], actual.Tokens["reasoning"], op))
}

// Standalone pricing must not bypass an external settlement. Replays compare the exact
// bytes, including after acknowledgement, without re-enqueueing anything.
func (t *Tx) matchSettlement(id, operation, destination string, payload json.RawMessage) error {
	var state, dest, stored string
	err := t.tx.QueryRowContext(t.ctx, t.s.q(`SELECT state, destination, payload FROM settlements WHERE request_id = ?`+t.s.forUpdate()), id).Scan(&state, &dest, &stored)
	if errors.Is(err, sql.ErrNoRows) {
		if operation == "" {
			return nil
		}
		return ErrSettlementConflict
	}
	if err != nil {
		return err
	}
	if (state == operation || operation == "commit" && state == "committed") && (destination == "" || destination == dest) && string(payload) == stored {
		return nil
	}
	return ErrSettlementConflict
}
