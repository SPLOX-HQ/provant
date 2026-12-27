package store

import (
	"context"
	"database/sql"
	"errors"
	"sort"
	"strings"

	"github.com/jackc/pgx/v5"
)

// The webhook outbox: every webhook event is a row, inserted in the transaction of the charge that
// produced it, delivered at least once by workers that lease rows, and deleted when a receiver
// answered 2xx. Times are unix milliseconds.

// OutboxEvent is one webhook event of the outbox.
type OutboxEvent struct {
	// ID is the delivery id: the body's id and X-Provant-Delivery on every attempt.
	ID string `json:"id"`
	// Group is shared by the events of one charge: they are delivered one after another, in order.
	Group string `json:"group"`
	Event string `json:"event"`
	// Body is the JSON body sent (and signed) on every attempt.
	Body  string `json:"body"`
	State string `json:"state"` // pending | dead
	// SinceMs is when the event became pending: inserted, or made pending again by an admin.
	SinceMs   int64  `json:"since_ms"`
	NextMs    int64  `json:"next_ms"`
	Attempts  int    `json:"attempts"`
	LastError string `json:"last_error"`
	seq       int64
}

type execer interface {
	ExecContext(ctx context.Context, query string, args ...any) (sql.Result, error)
}

func (s *Store) addOutbox(ctx context.Context, x execer, evs []OutboxEvent) error {
	for len(evs) > 0 {
		n := min(len(evs), 500)
		var b strings.Builder
		b.WriteString(`INSERT INTO webhook_outbox (id, grp, event, body, since_ms, next_ms) VALUES `)
		args := make([]any, 0, 6*n)
		for i, e := range evs[:n] {
			if i > 0 {
				b.WriteString(",")
			}
			b.WriteString("(?,?,?,?,?,?)")
			args = append(args, e.ID, e.Group, e.Event, e.Body, e.SinceMs, e.NextMs)
		}
		if _, err := x.ExecContext(ctx, s.q(b.String()), args...); err != nil {
			return err
		}
		evs = evs[n:]
	}
	return nil
}

// AddOutbox inserts webhook events in the transaction: they exist exactly when it commits (the
// events of a charge, beside its ledger row and webhook marks).
func (t *Tx) AddOutbox(evs []OutboxEvent) error {
	return t.s.addOutbox(t.ctx, t.tx, evs)
}

// AddOutbox inserts webhook events that belong to no charge (a refusal's) on their own.
func (s *Store) AddOutbox(ctx context.Context, evs []OutboxEvent) error {
	ctx, cancel := s.bound(ctx)
	defer cancel()
	return s.addOutbox(ctx, s.DB, evs)
}

// ClaimOutbox leases up to n pending events that are due at nowMs to owner until leaseMs, oldest
// first. An event leased by another owner is skipped until its lease runs out, and so is an event
// with an earlier pending event of its group (the events of a charge go out in order); on
// Postgres the rows are taken FOR UPDATE SKIP LOCKED, so replicas claiming at once take different
// rows. It may answer fewer than n while more are due: the next claim takes those.
//
// It looks at the first 4n due events, and at more only when all of those wait for an earlier one of
// their group. Databases plan by statistics, and those know an outbox that a burst just filled as an
// empty one, so the statement leaves them no slow plan: MATERIALIZED chooses the events once (a
// subquery may run again for each row of the outbox, each time with the next n), and OFFSET 0 looks an
// earlier event up by its group, not by a join.
func (s *Store) ClaimOutbox(ctx context.Context, owner string, nowMs, leaseMs int64, n int) ([]OutboxEvent, error) {
	lock := ""
	if s.Dialect == "postgres" {
		lock = " FOR UPDATE SKIP LOCKED"
	}
	for after, window := int64(0), 4*n; ; window *= 4 {
		// A read first: an idle outbox costs no write.
		var due int
		var last int64
		if err := s.DB.QueryRowContext(ctx, s.q(`SELECT COUNT(*), COALESCE(MAX(seq), 0) FROM (SELECT seq FROM webhook_outbox
			WHERE seq > ? AND state = 'pending' AND next_ms <= ? AND lease_ms <= ? ORDER BY seq LIMIT ?) d`),
			s.replan(after, nowMs, nowMs, window)...).Scan(&due, &last); err != nil || due == 0 {
			return nil, err
		}
		rows, err := s.DB.QueryContext(ctx, s.q(`WITH due AS MATERIALIZED (SELECT seq FROM webhook_outbox o
				WHERE seq > ? AND seq <= ? AND state = 'pending' AND next_ms <= ? AND lease_ms <= ?
				AND NOT EXISTS (SELECT 1 FROM webhook_outbox e WHERE e.grp = o.grp AND e.seq < o.seq AND e.state = 'pending' LIMIT 1 OFFSET 0)
				ORDER BY seq LIMIT ?`+lock+`)
			UPDATE webhook_outbox SET lease_owner = ?, lease_ms = ? WHERE seq IN (SELECT seq FROM due)
			RETURNING seq, id, grp, event, body, state, since_ms, next_ms, attempts, last_error`),
			s.replan(after, last, nowMs, nowMs, n, owner, leaseMs)...)
		if err != nil {
			return nil, err
		}
		evs, err := scanOutbox(rows)
		if err != nil || len(evs) > 0 || due < window {
			sort.Slice(evs, func(i, j int) bool { return evs[i].seq < evs[j].seq })
			return evs, err
		}
		after = last
	}
}

// replan makes Postgres plan a statement for the table as it is. It keeps the plan of a prepared
// statement, and one made for an empty table reads the whole of a full one for a single row.
func (s *Store) replan(args ...any) []any {
	if s.Dialect != "postgres" {
		return args
	}
	return append([]any{pgx.QueryExecModeCacheDescribe}, args...)
}

func scanOutbox(rows *sql.Rows) ([]OutboxEvent, error) {
	defer rows.Close()
	var out []OutboxEvent
	for rows.Next() {
		var e OutboxEvent
		if err := rows.Scan(&e.seq, &e.ID, &e.Group, &e.Event, &e.Body, &e.State, &e.SinceMs, &e.NextMs, &e.Attempts, &e.LastError); err != nil {
			return nil, err
		}
		out = append(out, e)
	}
	return out, rows.Err()
}

// OutboxDelivered removes delivered events.
func (s *Store) OutboxDelivered(ctx context.Context, ids ...string) error {
	for len(ids) > 0 {
		n := min(len(ids), 500)
		q := `DELETE FROM webhook_outbox WHERE id IN (?` + strings.Repeat(",?", n-1) + `)`
		args := make([]any, n)
		for i, id := range ids[:n] {
			args[i] = id
		}
		if _, err := s.DB.ExecContext(ctx, s.q(q), s.replan(args...)...); err != nil {
			return err
		}
		ids = ids[n:]
	}
	return nil
}

// OutboxFailed records a failed attempt of an event owner holds: the next attempt is at nextMs, or
// the event is dead. An event whose lease passed to another owner is left to that owner.
func (s *Store) OutboxFailed(ctx context.Context, id, owner string, nextMs int64, dead bool, reason string) error {
	state := "pending"
	if dead {
		state = "dead"
	}
	_, err := s.DB.ExecContext(ctx, s.q(`UPDATE webhook_outbox SET state = ?, next_ms = ?, attempts = attempts + 1,
		lease_owner = '', lease_ms = 0, last_error = ? WHERE id = ? AND lease_owner = ?`), s.replan(state, nextMs, reason, id, owner)...)
	return err
}

// OutboxStats are the pending events, the since_ms of the oldest pending one (0: none) and the
// dead events.
func (s *Store) OutboxStats(ctx context.Context) (pending, oldestMs, dead int64, err error) {
	if err = s.DB.QueryRowContext(ctx, `SELECT COUNT(*), COALESCE(MIN(since_ms), 0) FROM webhook_outbox WHERE state = 'pending'`).
		Scan(&pending, &oldestMs); err != nil {
		return
	}
	err = s.DB.QueryRowContext(ctx, `SELECT COUNT(*) FROM webhook_outbox WHERE state = 'dead'`).Scan(&dead)
	return
}

// OutboxDead lists up to limit dead events, oldest first.
func (s *Store) OutboxDead(ctx context.Context, limit int) ([]OutboxEvent, error) {
	rows, err := s.DB.QueryContext(ctx, s.q(`SELECT seq, id, grp, event, body, state, since_ms, next_ms, attempts, last_error
		FROM webhook_outbox WHERE state = 'dead' ORDER BY seq LIMIT ?`), limit)
	if err != nil {
		return nil, err
	}
	return scanOutbox(rows)
}

// OutboxGet reads one event (nil: none with this id).
func (s *Store) OutboxGet(ctx context.Context, id string) (*OutboxEvent, error) {
	rows, err := s.DB.QueryContext(ctx, s.q(`SELECT seq, id, grp, event, body, state, since_ms, next_ms, attempts, last_error
		FROM webhook_outbox WHERE id = ?`), id)
	if err != nil {
		return nil, err
	}
	evs, err := scanOutbox(rows)
	if err != nil || len(evs) == 0 {
		return nil, err
	}
	return &evs[0], nil
}

// ErrNotDead is RetryOutbox's answer for an id that is not a dead event.
var ErrNotDead = errors.New("no dead webhook event with this id")

// RetryOutbox makes a dead event pending again, due at nowMs, with the same id (delivery id) and
// body; its age (for PROVANT_WEBHOOK_MAX_AGE_H) and its backoff start again.
func (s *Store) RetryOutbox(ctx context.Context, id string, nowMs int64) error {
	r, err := s.DB.ExecContext(ctx, s.q(`UPDATE webhook_outbox SET state = 'pending', since_ms = ?, next_ms = ?,
		attempts = 0, lease_owner = '', lease_ms = 0 WHERE id = ? AND state = 'dead'`), nowMs, nowMs, id)
	if err != nil {
		return err
	}
	if n, _ := r.RowsAffected(); n == 0 {
		return ErrNotDead
	}
	return nil
}
