// Package store keeps the ledger, the window counters, balances, marks and the admin-managed
// billing rows in Postgres or SQLite (same schema, embedded migrations). It does no money math:
// every value it writes is a row the core's ledger_step returned, stored as the exact
// numerator/denominator the core gave.
package store

import (
	"context"
	"crypto/sha256"
	"database/sql"
	"embed"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"io/fs"
	"log/slog"
	"slices"
	"sort"
	"strconv"
	"strings"
	"sync/atomic"
	"time"

	"github.com/jackc/pgx/v5"
	_ "github.com/jackc/pgx/v5/stdlib"
	_ "modernc.org/sqlite"

	"github.com/SPLOX-HQ/provant/internal/core"
	"github.com/SPLOX-HQ/provant/internal/envint"
	"github.com/SPLOX-HQ/provant/internal/metrics"
)

//go:embed migrations
var migrations embed.FS

// Store is one database.
type Store struct {
	DB      *sql.DB
	Dialect string // "postgres" | "sqlite"
	url     string
	// CallTimeout bounds each call a request makes (bound): PROVANT_DB_TIMEOUT_MS, default 5000.
	// A call past it fails with the context's error, and the request is refused (503
	// store_unavailable): a stalled database never holds a request, nor serves it uncharged.
	CallTimeout time.Duration
}

// callTimeout is PROVANT_DB_TIMEOUT_MS (default 5000) as a duration.
func callTimeout() time.Duration {
	return time.Duration(envint.Get("PROVANT_DB_TIMEOUT_MS", 5000, 1)) * time.Millisecond
}

// bound is ctx with the store's call deadline (CallTimeout), unless ctx ends sooner. Every
// method a request calls takes its context through it; the reports, exports, backups and the
// health listener, which are not on a request's path, run without it.
func (s *Store) bound(ctx context.Context) (context.Context, context.CancelFunc) {
	if s.CallTimeout <= 0 {
		return ctx, func() {}
	}
	if d, ok := ctx.Deadline(); ok && time.Until(d) <= s.CallTimeout {
		return ctx, func() {}
	}
	return context.WithTimeout(ctx, s.CallTimeout)
}

// Open opens a database from a URL: postgres://... or sqlite:<path> (sqlite::memory: for memory).
func Open(url string) (*Store, error) {
	var s *Store
	switch {
	case strings.HasPrefix(url, "postgres://"), strings.HasPrefix(url, "postgresql://"):
		db, err := sql.Open("pgx", url)
		if err != nil {
			return nil, err
		}
		db.SetMaxOpenConns(maxConns())
		db.SetMaxIdleConns(maxConns())
		db.SetConnMaxIdleTime(5 * time.Minute)
		s = &Store{DB: db, Dialect: "postgres", url: url}
	case strings.HasPrefix(url, "sqlite:"):
		path := strings.TrimPrefix(url, "sqlite:")
		// A lock held by another connection is waited for at most the call deadline (a busy wait
		// is not cut by the context).
		busy := min(10000, callTimeout().Milliseconds())
		dsn := "file:" + path + "?_pragma=busy_timeout(" + strconv.FormatInt(busy, 10) +
			")&_pragma=journal_mode(WAL)&_pragma=foreign_keys(1)&_txlock=immediate"
		if path == ":memory:" {
			dsn = "file::memory:?_txlock=immediate"
		}
		db, err := sql.Open("sqlite", dsn)
		if err != nil {
			return nil, err
		}
		db.SetMaxOpenConns(1)
		s = &Store{DB: db, Dialect: "sqlite"}
	default:
		return nil, fmt.Errorf("database url must be postgres://... or sqlite:<path>")
	}
	s.CallTimeout = callTimeout()
	ctx, cancel := context.WithTimeout(context.Background(), 30*time.Second)
	defer cancel()
	var err error
	for i := 0; i < 30; i++ {
		if err = s.DB.PingContext(ctx); err == nil {
			break
		}
		time.Sleep(time.Second)
	}
	if err != nil {
		return nil, err
	}
	return s, s.migrate()
}

// maxConns is the Postgres pool size: PROVANT_DB_MAX_CONNS, default 20. (A larger pool does not
// raise the request rate once Postgres itself is the limit.)
func maxConns() int {
	return envint.Get("PROVANT_DB_MAX_CONNS", 20, 1)
}

// Ping checks the database answers (readiness).
func (s *Store) Ping(ctx context.Context) error {
	ctx, cancel := s.bound(ctx)
	defer cancel()
	var one int
	return s.DB.QueryRowContext(ctx, `SELECT 1`).Scan(&one)
}

// Close closes the database.
func (s *Store) Close() error { return s.DB.Close() }

// Migrations are the files migrations/<dialect>/NNN_name.sql, applied in order of NNN. Each
// applied one is a row of schema_version (version NNN, its file name, its sha256, when). They are
// applied at start in one transaction that holds the migration lock: on Postgres a transaction
// advisory lock (so replicas starting at once apply each migration exactly once and the others
// wait, then find nothing to do), on SQLite a write transaction (BEGIN IMMEDIATE: one writer).

// Migration is one embedded migration file.
type Migration struct {
	Version int
	Name    string
	SQL     string
	Sum     string // sha256 of the file
}

// Migrations lists the embedded migrations of a dialect in order.
func Migrations(dialect string) ([]Migration, error) {
	dir := "migrations/" + dialect
	ents, err := fs.ReadDir(migrations, dir)
	if err != nil {
		return nil, err
	}
	var out []Migration
	for _, e := range ents {
		var v int
		if _, err := fmt.Sscanf(e.Name(), "%03d_", &v); err != nil || !strings.HasSuffix(e.Name(), ".sql") {
			return nil, fmt.Errorf("migration file %s: want NNN_name.sql", e.Name())
		}
		b, _ := migrations.ReadFile(dir + "/" + e.Name())
		h := sha256.Sum256(b)
		out = append(out, Migration{Version: v, Name: e.Name(), SQL: string(b), Sum: hex.EncodeToString(h[:])})
	}
	sort.Slice(out, func(i, j int) bool { return out[i].Version < out[j].Version })
	for i := 1; i < len(out); i++ {
		if out[i].Version == out[i-1].Version {
			return nil, fmt.Errorf("two migrations numbered %03d", out[i].Version)
		}
	}
	return out, nil
}

// migrationLock is the Postgres advisory lock key of the migration run.
const migrationLock = 7461001

// Applied is one row of schema_version.
type Applied struct {
	Version   int    `json:"version"`
	Name      string `json:"name"`
	Sum       string `json:"sha256"`
	AppliedAt int64  `json:"applied_at"`
}

// SchemaVersion lists the applied migrations.
func (s *Store) SchemaVersion(ctx context.Context) ([]Applied, error) {
	rows, err := s.DB.QueryContext(ctx, `SELECT version, name, sha256, applied_at FROM schema_version ORDER BY version`)
	if err != nil {
		return nil, err
	}
	defer rows.Close()
	var out []Applied
	for rows.Next() {
		var a Applied
		if err := rows.Scan(&a.Version, &a.Name, &a.Sum, &a.AppliedAt); err != nil {
			return nil, err
		}
		out = append(out, a)
	}
	return out, rows.Err()
}

// MigrateLog, when set, is told each migration applied (cmd/provant logs it).
var MigrateLog func(m Migration, took time.Duration)

func (s *Store) migrate() error {
	ms, err := Migrations(s.Dialect)
	if err != nil {
		return err
	}
	ctx := context.Background()
	tx, err := s.DB.BeginTx(ctx, nil) // SQLite: BEGIN IMMEDIATE (_txlock=immediate)
	if err != nil {
		return err
	}
	defer tx.Rollback()
	if s.Dialect == "postgres" {
		if _, err := tx.Exec(`SELECT pg_advisory_xact_lock($1)`, migrationLock); err != nil {
			return err
		}
	}
	if _, err := tx.Exec(`CREATE TABLE IF NOT EXISTS schema_version (version INTEGER PRIMARY KEY, name TEXT NOT NULL, sha256 TEXT NOT NULL, applied_at BIGINT NOT NULL)`); err != nil {
		return err
	}
	done := map[int]string{}
	rows, err := tx.Query(`SELECT version, sha256 FROM schema_version`)
	if err != nil {
		return err
	}
	for rows.Next() {
		var v int
		var sum string
		if err := rows.Scan(&v, &sum); err != nil {
			rows.Close()
			return err
		}
		done[v] = sum
	}
	rows.Close()
	now := time.Now().Unix()
	for _, m := range ms {
		if sum, ok := done[m.Version]; ok {
			if sum != m.Sum {
				return fmt.Errorf("migration %s was applied with another content (sha256 %s, embedded %s)", m.Name, sum, m.Sum)
			}
			continue
		}
		t0 := time.Now()
		for _, stmt := range strings.Split(m.SQL, ";") {
			if strings.TrimSpace(stripComments(stmt)) == "" {
				continue
			}
			if _, err := tx.Exec(stmt); err != nil {
				return fmt.Errorf("migration %s: %w", m.Name, err)
			}
		}
		if MigrateLog != nil {
			MigrateLog(m, time.Since(t0))
		}
		if _, err := tx.Exec(s.q(`INSERT INTO schema_version (version, name, sha256, applied_at) VALUES (?, ?, ?, ?)`),
			m.Version, m.Name, m.Sum, now); err != nil {
			return err
		}
	}
	return tx.Commit()
}

func stripComments(stmt string) string {
	var b strings.Builder
	for _, l := range strings.Split(stmt, "\n") {
		if !strings.HasPrefix(strings.TrimSpace(l), "--") {
			b.WriteString(l)
			b.WriteString("\n")
		}
	}
	return b.String()
}

// q rewrites ? placeholders as $n for Postgres.
func (s *Store) q(query string) string {
	if s.Dialect != "postgres" {
		return query
	}
	var b strings.Builder
	n := 0
	for _, c := range query {
		if c == '?' {
			n++
			fmt.Fprintf(&b, "$%d", n)
		} else {
			b.WriteRune(c)
		}
	}
	return b.String()
}

func (s *Store) forUpdate() string {
	if s.Dialect == "postgres" {
		return " FOR UPDATE"
	}
	return ""
}

// numText reads a stored numerator or denominator (Postgres NUMERIC may print a scale).
func numText(v string) json.Number {
	if i := strings.IndexByte(v, '.'); i >= 0 && strings.Trim(v[i+1:], "0") == "" {
		v = v[:i]
	}
	return json.Number(v)
}

func ratText(num, den string) core.Rat { return core.Rat{Num: numText(num), Den: numText(den)} }

func jsonText(v any) string {
	b, _ := json.Marshal(v)
	return string(b)
}

func rawOr(b json.RawMessage, def string) string {
	if len(b) == 0 {
		return def
	}
	return string(b)
}

// ---------------------------------------------------------------- the core's ledger rows

// Window is a window key of a charge record (the core's WindowRef).
type Window struct {
	Scope    string `json:"scope"`
	Owner    string `json:"owner"`
	Limit    string `json:"limit"`
	Start    int64  `json:"start"`
	ResetsAt int64  `json:"resets_at"`
}

// Owner is a balance owner as the core names it.
type Owner struct {
	Scope string `json:"scope"`
	ID    string `json:"id"`
}

// Key is the balances key of an owner ("user:x" / "account:y").
func (o Owner) Key() string { return o.Scope + ":" + o.ID }

// OwnerOf reads a balances key back.
func OwnerOf(key string) (Owner, bool) {
	sc, id, ok := strings.Cut(key, ":")
	if !ok || id == "" || (sc != "user" && sc != "account") {
		return Owner{}, false
	}
	return Owner{sc, id}, true
}

// Tokens is the metered token usage.
type Tokens struct {
	Input      int64 `json:"input"`
	CacheRead  int64 `json:"cache_read"`
	CacheWrite int64 `json:"cache_write"`
	Output     int64 `json:"output"`
	Reasoning  int64 `json:"reasoning"`
}

// Record is the core's charge record ({"charged": ...}), field for field.
type Record struct {
	RequestID  string  `json:"request_id"`
	User       string  `json:"user"`
	Plan       string  `json:"plan"`
	Account    *string `json:"account"`
	Route      string  `json:"route"`
	Deployment string  `json:"deployment"`
	Model      string  `json:"model"`
	Metered    struct {
		Tokens       Tokens          `json:"tokens"`
		Images       int64           `json:"images"`
		AudioSeconds core.Rat        `json:"audio_seconds"`
		ToolCalls    json.RawMessage `json:"tool_calls"`
	} `json:"metered"`
	Cost       core.Rat        `json:"cost"`
	CostTier   *int64          `json:"cost_tier"`
	Charge     core.Rat        `json:"charge"`
	Unit       json.RawMessage `json:"unit"`
	Source     json.RawMessage `json:"source"`
	ChargeTier *int64          `json:"charge_tier"`
	Windows    []Window        `json:"windows"`
	Balance    *struct {
		Scope string `json:"scope"`
		Owner string `json:"owner"`
	} `json:"balance"`
	Labels [][2]string `json:"labels"`
	// EstimatedParts are the parts of the charge the core estimated because the provider did not
	// report them ("input", "output"); absent when the provider's counts were used.
	EstimatedParts []string `json:"estimated_parts"`
}

// BalanceOwner is the owner the record's charge is taken from, or nil.
func (r *Record) BalanceOwner() *Owner {
	if r.Balance == nil {
		return nil
	}
	return &Owner{r.Balance.Scope, r.Balance.Owner}
}

// Counter is one window counter row as the core reads and writes it.
type Counter struct {
	Window Window   `json:"window"`
	Spent  core.Rat `json:"spent"`
}

// BalanceRow is one balance row as the core reads and writes it.
type BalanceRow struct {
	Owner  Owner    `json:"owner"`
	Amount core.Rat `json:"amount"`
}

// Op is one applied balance operation (top-up or adjustment).
type Op struct {
	OpID   string   `json:"op_id"`
	Owner  Owner    `json:"owner"`
	Amount core.Rat `json:"amount"`
}

// Mark says a webhook of a kind (warning | reached) was sent for a window.
type Mark struct {
	Kind  string `json:"kind"`
	Scope string `json:"scope"`
	Owner string `json:"owner"`
	Limit string `json:"limit"`
	Start int64  `json:"start"`
}

// RecordRow is a ledger row as the core reads it.
type RecordRow struct {
	Record json.RawMessage `json:"record"`
	Time   int64           `json:"time"`
}

// Slice is the part of the ledger state one event reads (the core's <ledger>).
type Slice struct {
	Records  []RecordRow  `json:"records"`
	Counters []Counter    `json:"counters"`
	Balances []BalanceRow `json:"balances"`
	Ops      []Op         `json:"ops"`
	Marks    []Mark       `json:"marks"`
}

// EmptySlice has no rows.
func EmptySlice() *Slice {
	return &Slice{Records: []RecordRow{}, Counters: []Counter{}, Balances: []BalanceRow{}, Ops: []Op{}, Marks: []Mark{}}
}

// Write is one row ledger_step returned: exactly one member is set.
type Write struct {
	InsertRecord  *RecordRow  `json:"insert_record,omitempty"`
	UpsertCounter *Counter    `json:"upsert_counter,omitempty"`
	UpsertBalance *BalanceRow `json:"upsert_balance,omitempty"`
	InsertOp      *Op         `json:"insert_op,omitempty"`
	InsertMark    *Mark       `json:"insert_mark,omitempty"`
}

// ---------------------------------------------------------------- the ledger transaction

// Tx is one ledger transaction: the rows of its keys are locked from Begin to the end.
type Tx struct {
	s   *Store
	tx  *sql.Tx
	ctx context.Context
	// Only these rows can gain pricing. Never enrich a previously exported row.
	inserted []string
	// KeyID is the virtual key the charge recorded by Apply was made through ("" for an app key).
	KeyID string
	// ClientRequestID is the client's X-Request-Id of the charge recorded by Apply ("" when none),
	// kept on its ledger row; the row's key is the gateway's own request id.
	ClientRequestID string
	// StreamEnd is why the streamed answer recorded by Apply ended ("clean", "cut", "too_large";
	// "" for an answer that was not streamed), kept on its ledger row.
	StreamEnd string
}

// InLedger runs fn in one transaction that holds the keys. On Postgres every key is locked first
// with a transaction advisory lock, in sorted order (this covers rows that do not exist yet; two
// replicas charging the same user serialize here), and the rows read are then locked with
// SELECT ... FOR UPDATE. On SQLite the transaction is BEGIN IMMEDIATE (one writer at a time).
// A deadlock or serialization failure retries the whole transaction.
func (s *Store) InLedger(ctx context.Context, keys []string, fn func(*Tx) error) error {
	ctx, cancel := s.bound(ctx)
	defer cancel()
	ks := append([]string{}, keys...)
	sort.Strings(ks)
	event := "charge"
	for _, k := range ks {
		if strings.HasPrefix(k, "op:") {
			event = "balance_op"
		}
	}
	t0 := time.Now()
	var err error
	for attempt := 0; attempt < 5; attempt++ {
		if err = s.ledgerOnce(ctx, ks, fn); err == nil || !retryable(err) {
			break
		}
		metrics.LedgerConflicts.Inc()
		time.Sleep(time.Duration(attempt+1) * 20 * time.Millisecond)
	}
	result := "ok"
	if err != nil {
		result = "error"
	}
	metrics.Since(metrics.LedgerTx.WithLabelValues(event, result), t0)
	return err
}

func retryable(err error) bool {
	m := err.Error()
	return strings.Contains(m, "40001") || strings.Contains(m, "40P01") || strings.Contains(m, "SQLITE_BUSY")
}

func (s *Store) ledgerOnce(ctx context.Context, keys []string, fn func(*Tx) error) error {
	tx, err := s.DB.BeginTx(ctx, nil)
	if err != nil {
		return err
	}
	defer tx.Rollback()
	if s.Dialect == "postgres" {
		prev := ""
		for _, k := range keys {
			if k == prev {
				continue
			}
			prev = k
			if _, err := tx.ExecContext(ctx, `SELECT pg_advisory_xact_lock(hashtextextended($1, 0))`, k); err != nil {
				return err
			}
		}
	}
	if err := fn(&Tx{s: s, tx: tx, ctx: ctx}); err != nil {
		return err
	}
	return tx.Commit()
}

// BatchEvent is one event of a ledger batch: the keys it locks and what it does in the
// transaction. Fn may run more than once (the batch is run again after a conflict, or without an
// event that failed); each run starts from the database as the batch's earlier events left it.
type BatchEvent struct {
	Keys []string
	Fn   func(*Tx) error
	// Record is the request id whose ledger row Fn writes: it tells whether the event committed when
	// the database did not (committed). Its RecordKey is one of Keys.
	Record string
}

// beforeBatchCommit, when set (tests: SetBatchCommitHook), runs before a batch commits; an error
// rolls the batch back as a failed commit would.
var beforeBatchCommit atomic.Pointer[func(n int) error]

// SetBatchCommitHook sets (nil: clears) the hook run before every batch commit. For tests.
func SetBatchCommitHook(f func(n int) error) {
	if f == nil {
		beforeBatchCommit.Store(nil)
		return
	}
	beforeBatchCommit.Store(&f)
}

// LedgerBatch runs several ledger events in one Postgres transaction (group commit): the union of
// their keys is locked first, in sorted order, by one statement (transaction advisory locks, as
// InLedger takes them one by one), then each event's Fn runs in order on the same transaction, so
// an event reads the rows as the earlier events of the batch wrote them (events of one user are
// stepped one after another on the evolving rows), and the batch commits once. It answers one
// error per event, nil for an event that committed. An event whose Fn fails is left out and the
// others run again without it, from a fresh transaction (its writes are rolled back with the
// rest); a deadlock or serialization failure runs the batch again; a failed commit is every
// event's error, unless the event's row turns out to be there.
func (s *Store) LedgerBatch(ctx context.Context, evs []BatchEvent) []error {
	ctx, cancel := s.bound(ctx)
	defer cancel()
	errs := make([]error, len(evs))
	live := make([]int, len(evs))
	for i := range evs {
		live[i] = i
	}
	t0 := time.Now()
	conflicts := 0
	for len(live) > 0 {
		failed, err := s.batchOnce(ctx, evs, live)
		switch {
		case failed >= 0:
			// One event failed: it keeps its error, the rest run again.
			errs[live[failed]] = err
			live = append(live[:failed:failed], live[failed+1:]...)
			continue
		case err != nil && retryable(err) && conflicts < 4:
			conflicts++
			metrics.LedgerConflicts.Inc()
			time.Sleep(time.Duration(conflicts) * 20 * time.Millisecond)
			continue
		case err != nil:
			var there map[string]bool
			if errors.Is(err, errCommit) {
				there = s.committed(evs, live)
			}
			for _, i := range live {
				if !there[evs[i].Record] {
					errs[i] = err
				}
			}
		}
		break
	}
	result := "ok"
	for _, e := range errs {
		if e != nil {
			result = "error"
		}
	}
	metrics.Since(metrics.LedgerTx.WithLabelValues("charge_batch", result), t0)
	metrics.LedgerBatchSize.Observe(float64(len(evs)))
	return errs
}

// batchOnce runs the live events in one transaction. failed is the index in live of the event
// whose Fn failed (-1 when none did); err is that event's error, or the transaction's.
func (s *Store) batchOnce(ctx context.Context, evs []BatchEvent, live []int) (failed int, err error) {
	tx, err := s.DB.BeginTx(ctx, nil)
	if err != nil {
		return -1, err
	}
	defer tx.Rollback()
	var keys []string
	for _, i := range live {
		keys = append(keys, evs[i].Keys...)
	}
	sort.Strings(keys)
	keys = slices.Compact(keys)
	if s.Dialect == "postgres" {
		// One round trip: unnest keeps the array's (sorted) order, the locks are taken in it.
		if _, err := tx.ExecContext(ctx, `SELECT count(pg_advisory_xact_lock(hashtextextended(k, 0)))
			FROM unnest($1::text[]) WITH ORDINALITY AS u(k, n)`, keys); err != nil {
			return -1, err
		}
	}
	t := &Tx{s: s, tx: tx, ctx: ctx}
	for n, i := range live {
		if err := evs[i].Fn(t); err != nil {
			if retryable(err) {
				return -1, err
			}
			return n, err
		}
	}
	if h := beforeBatchCommit.Load(); h != nil {
		if err := (*h)(len(live)); err != nil {
			return -1, err
		}
	}
	if err := tx.Commit(); err != nil {
		return -1, fmt.Errorf("%w: %w", errCommit, err)
	}
	return -1, nil
}

// errCommit marks a COMMIT that was not confirmed: the database may have carried it out.
var errCommit = errors.New("commit not confirmed")

// committed tells which of the live events' rows are in the ledger after a commit that was not
// confirmed. The transaction in doubt holds the lock of each record until it ends, so once the locks
// are taken here the answer is final. nil: the database did not say.
func (s *Store) committed(evs []BatchEvent, live []int) map[string]bool {
	var ids, keys []string
	for _, i := range live {
		if id := evs[i].Record; id != "" {
			ids, keys = append(ids, id), append(keys, RecordKey(id))
		}
	}
	if len(ids) == 0 {
		return nil
	}
	ctx, cancel := s.bound(context.Background())
	defer cancel()
	sort.Strings(keys)
	there := map[string]bool{}
	err := s.ledgerOnce(ctx, keys, func(t *Tx) error {
		for _, id := range ids {
			var n int
			if err := t.tx.QueryRowContext(ctx, s.q(`SELECT count(*) FROM ledger WHERE request_id = ?`), id).Scan(&n); err != nil {
				return err
			}
			there[id] = n > 0
		}
		return nil
	})
	if err != nil {
		return nil
	}
	return there
}

// Lock keys of a charge: the record, each window, the balance.
func RecordKey(id string) string { return "record:" + id }
func WindowKey(w Window) string {
	return fmt.Sprintf("window:%s:%s:%s:%d", w.Scope, w.Owner, w.Limit, w.Start)
}
func BalanceKey(o Owner) string { return "balance:" + o.Key() }
func OpKey(id string) string    { return "op:" + id }

// LoadRecord adds the ledger row of a request id, when there is one.
func (t *Tx) LoadRecord(sl *Slice, id string) error {
	var rec string
	var at int64
	err := t.tx.QueryRowContext(t.ctx, t.s.q(`SELECT record, time FROM ledger WHERE request_id = ?`+t.s.forUpdate()), id).
		Scan(&rec, &at)
	if errors.Is(err, sql.ErrNoRows) {
		return nil
	}
	if err != nil {
		return err
	}
	sl.Records = append(sl.Records, RecordRow{json.RawMessage(rec), at})
	return nil
}

// LoadWindow adds a window's counter and marks, when there are any.
func (t *Tx) LoadWindow(sl *Slice, w Window) error {
	var num, den string
	var resets int64
	err := t.tx.QueryRowContext(t.ctx, t.s.q(`SELECT spent_num, spent_den, resets_at FROM counters
		WHERE scope = ? AND owner = ? AND limit_name = ? AND window_start = ?`+t.s.forUpdate()),
		w.Scope, w.Owner, w.Limit, w.Start).Scan(&num, &den, &resets)
	switch {
	case err == nil:
		ww := w
		ww.ResetsAt = resets
		sl.Counters = append(sl.Counters, Counter{ww, ratText(num, den)})
	case errors.Is(err, sql.ErrNoRows):
	default:
		return err
	}
	rows, err := t.tx.QueryContext(t.ctx, t.s.q(`SELECT event FROM webhook_marks
		WHERE scope = ? AND owner = ? AND limit_name = ? AND window_start = ? ORDER BY event`+t.s.forUpdate()),
		w.Scope, w.Owner, w.Limit, w.Start)
	if err != nil {
		return err
	}
	defer rows.Close()
	for rows.Next() {
		var kind string
		if err := rows.Scan(&kind); err != nil {
			return err
		}
		sl.Marks = append(sl.Marks, Mark{kind, w.Scope, w.Owner, w.Limit, w.Start})
	}
	return rows.Err()
}

// LoadBalance adds an owner's balance row, when there is one.
func (t *Tx) LoadBalance(sl *Slice, o Owner) error {
	var num, den string
	err := t.tx.QueryRowContext(t.ctx, t.s.q(`SELECT amount_num, amount_den FROM balances WHERE owner = ?`+t.s.forUpdate()),
		o.Key()).Scan(&num, &den)
	if errors.Is(err, sql.ErrNoRows) {
		return nil
	}
	if err != nil {
		return err
	}
	sl.Balances = append(sl.Balances, BalanceRow{o, ratText(num, den)})
	return nil
}

// LoadOp adds the applied operation of an op id, when there is one.
func (t *Tx) LoadOp(sl *Slice, id string) error {
	var owner, num, den string
	err := t.tx.QueryRowContext(t.ctx, t.s.q(`SELECT owner, amount_num, amount_den FROM balance_ops WHERE op_id = ?`+t.s.forUpdate()),
		id).Scan(&owner, &num, &den)
	if errors.Is(err, sql.ErrNoRows) {
		return nil
	}
	if err != nil {
		return err
	}
	o, _ := OwnerOf(owner)
	sl.Ops = append(sl.Ops, Op{id, o, ratText(num, den)})
	return nil
}

// LoadKeyRecord adds the key-limit charge record of a request id, when there is one.
func (t *Tx) LoadKeyRecord(sl *Slice, id string) error {
	var rec string
	var at int64
	err := t.tx.QueryRowContext(t.ctx, t.s.q(`SELECT record, time FROM key_ledger WHERE request_id = ?`+t.s.forUpdate()), id).
		Scan(&rec, &at)
	if errors.Is(err, sql.ErrNoRows) {
		return nil
	}
	if err != nil {
		return err
	}
	sl.Records = append(sl.Records, RecordRow{Record: json.RawMessage(rec), Time: at})
	return nil
}

// ApplyKey writes the rows ledger_step returned for the charge of a key's own limits: its record
// goes to key_ledger (the ledger proper holds the user's charge of the same request), its
// counters and marks are the key's windows.
func (t *Tx) ApplyKey(ws []Write, keyID string, now int64) error {
	var plain []Write
	for _, w := range ws {
		if w.InsertRecord == nil {
			plain = append(plain, w)
			continue
		}
		var rec struct {
			RequestID string `json:"request_id"`
		}
		if err := json.Unmarshal(w.InsertRecord.Record, &rec); err != nil {
			return fmt.Errorf("key charge record: %v", err)
		}
		if _, err := t.tx.ExecContext(t.ctx, t.s.q(`INSERT INTO key_ledger (request_id, key_id, time, record) VALUES (?,?,?,?)`),
			rec.RequestID, keyID, w.InsertRecord.Time, string(w.InsertRecord.Record)); err != nil {
			return err
		}
	}
	return t.Apply(plain, false, now)
}

// Apply writes exactly the rows ledger_step returned (absolute values). stream says whether the
// recorded answer was streamed (kept beside the record for the CSV).
func (t *Tx) Apply(ws []Write, stream bool, now int64) error {
	for _, w := range ws {
		var err error
		switch {
		case w.InsertRecord != nil:
			err = t.insertRecord(w.InsertRecord, stream)
		case w.UpsertCounter != nil:
			c := w.UpsertCounter
			_, err = t.tx.ExecContext(t.ctx, t.s.q(`INSERT INTO counters (scope, owner, limit_name, window_start, resets_at,
				spent_num, spent_den) VALUES (?,?,?,?,?,?,?)
				ON CONFLICT (scope, owner, limit_name, window_start)
				DO UPDATE SET spent_num = excluded.spent_num, spent_den = excluded.spent_den, resets_at = excluded.resets_at`),
				c.Window.Scope, c.Window.Owner, c.Window.Limit, c.Window.Start, c.Window.ResetsAt,
				string(c.Spent.Num), string(c.Spent.Den))
		case w.UpsertBalance != nil:
			b := w.UpsertBalance
			_, err = t.tx.ExecContext(t.ctx, t.s.q(`INSERT INTO balances (owner, amount_num, amount_den) VALUES (?,?,?)
				ON CONFLICT (owner) DO UPDATE SET amount_num = excluded.amount_num, amount_den = excluded.amount_den`),
				b.Owner.Key(), string(b.Amount.Num), string(b.Amount.Den))
		case w.InsertOp != nil:
			o := w.InsertOp
			_, err = t.tx.ExecContext(t.ctx, t.s.q(`INSERT INTO balance_ops (op_id, owner, amount_num, amount_den, created_at)
				VALUES (?,?,?,?,?)`), o.OpID, o.Owner.Key(), string(o.Amount.Num), string(o.Amount.Den), now)
		case w.InsertMark != nil:
			m := w.InsertMark
			_, err = t.tx.ExecContext(t.ctx, t.s.q(`INSERT INTO webhook_marks (event, scope, owner, limit_name, window_start)
				VALUES (?,?,?,?,?)`), m.Kind, m.Scope, m.Owner, m.Limit, m.Start)
		default:
			err = fmt.Errorf("ledger write not understood")
		}
		if err != nil {
			return err
		}
	}
	return nil
}

func (t *Tx) insertRecord(row *RecordRow, stream bool) error {
	var rec Record
	d := json.NewDecoder(strings.NewReader(string(row.Record)))
	d.UseNumber()
	if err := d.Decode(&rec); err != nil {
		return fmt.Errorf("charge record: %v", err)
	}
	tk := rec.Metered.Tokens
	var bo any
	if o := rec.BalanceOwner(); o != nil {
		bo = o.Key()
	}
	labels := rec.Labels
	if labels == nil {
		labels = [][2]string{}
	}
	audio := string(rec.Metered.AudioSeconds.Num) + "/" + string(rec.Metered.AudioSeconds.Den)
	var key any
	if t.KeyID != "" {
		key = t.KeyID
	}
	// seq orders the ledger for the billing exporters: on Postgres a sequence (the column's
	// default); on SQLite, with one writer, the next number in this transaction.
	seqCol, seqVal := "", ""
	if t.s.Dialect != "postgres" {
		seqCol, seqVal = ", seq", ", (SELECT COALESCE(MAX(seq), 0) + 1 FROM ledger)"
	}
	_, err := t.tx.ExecContext(t.ctx, t.s.q(`INSERT INTO ledger (request_id, time, user_id, plan, account, route,
		deployment, model, input_tokens, cache_read, cache_write, output_tokens, reasoning_tokens, tokens_total,
		images, audio_seconds, tool_calls, cost_num, cost_den, cost_tier, charge_num, charge_den, unit, source,
		charge_tier, windows, balance_owner, labels, stream, record, key_id, client_request_id, estimated_parts, stream_end`+seqCol+`)
		VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?`+seqVal+`)`),
		rec.RequestID, row.Time, rec.User, rec.Plan, rec.Account, rec.Route, rec.Deployment, rec.Model,
		tk.Input, tk.CacheRead, tk.CacheWrite, tk.Output, tk.Reasoning,
		tk.Input+tk.CacheRead+tk.CacheWrite+tk.Output+tk.Reasoning, // a token count, for the rate limit
		rec.Metered.Images, audio, rawOr(rec.Metered.ToolCalls, "[]"),
		string(rec.Cost.Num), string(rec.Cost.Den), rec.CostTier,
		string(rec.Charge.Num), string(rec.Charge.Den), rawOr(rec.Unit, `"usd"`), rawOr(rec.Source, "null"),
		rec.ChargeTier, jsonText(rec.Windows), bo, jsonText(labels), stream, string(row.Record), key, t.ClientRequestID,
		strings.Join(rec.EstimatedParts, ","), t.StreamEnd)
	if err == nil {
		t.inserted = append(t.inserted, rec.RequestID)
	}
	return err
}

// ---------------------------------------------------------------- reads without locks (admission, usage)

// Counters are the counters of (scope, owner) whose window holds now.
func (s *Store) Counters(ctx context.Context, scope, owner string, now int64) ([]Counter, error) {
	ctx, cancel := s.bound(ctx)
	defer cancel()
	rows, err := s.DB.QueryContext(ctx, s.q(`SELECT limit_name, window_start, resets_at, spent_num, spent_den
		FROM counters WHERE scope = ? AND owner = ? AND window_start <= ? AND resets_at > ?
		ORDER BY limit_name, window_start`), scope, owner, now, now)
	if err != nil {
		return nil, err
	}
	defer rows.Close()
	out := []Counter{}
	for rows.Next() {
		c := Counter{Window: Window{Scope: scope, Owner: owner}}
		var num, den string
		if err := rows.Scan(&c.Window.Limit, &c.Window.Start, &c.Window.ResetsAt, &num, &den); err != nil {
			return nil, err
		}
		c.Spent = ratText(num, den)
		out = append(out, c)
	}
	return out, rows.Err()
}

// Counter is the counter of one exact window (ok=false: none).
func (s *Store) Counter(ctx context.Context, w Window) (core.Rat, bool, error) {
	ctx, cancel := s.bound(ctx)
	defer cancel()
	var num, den string
	err := s.DB.QueryRowContext(ctx, s.q(`SELECT spent_num, spent_den FROM counters
		WHERE scope = ? AND owner = ? AND limit_name = ? AND window_start = ?`), w.Scope, w.Owner, w.Limit, w.Start).
		Scan(&num, &den)
	if errors.Is(err, sql.ErrNoRows) {
		return core.Rat{}, false, nil
	}
	if err != nil {
		return core.Rat{}, false, err
	}
	return ratText(num, den), true, nil
}

// Balance is an owner's balance; ok=false when it never had one.
func (s *Store) Balance(ctx context.Context, o Owner) (core.Rat, bool, error) {
	ctx, cancel := s.bound(ctx)
	defer cancel()
	var num, den string
	err := s.DB.QueryRowContext(ctx, s.q(`SELECT amount_num, amount_den FROM balances WHERE owner = ?`), o.Key()).
		Scan(&num, &den)
	if errors.Is(err, sql.ErrNoRows) {
		return core.Rat{}, false, nil
	}
	if err != nil {
		return core.Rat{}, false, err
	}
	return ratText(num, den), true, nil
}

// RecentKey is the number of ledger requests made through a key since a time, and their tokens.
func (s *Store) RecentKey(ctx context.Context, key string, since int64) (requests, tokens int64, err error) {
	ctx, cancel := s.bound(ctx)
	defer cancel()
	err = s.DB.QueryRowContext(ctx, s.q(`SELECT COUNT(*), COALESCE(SUM(tokens_total), 0) FROM ledger
		WHERE key_id = ? AND time >= ?`), key, since).Scan(&requests, &tokens)
	return
}

// Recent is the number of ledger requests of a user since a time, and their tokens.
func (s *Store) Recent(ctx context.Context, user string, since int64) (requests, tokens int64, err error) {
	ctx, cancel := s.bound(ctx)
	defer cancel()
	err = s.DB.QueryRowContext(ctx, s.q(`SELECT COUNT(*), COALESCE(SUM(tokens_total), 0) FROM ledger
		WHERE user_id = ? AND time >= ?`), user, since).Scan(&requests, &tokens)
	return
}

// MarkCount counts the marks of a window (tests).
func (s *Store) MarkCount(ctx context.Context, kind string, w Window) (int, error) {
	ctx, cancel := s.bound(ctx)
	defer cancel()
	var n int
	err := s.DB.QueryRowContext(ctx, s.q(`SELECT COUNT(*) FROM webhook_marks WHERE event = ? AND scope = ? AND owner = ?
		AND limit_name = ? AND window_start = ?`), kind, w.Scope, w.Owner, w.Limit, w.Start).Scan(&n)
	return n, err
}

// ---------------------------------------------------------------- health (shared by replicas)

// RecordHealth stores one attempt outcome and drops outcomes older than ttl.
func (s *Store) RecordHealth(ctx context.Context, dep string, at int64, failed bool, retryAfter, latencyMs int64, ttl int64) error {
	ctx, cancel := s.bound(ctx)
	defer cancel()
	if !failed {
		_, err := s.DB.ExecContext(ctx, s.q(`INSERT INTO health_latency (deployment, at, latency_ms) VALUES (?,?,?)
			ON CONFLICT (deployment) DO UPDATE SET at = excluded.at, latency_ms = excluded.latency_ms
			WHERE health_latency.at <= excluded.at`), dep, at, latencyMs)
		return err
	}
	if _, err := s.DB.ExecContext(ctx, s.q(`INSERT INTO health_events (deployment, at, failed, retry_after, latency_ms)
		VALUES (?,?,?,?,?)`), dep, at, true, retryAfter, latencyMs); err != nil {
		return err
	}
	if err := s.notifyHealth(ctx, dep); err != nil {
		return err
	}
	_, err := s.DB.ExecContext(ctx, s.q(`DELETE FROM health_events WHERE at < ?`), at-ttl)
	return err
}

// HealthChannel is the Postgres channel a failure write is announced on (its payload: the
// deployment). Every replica listens on it and drops its kept health table (ListenHealth). A
// latency write is not announced: kept latencies are at most the cache's TTL old.
const HealthChannel = "provant_health"

// notifyHealth announces a health write to every replica (Postgres; after the write committed, so
// a replica that reads on the notification sees it).
func (s *Store) notifyHealth(ctx context.Context, dep string) error {
	if s.Dialect != "postgres" {
		return nil
	}
	_, err := s.DB.ExecContext(ctx, `SELECT pg_notify($1, $2)`, HealthChannel, dep)
	return err
}

// ListenHealth listens on HealthChannel on its own connection until ctx ends: changed() at every
// notification, up(true) once listening (after every reconnect), up(false) when the connection is
// lost (it reconnects after a second). Postgres only.
func (s *Store) ListenHealth(ctx context.Context, changed func(), up func(bool)) {
	for ctx.Err() == nil {
		conn, err := pgx.Connect(ctx, s.url)
		if err == nil {
			_, err = conn.Exec(ctx, "LISTEN "+HealthChannel)
		}
		if err == nil {
			up(true)
			for {
				if _, err = conn.WaitForNotification(ctx); err != nil {
					break
				}
				changed()
			}
		}
		up(false)
		if conn != nil {
			conn.Close(context.Background())
		}
		if ctx.Err() == nil {
			slog.Warn("health listener: reconnecting", "err", err)
			select {
			case <-ctx.Done():
			case <-time.After(time.Second):
			}
		}
	}
}

// DeploymentHealth is what the core is told of a deployment's recent attempts: the times of its
// last failures (at most 50, oldest first), the end of a pause a failure asked for (Retry-After)
// and the latency of its latest success.
type DeploymentHealth struct {
	Failures    []int64
	PausedUntil int64
	LatencyMs   *int64
	LatencyAt   int64
}

// HealthSince reads the failures at or after a time and the latest success of each deployment,
// if it is at or after that time. Its cost does not grow with the request rate: successes are one
// row per deployment, failures are read at most 50 per deployment.
func (s *Store) HealthSince(ctx context.Context, since int64) (map[string]*DeploymentHealth, error) {
	ctx, cancel := s.bound(ctx)
	defer cancel()
	out := map[string]*DeploymentHealth{}
	get := func(d string) *DeploymentHealth {
		h := out[d]
		if h == nil {
			h = &DeploymentHealth{Failures: []int64{}}
			out[d] = h
		}
		return h
	}
	rows, err := s.DB.QueryContext(ctx, s.q(`SELECT deployment, at FROM (
		SELECT deployment, at, id, row_number() OVER (PARTITION BY deployment ORDER BY at DESC, id DESC) AS rn
		FROM health_events WHERE failed AND at >= ?) x WHERE rn <= 50 ORDER BY at, id`), since)
	if err != nil {
		return nil, err
	}
	for rows.Next() {
		var d string
		var at int64
		if err := rows.Scan(&d, &at); err != nil {
			rows.Close()
			return nil, err
		}
		h := get(d)
		h.Failures = append(h.Failures, at)
	}
	rows.Close()
	rows, err = s.DB.QueryContext(ctx, s.q(`SELECT deployment, max(at + retry_after) FROM health_events
		WHERE failed AND retry_after > 0 AND at >= ? GROUP BY deployment`), since)
	if err != nil {
		return nil, err
	}
	for rows.Next() {
		var d string
		var until int64
		if err := rows.Scan(&d, &until); err != nil {
			rows.Close()
			return nil, err
		}
		get(d).PausedUntil = until
	}
	rows.Close()
	rows, err = s.DB.QueryContext(ctx, s.q(`SELECT deployment, latency_ms, at FROM health_latency WHERE at >= ?`), since)
	if err != nil {
		return nil, err
	}
	defer rows.Close()
	for rows.Next() {
		var d string
		var l, at int64
		if err := rows.Scan(&d, &l, &at); err != nil {
			return nil, err
		}
		h := get(d)
		h.LatencyMs, h.LatencyAt = &l, at
	}
	return out, rows.Err()
}

// ---------------------------------------------------------------- audit

// AuditRow is one admin mutation.
type AuditRow struct {
	ID        int64           `json:"id"`
	At        int64           `json:"at"`
	Actor     string          `json:"actor"`
	TokenID   string          `json:"token_id"`
	Operation string          `json:"operation"`
	Target    string          `json:"target"`
	Before    json.RawMessage `json:"before"`
	After     json.RawMessage `json:"after"`
}

func nullJSON(b json.RawMessage) any {
	if len(b) == 0 || string(b) == "null" {
		return nil
	}
	return string(b)
}

// Audit writes one audit row.
func (s *Store) Audit(ctx context.Context, r AuditRow) error {
	ctx, cancel := s.bound(ctx)
	defer cancel()
	var tok any
	if r.TokenID != "" {
		tok = r.TokenID
	}
	_, err := s.DB.ExecContext(ctx, s.q(`INSERT INTO audit (at, actor, token_id, operation, target, before, after) VALUES (?,?,?,?,?,?,?)`),
		r.At, r.Actor, tok, r.Operation, r.Target, nullJSON(r.Before), nullJSON(r.After))
	return err
}

// AuditList reads audit rows newest first: at most limit, with id < before when before > 0.
func (s *Store) AuditList(ctx context.Context, limit int, before int64) ([]AuditRow, error) {
	q, args := `SELECT id, at, actor, token_id, operation, target, before, after FROM audit ORDER BY id DESC LIMIT ?`, []any{limit}
	if before > 0 {
		q, args = `SELECT id, at, actor, token_id, operation, target, before, after FROM audit WHERE id < ? ORDER BY id DESC LIMIT ?`,
			[]any{before, limit}
	}
	rows, err := s.DB.QueryContext(ctx, s.q(q), args...)
	if err != nil {
		return nil, err
	}
	defer rows.Close()
	out := []AuditRow{}
	for rows.Next() {
		var r AuditRow
		var b, a, tok sql.NullString
		if err := rows.Scan(&r.ID, &r.At, &r.Actor, &tok, &r.Operation, &r.Target, &b, &a); err != nil {
			return nil, err
		}
		r.TokenID = tok.String
		r.Before, r.After = json.RawMessage("null"), json.RawMessage("null")
		if b.Valid {
			r.Before = json.RawMessage(b.String)
		}
		if a.Valid {
			r.After = json.RawMessage(a.String)
		}
		out = append(out, r)
	}
	return out, rows.Err()
}
