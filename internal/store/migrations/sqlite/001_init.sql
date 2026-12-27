-- The ledger: one row per charged answer, under the gateway's own request id. The amounts are the
-- numerator and the denominator the core returned.
CREATE TABLE IF NOT EXISTS ledger (
    request_id        TEXT PRIMARY KEY,
    time              INTEGER NOT NULL,
    user_id           TEXT NOT NULL,
    plan              TEXT NOT NULL,
    account           TEXT,
    route             TEXT NOT NULL,
    deployment        TEXT NOT NULL,
    model             TEXT NOT NULL,
    input_tokens      INTEGER NOT NULL,
    cache_read        INTEGER NOT NULL,
    cache_write       INTEGER NOT NULL,
    output_tokens     INTEGER NOT NULL,
    reasoning_tokens  INTEGER NOT NULL,
    tokens_total      INTEGER NOT NULL,
    images            INTEGER NOT NULL,
    audio_seconds     TEXT NOT NULL,
    tool_calls        TEXT NOT NULL,
    cost_num          TEXT NOT NULL,
    cost_den          TEXT NOT NULL,
    cost_tier         INTEGER,
    charge_num        TEXT NOT NULL,
    charge_den        TEXT NOT NULL,
    unit              TEXT NOT NULL,
    source            TEXT NOT NULL,
    charge_tier       INTEGER,
    windows           TEXT NOT NULL,
    balance_owner     TEXT,
    labels            TEXT NOT NULL,
    stream            INTEGER NOT NULL,
    record            TEXT NOT NULL,
    -- The virtual key the row was charged through. NULL: an app key.
    key_id            TEXT,
    -- The export order: assigned in the writing transaction (SQLite has one writer), so commit order
    -- is seq order.
    seq               INTEGER,
    -- The client's X-Request-Id: kept, never a key. Empty: the request had none.
    client_request_id TEXT NOT NULL DEFAULT '',
    -- The parts the provider did not report and the core estimated, comma-separated in the core's
    -- order ("input", "output", "input,output"). Empty: the provider's counts were used.
    estimated_parts   TEXT NOT NULL DEFAULT '',
    -- Why a streamed answer ended, as the gateway saw it: "clean" (the provider completed it),
    -- "cut" (the client left, a timeout or the drain deadline, the provider dropped it or sent an
    -- error event, a line over PROVANT_MAX_STREAM_LINE_MB) or "too_large" (its content went over
    -- PROVANT_MAX_STREAM_CONTENT_MB and the gateway cut it). Empty: not streamed.
    stream_end        TEXT NOT NULL DEFAULT '',
    -- What the price books made of the usage. NULL: a charge without price books. JSON kept as
    -- text, not jsonb: it must round-trip exactly.
    pricing           TEXT
);
CREATE INDEX IF NOT EXISTS ledger_user_time ON ledger (user_id, time);
CREATE INDEX IF NOT EXISTS ledger_time ON ledger (time);
CREATE INDEX IF NOT EXISTS ledger_key_time ON ledger (key_id, time);
CREATE UNIQUE INDEX IF NOT EXISTS ledger_seq ON ledger (seq);

CREATE TABLE IF NOT EXISTS counters (
    scope        TEXT NOT NULL,
    owner        TEXT NOT NULL,
    limit_name   TEXT NOT NULL,
    window_start INTEGER NOT NULL,
    resets_at    INTEGER NOT NULL,
    spent_num    TEXT NOT NULL,
    spent_den    TEXT NOT NULL,
    PRIMARY KEY (scope, owner, limit_name, window_start)
);

CREATE TABLE IF NOT EXISTS balances (
    owner      TEXT PRIMARY KEY,
    amount_num TEXT NOT NULL,
    amount_den TEXT NOT NULL
);

CREATE TABLE IF NOT EXISTS balance_ops (
    op_id      TEXT PRIMARY KEY,
    owner      TEXT NOT NULL,
    amount_num TEXT NOT NULL,
    amount_den TEXT NOT NULL,
    created_at INTEGER NOT NULL
);

CREATE TABLE IF NOT EXISTS accounts (
    id         TEXT PRIMARY KEY,
    doc        TEXT NOT NULL,
    created_at INTEGER NOT NULL
);

CREATE TABLE IF NOT EXISTS users (
    id         TEXT PRIMARY KEY,
    doc        TEXT NOT NULL,
    created_at INTEGER NOT NULL
);

-- Virtual keys. Optional: a name (unique per user among keys not revoked), an expiry and limits of
-- the key's own (the core's limits, as a user's: limits, rpm, tpm).
CREATE TABLE IF NOT EXISTS keys (
    id           TEXT PRIMARY KEY,
    hash         TEXT NOT NULL UNIQUE,
    user_id      TEXT NOT NULL,
    routes       TEXT,
    prefix       TEXT NOT NULL,
    created_at   INTEGER NOT NULL,
    name         TEXT,
    expires_at   INTEGER,
    limits       TEXT,
    rpm          INTEGER,
    tpm          INTEGER,
    last_used_at INTEGER,
    revoked_at   INTEGER
);
CREATE UNIQUE INDEX IF NOT EXISTS keys_user_name ON keys (user_id, name) WHERE name IS NOT NULL AND revoked_at IS NULL;

-- The core's charge records of per-key limits (the key's own windows): one per request id.
CREATE TABLE IF NOT EXISTS key_ledger (
    request_id TEXT PRIMARY KEY,
    key_id     TEXT NOT NULL,
    time       INTEGER NOT NULL,
    record     TEXT NOT NULL
);

-- The billing section's revision: bumped by every admin change to users, accounts and keys, so
-- that every replica loads the core handle again (a config and billing section checked once).
CREATE TABLE IF NOT EXISTS billing_rev (
    id  INTEGER PRIMARY KEY,
    rev BIGINT NOT NULL
);
INSERT INTO billing_rev (id, rev) VALUES (1, 0);

-- Every admin mutation, through REST or MCP. token_id is the admin token's id: admin_tokens in the
-- config, "admin" for PROVANT_ADMIN_TOKEN, "mcp" for the stdio MCP server.
CREATE TABLE IF NOT EXISTS audit (
    id        INTEGER PRIMARY KEY AUTOINCREMENT,
    at        INTEGER NOT NULL,
    actor     TEXT NOT NULL,
    operation TEXT NOT NULL,
    target    TEXT NOT NULL,
    before    TEXT,
    after     TEXT,
    token_id  TEXT
);
CREATE INDEX IF NOT EXISTS audit_token_id ON audit (token_id);

-- Deployment health shared by every replica: one row per failed attempt, kept for a short TTL, so
-- that what a request reads does not grow with the request rate.
CREATE TABLE IF NOT EXISTS health_events (
    id          INTEGER PRIMARY KEY AUTOINCREMENT,
    deployment  TEXT NOT NULL,
    at          INTEGER NOT NULL,
    failed      INTEGER NOT NULL,
    retry_after INTEGER NOT NULL DEFAULT 0,
    latency_ms  INTEGER NOT NULL DEFAULT 0
);
CREATE INDEX IF NOT EXISTS health_events_at ON health_events (at);

-- The latest successful attempt of each deployment: one row each, replaced at every success.
CREATE TABLE IF NOT EXISTS health_latency (
    deployment TEXT PRIMARY KEY,
    at         BIGINT NOT NULL,
    latency_ms BIGINT NOT NULL
);

-- An Idempotency-Key, scoped to its user: recorded at admission, before the upstream call, by the
-- request that holds it (request_id) until expires_at. A request that finds a live row of another
-- request is refused with 409 idempotency_key_reused.
CREATE TABLE IF NOT EXISTS idempotency_keys (
    user_id    TEXT NOT NULL,
    idem_key   TEXT NOT NULL,
    request_id TEXT NOT NULL,
    created_at BIGINT NOT NULL,
    expires_at BIGINT NOT NULL,
    PRIMARY KEY (user_id, idem_key)
);
CREATE INDEX IF NOT EXISTS idempotency_keys_expires ON idempotency_keys (expires_at);

-- The limits a charge has crossed, by the core's kind ("warning", "reached"): each is told once.
CREATE TABLE IF NOT EXISTS webhook_marks (
    event        TEXT NOT NULL,
    scope        TEXT NOT NULL,
    owner        TEXT NOT NULL,
    limit_name   TEXT NOT NULL,
    window_start INTEGER NOT NULL,
    PRIMARY KEY (event, scope, owner, limit_name, window_start)
);

-- Durable webhooks. Every webhook event is a row of the outbox: the events of a charge are inserted
-- in the charge's transaction, beside its ledger row and webhook_marks rows, so an event exists
-- exactly when its charge committed. Delivery workers claim due rows with a lease (lease_owner,
-- lease_ms, one writer at a time), send them with the row's id as X-Provant-Delivery on
-- every attempt, delete a row on a 2xx answer and otherwise schedule the next attempt (next_ms,
-- exponential backoff). A row pending for longer than PROVANT_WEBHOOK_MAX_AGE_H becomes dead, and an
-- admin can make it pending again. The events of one charge share a grp and are delivered in their
-- order: a row is claimed only when no earlier row of its grp is pending.
CREATE TABLE IF NOT EXISTS webhook_outbox (
    seq         INTEGER PRIMARY KEY,
    id          TEXT NOT NULL UNIQUE,
    grp         TEXT NOT NULL,
    event       TEXT NOT NULL,
    body        TEXT NOT NULL,
    state       TEXT NOT NULL DEFAULT 'pending',
    since_ms    BIGINT NOT NULL,
    next_ms     BIGINT NOT NULL,
    attempts    INTEGER NOT NULL DEFAULT 0,
    lease_owner TEXT NOT NULL DEFAULT '',
    lease_ms    BIGINT NOT NULL DEFAULT 0,
    last_error  TEXT NOT NULL DEFAULT ''
);
CREATE INDEX IF NOT EXISTS webhook_outbox_due ON webhook_outbox (state, next_ms);
CREATE INDEX IF NOT EXISTS webhook_outbox_grp ON webhook_outbox (grp, seq);

-- A user's customer id in an external billing system, by exporter (stripe, metronome).
CREATE TABLE IF NOT EXISTS billing_customers (
    user_id  TEXT NOT NULL,
    exporter TEXT NOT NULL,
    customer TEXT NOT NULL,
    PRIMARY KEY (user_id, exporter)
);

-- One durable cursor per billing exporter: the seq of the last ledger row it has delivered.
CREATE TABLE IF NOT EXISTS export_cursors (
    exporter        TEXT PRIMARY KEY,
    cursor          INTEGER NOT NULL DEFAULT 0,
    updated_at      INTEGER NOT NULL DEFAULT 0,
    last_success_at INTEGER,
    last_error      TEXT,
    last_error_at   INTEGER,
    exported        INTEGER NOT NULL DEFAULT 0,
    failed          INTEGER NOT NULL DEFAULT 0,
    skipped         INTEGER NOT NULL DEFAULT 0,
    lease_owner     TEXT,
    lease_until     INTEGER NOT NULL DEFAULT 0
);

-- Ledger rows an exporter did not deliver, and why (no customer mapping, a value that is not a
-- whole number, refused by the provider): never counted as sent, and a cursor reset sends them again.
CREATE TABLE IF NOT EXISTS export_skips (
    exporter TEXT NOT NULL,
    event_id TEXT NOT NULL,
    seq      INTEGER NOT NULL,
    reason   TEXT NOT NULL,
    at       INTEGER NOT NULL,
    PRIMARY KEY (exporter, event_id)
);

-- The carry of a meter value: what an exporter has not sent yet of a customer's amounts on one
-- meter (the core's meter_value: a whole value is sent, the exact remainder below one unit is kept
-- as num/den strings, as the core wrote it). Written in the transaction that moves the exporter's
-- cursor, so a carry is always the one of the cursor's position.
CREATE TABLE IF NOT EXISTS export_carries (
    exporter  TEXT NOT NULL,
    customer  TEXT NOT NULL,
    meter     TEXT NOT NULL,
    carry_num TEXT NOT NULL,
    carry_den TEXT NOT NULL,
    PRIMARY KEY (exporter, customer, meter)
);

-- Saved conversations, encrypted: each row is one turn, on top of its parent. One parent may have
-- several independent continuations.
CREATE TABLE IF NOT EXISTS conversation_turns (
    scope       TEXT NOT NULL,
    response_id TEXT NOT NULL,
    parent_id   TEXT NOT NULL,
    request_id  TEXT NOT NULL UNIQUE,
    expires_at  INTEGER NOT NULL,
    depth       INTEGER NOT NULL CHECK (depth BETWEEN 1 AND 2048),
    chain_bytes INTEGER NOT NULL CHECK (chain_bytes BETWEEN 1 AND 33554432),
    payload     BLOB NOT NULL,
    PRIMARY KEY (scope, response_id),
    CHECK (response_id <> '' AND response_id <> parent_id),
    CHECK ((depth = 1) = (parent_id = ''))
);
CREATE INDEX IF NOT EXISTS conversation_turns_expiry ON conversation_turns (expires_at);

-- A call settled with an external wallet. A reservation or an admission comes before the ledger
-- row and need not result in one. A finished row keeps its id, so a retry can neither open the
-- settlement again nor send it elsewhere. A postpaid row never has a book and never enters a state
-- of a reserved one.
CREATE TABLE IF NOT EXISTS settlements (
    request_id  TEXT PRIMARY KEY NOT NULL,
    destination TEXT NOT NULL,
    policy      TEXT NOT NULL DEFAULT 'reserved',
    state       TEXT NOT NULL,
    book        TEXT NOT NULL DEFAULT '',
    payload     TEXT NOT NULL,
    updated_at  BIGINT NOT NULL,
    next_due    BIGINT NOT NULL DEFAULT 0,
    CONSTRAINT settlements_policy_state CHECK (
        (policy = 'reserved' AND (
            (state = 'preparing' AND book = '') OR
            (state IN ('held','commit','committed','review') AND book <> '') OR
            state IN ('release','released')
        )) OR
        (policy = 'postpaid' AND book = '' AND state IN ('admitted','commit','committed','review','cancelled'))
    )
);
CREATE INDEX IF NOT EXISTS settlements_due ON settlements (destination, next_due, request_id)
    WHERE state IN ('commit','release');
CREATE INDEX IF NOT EXISTS settlements_stale ON settlements (destination, updated_at, request_id)
    WHERE state IN ('preparing','held','admitted');
CREATE INDEX IF NOT EXISTS settlements_review ON settlements (destination, request_id)
    WHERE state = 'review';
