# Operations

Provant is one binary and one database. This page has everything to run it in production: settings, ready-made
alerts and a dashboard, backup and restore, upgrades, replicas and sizing.

- **Clean stops.** On a normal stop, requests in flight get time to finish, and every charge is saved.
- **Safe reloads.** A bad configuration is refused, and the running one stays.
- **Replicas share everything.** Limits, provider health and the ledger live in one Postgres.

Related pages: [Reference](REFERENCE.md) (the config file and the API), [Security](SECURITY.md),
[Performance](LOAD.md) and [Billing export](EXPORT.md).

The **core** is the Lean code that makes every routing, admission and billing decision. The
**gateway** is the Go program around it. The **ledger** is the table of charges. A **handle** is the
core's loaded copy of the config and the billing data.

## Environment variables

Every `PROVANT_*` variable the gateway reads, with its default. They are read at start, so a change
needs a restart. In compose, add a variable to the `environment` of the `provant` service: only those
listed there reach the gateway.

For Bedrock without a key file, the gateway also reads `AWS_ACCESS_KEY_ID`, `AWS_SECRET_ACCESS_KEY` and
`AWS_SESSION_TOKEN`.

**A number that is not valid is ignored.** If the value is empty, not a whole number or too small, the
default is used and nothing is logged. Only `PROVANT_MAX_STREAM_CONTENT_MB` stops the start with an
error.

| Variable | Default | What |
|---|---|---|
| `PROVANT_CONFIG` | `/etc/provant/provant.json` | the config file (or the first argument) |
| `PROVANT_DB` | `sqlite:provant.db` | `postgres://...` or `sqlite:/path` |
| `PROVANT_DB_MAX_CONNS` | 20 | the Postgres connection pool |
| `PROVANT_DB_TIMEOUT_MS` | 5000 | deadline of each database call of a request; past it, 503 `store_unavailable` |
| `PROVANT_LISTEN` | the config's `listen`, else `:8096` | the client and admin listener |
| `PROVANT_APP_KEY` | none: `scripts/init.sh` writes it to `.env` | the app key the shipped configs name as `"env:PROVANT_APP_KEY"` |
| `PROVANT_ALLOW_EXAMPLE_KEYS` | unset: refused | `1` allows an app key published in this repository, on a loopback address only |
| `PROVANT_ADMIN_TOKEN` | none | an admin token with every scope, id `admin` |
| `PROVANT_ADMIN_TOKEN_FILE` | none | the same token from a file, read again at every reload |
| `PROVANT_ADMIN_TOKENS_FILE` | none | a JSON list of admin tokens, read again at every reload |
| `PROVANT_METRICS_TOKEN` | none | a token with the `metrics` scope only |
| `PROVANT_METRICS_LISTEN` | none | a second listener with `/metrics` (no token), `/healthz` and `/readyz` |
| `PROVANT_PPROF` | unset | `1`: Go's `/debug/pprof/` on the metrics listener |
| `PROVANT_TLS_CERT`, `PROVANT_TLS_KEY` | none | PEM files: serve HTTPS |
| `PROVANT_LOG_LEVEL` | `info` | `debug`, `info`, `warn` or `error` |
| `PROVANT_LOG_FORMAT` | `json` | `json` or `text` |
| `PROVANT_TRUST_PROXY` | unset | `1`: rate limits use the first `X-Forwarded-For` address ([SECURITY.md](SECURITY.md#tls-and-the-reverse-proxy)) |
| `PROVANT_STATE_SECRET` | none | signs the routing state token |
| `PROVANT_WEBHOOK_SECRET` | none | signs the webhooks |
| `PROVANT_WEBHOOK_MAX_AGE_H` | 72 | hours after which an undelivered webhook event is given up ([Webhooks](#webhooks)) |
| `PROVANT_WEBHOOK_RETRY_MAX_S` | 300 | the longest wait between two attempts of one event |
| `PROVANT_IDEMPOTENCY_TTL_S` | 86400 | how long an `Idempotency-Key` is held per user ([Retries](#retries-and-double-charges)) |
| `PROVANT_SHUTDOWN_TIMEOUT_S` | 120 | how long a stop waits for the requests in flight ([Stopping](#stopping)) |
| `PROVANT_LEDGER_WRITERS` | 16 | ledger batches at once on Postgres ([Ledger writes](#ledger-writes)) |
| `PROVANT_LEDGER_BATCH_WAIT_MS` | 0 (at most 5) | how long a batch waits for more charges |
| `PROVANT_HEALTH_CACHE_MS` | the config's `health_cache_ms`, else 1000 | how long a replica keeps the shared deployment health ([Shared health](#shared-health)) |
| `PROVANT_REPORT_CHUNK` | 5000 (at most 50,000) | ledger rows per step of the spend report |
| `PROVANT_REPORT_TIMEOUT` | 60 | the spend report's time limit, in seconds |
| `PROVANT_MAX_UPSTREAM_BODY_MB` | 64 | the largest non-streamed answer read from a provider, in MiB |
| `PROVANT_MAX_STREAM_LINE_MB` | 16 | the largest single event of a provider's stream, in MiB |
| `PROVANT_MAX_STREAM_CONTENT_MB` | 32 | the most content one stream forwards, in MiB; `0`: no cap ([Memory sizing](#memory-sizing)) |
| `PROVANT_CORE` | `lib` | `lib` (the core linked in) or `exec` (the core as separate processes) |
| `PROVANT_CORE_BIN` | the config's `app`, else `/usr/local/bin/provant-core` | the core binary of `exec` |
| `PROVANT_CORE_CONCURRENCY` | 2 × GOMAXPROCS, at least 4 | core calls at once in `lib` mode ([Core slots](#core-slots)) |
| `PROVANT_CORE_STACK_MB` | 4096 | address space reserved for each of those calls, in MiB; not memory |
| `PROVANT_EXPORT_STRIPE_KEY` (or `_FILE`) | unset: off | the Stripe exporter ([EXPORT.md](EXPORT.md)) |
| `PROVANT_EXPORT_STRIPE_METER` | required with the key | the meter's `event_name` |
| `PROVANT_EXPORT_STRIPE_VALUE` | `tokens` | `tokens`, `requests`, `cost_cents` or `credits` |
| `PROVANT_EXPORT_STRIPE_URL` | `https://api.stripe.com` | the API base |
| `PROVANT_EXPORT_STRIPE_CONCURRENCY` | 16 | Stripe calls in flight at once |
| `PROVANT_EXPORT_METRONOME_KEY` (or `_FILE`) | unset: off | the Metronome exporter |
| `PROVANT_EXPORT_METRONOME_EVENT_TYPE` | `provant_usage` | the events' `event_type` |
| `PROVANT_EXPORT_METRONOME_URL` | `https://api.metronome.com` | the API base |
| `PROVANT_EXPORT_INTERVAL_SECONDS` | 10 | time between export runs |
| `PROVANT_EXPORT_BATCH` | 100 | events per export page |

## Reloading the configuration

`SIGHUP` or `POST /v1/admin/reload` reads the config file again, with the secret and token files it
names. **A reload acts on one replica.** Send it to each one.

If the new config is not valid, the old one stays in force. The answer is a 400 with
`"reloaded": false` and the reason. For `SIGHUP`, the reason is in an ERROR log line.

These need a restart: environment variables, the listen address, TLS certificates, the header size,
the read and idle timeouts, and `health_cache_ms`.

## Monitoring

### Health and readiness

- `GET /healthz` answers 200 while the process serves. Use it for liveness.
- `GET /readyz` answers 200 when the database, the loaded config and the core all answer, else 503
  with the failing check: `{"ready": false, "checks": {"db": "unreachable", ...}}`. Use it for
  readiness, so that a load balancer sends nothing to a replica that cannot charge.

Neither needs a token.

### Alerts

[deploy/prometheus/alerts.yml](../deploy/prometheus/alerts.yml) holds these rules, and
[deploy/prometheus/prometheus.yml](../deploy/prometheus/prometheus.yml) an example scrape config.
Import [deploy/grafana/provant-dashboard.json](../deploy/grafana/provant-dashboard.json) for a
dashboard.

**No rule watches `/readyz`.** A replica that runs but cannot reach its database still answers a scrape, so
probe `/readyz` as well.

| Alert | Fires when | First step |
|---|---|---|
| `ProvantNotReady` | a replica cannot be scraped for 2 minutes | Is the process running? Then `/readyz`. |
| `ProvantUnbilled` | an answer was sent and not charged | Find the ERROR line `stream not billed`: it has the request and the reason. |
| `ProvantHigh5xxRate` | over 2% of requests answer 5xx for 5 minutes | ERROR log lines, `/readyz`, `provant_upstream_errors_total`. |
| `ProvantUpstreamErrorRate` | over 10% of a deployment's attempts fail for 10 minutes | The provider's status page and your key. Routes fall back meanwhile. |
| `ProvantP99Overhead` | p99 added latency is over 50 ms for 10 minutes | Postgres, the pool waits (`go_sql_*`) and CPU ([LOAD.md](LOAD.md#sizing)). |
| `ProvantLedgerConflicts` | over 5 ledger retries a second for 10 minutes | One user's or account's counters take very many charges at once. |
| `ProvantWebhookBacklog` | the oldest undelivered event is over 10 minutes old | The webhook receiver. |
| `ProvantWebhookDead` | an event was given up | Fix the receiver, then [send it again](#webhooks). |
| `ProvantPlanUnknownUsers` | users are on a plan this replica's file lacks | [Plans across replicas](#plans-across-replicas). |
| `ProvantBillingRevisionRefused` | the core refused the latest admin change | `GET /v1/admin/billing/status` has the reason. The previous state stays in force. |

### Metrics

`GET /metrics` on the main port needs a token with the `metrics` or `read` scope. Or set
`PROVANT_METRICS_LISTEN=127.0.0.1:9096` for a second listener that asks for none; keep it on a private
address.

| Metric | Type | Labels | What |
|---|---|---|---|
| `provant_requests_total` | counter | route, deployment, status | requests answered (route: a name of the config, else `other`; status 499: the client left before the answer began) |
| `provant_gateway_overhead_seconds` | histogram | stream | the gateway's own time: total minus upstream time |
| `provant_upstream_latency_seconds` | histogram | deployment, kind, outcome | one provider attempt (a stream: until its end); outcome `ok`, `error`, or `gone` when the client left before the answer began |
| `provant_upstream_errors_total` | counter | deployment, class | failed attempts, by error class |
| `provant_streams_active` | gauge | | streams being answered now |
| `provant_streams_total` | counter | end | streams by end: `clean`, `cut`, `too_large`, `failed`, `refused` |
| `provant_unbilled_total` | counter | reason | answers sent and not charged: `charge_failed` or `charge_refused` |
| `provant_estimated_charges_total` | counter | part | charges with an estimated part (`input`, `output`) |
| `provant_core_call_seconds` | histogram | command | one call of the core |
| `provant_core_call_errors_total` | counter | command | core calls that failed |
| `provant_core_slots` | gauge | | core calls that can run at once (`lib` mode) |
| `provant_core_stack_released_bytes_total` | counter | | stack memory given back to the system after deep calls |
| `provant_admit_refusals_total` | counter | reason | refusals before any upstream call |
| `provant_ledger_tx_seconds` | histogram | event, result | one ledger transaction (`charge_batch`: a batch of charges) |
| `provant_ledger_batch_events` | histogram | | charges per batch (Postgres) |
| `provant_ledger_tx_conflicts_total` | counter | | ledger transactions retried |
| `provant_webhook_outbox_pending` | gauge | | webhook events not yet delivered (the same on every replica) |
| `provant_webhook_outbox_oldest_age_seconds` | gauge | | age of the oldest one (0: none) |
| `provant_webhook_outbox_dead` | gauge | | webhook events given up (the same on every replica) |
| `provant_webhook_deliveries_total` | counter | event, result | events delivered or given up by this replica |
| `provant_webhook_attempts_total` | counter | result | webhook calls, ok or error |
| `provant_handle_loads_total` | counter | cause, result | handles loaded: at start, by a reload, an admin change or a refresh |
| `provant_handles_live` | gauge | | handles in memory |
| `provant_handle_unloads_total` | counter | | handles unloaded |
| `provant_config_reloads_total` | counter | result | reloads, ok or refused |
| `provant_admin_requests_total` | counter | op, status | admin API calls |
| `provant_auth_failures_total` | counter | surface | failed authentications: `admin`, `metrics`, `mcp`, `client`, `virtual_key` |
| `provant_rate_limited_total` | counter | limit | refusals by the gateway's own limits |
| `provant_plan_unknown_users` | gauge | | users on a plan this replica's file lacks |
| `provant_billing_revision_refused` | gauge | | 1 while the core refuses the database's billing data |
| `provant_build_info` | gauge | core, storage | always 1, with the core mode and the database |
| `go_sql_*{db_name="provant"}` | | | the database pool: open, in use, idle, waits |
| `go_*`, `process_*` | | | the Go runtime and the process: memory, CPU, file descriptors |

The exporters' metrics are in [EXPORT.md](EXPORT.md#status-and-metrics).

### Logs

One JSON object per line on stderr. Every client request writes one line with `msg: "request"`:

- `request_id` (Provant's own id, the ledger key) and `client_request_id` (the client's
  `X-Request-Id`);
- `user`, `route`, `deployment`, `status`, `stream`, `attempts`;
- `duration_ms`, `upstream_ms`, `overhead_ms`;
- `refusal` when refused; `cost_usd`, `charge` and `unit` when charged; `estimated_parts` when a part
  of the charge is an estimate; `stream_end` for a stream.

Admin calls write `msg: "admin"` with the operation, the token's id and the status. At
`PROVANT_LOG_LEVEL=warn` the request lines are off, except those of 5xx answers.

**A failed provider attempt logs its status, its error class and `provider_error`, the provider's own type
and code of the error, not the provider's message.** The message is in the answer the client got, unless
an [`on_error` rule](HOOKS.md) replaced it. No line holds prompt or answer text, a key or a token.

## Troubleshooting

| What you see | Look at |
|---|---|
| 503 `store_unavailable` | The database did not answer within `PROVANT_DB_TIMEOUT_MS`: a held lock, no free connection, the network. |
| 503 `no_target` | Every target of the route is resting after failures. `Retry-After` says when the first returns; `provant_upstream_errors_total` says why. |
| 403 `plan_unknown` | The user's plan is not in this replica's file: [Plans across replicas](#plans-across-replicas). |
| 429 `auth_failures` for many clients at once | They share one address: a proxy without `PROVANT_TRUST_PROXY=1` ([SECURITY.md](SECURITY.md#tls-and-the-reverse-proxy)). |
| 400 `unsupported_for_target` naming `reasoning_effort` | The model's `efforts` in the config. A level the client names must be listed there, and the first entry is the level of a request that names none ([Reasoning effort](REFERENCE.md#reasoning-effort-and-output-limits)). |
| A config change has no effect | The reload went to another replica, or the setting [needs a restart](#reloading-the-configuration). |
| A variable has no effect | It is not in the compose service's `environment`, or its number is not valid. |
| A client was charged twice for one question | It retried without an `Idempotency-Key`: [Retries](#retries-and-double-charges). |

## Backup

With the shipped `docker-compose.yml`, whose Postgres has no port on the host:

```sh
umask 077
docker compose exec -T postgres pg_dump -U provant -d provant \
  --format=custom --no-owner --no-privileges > provant-$(date +%F).dump
```

With a database you can reach, Postgres or SQLite:

```sh
scripts/backup.sh "$PROVANT_DB" /backups/provant-$(date +%F).dump
```

The script needs `pg_dump` or Docker for Postgres, and `sqlite3` or the built gateway for SQLite (`dist/provant`,
or the binary `PROVANT_BIN` names).

Both take one consistent copy while the gateway serves. Never copy a SQLite file yourself: its `-wal` file
holds the latest writes.

The backup holds the ledger, the users, the key hashes and any saved conversations (encrypted). It does
**not** hold the config file, the provider keys, the tokens or the [history key](CONVERSATIONS.md). Back those
up with your secrets: without the history key, saved conversations cannot be read.

**You lose what was written after the backup.** With a daily dump that is up to a day of charges. For less, use
Postgres's own continuous archiving or a managed database's point-in-time recovery.

## Restore

Stop every replica, restore, then start them. They apply any migration the backup lacks.

With the shipped `docker-compose.yml`. The old database is kept as `provant_before_restore`:

```sh
docker compose stop provant
docker compose exec -T postgres psql -U provant -d postgres \
  -c 'ALTER DATABASE provant RENAME TO provant_before_restore' -c 'CREATE DATABASE provant'
docker compose exec -T postgres pg_restore -U provant -d provant \
  --no-owner --no-privileges --single-transaction --exit-on-error < provant-2026-12-11.dump
docker compose start provant
```

With a database you can reach:

```sh
scripts/restore.sh "$PROVANT_DB" /backups/provant-2026-12-11.dump
```

- **Postgres: restore into an empty database.** The script replaces the tables the backup holds and leaves any
  other.
- **SQLite:** the file replaces the database. The old one is kept as `PATH.before-restore`; `FORCE=1`
  overwrites it instead.

A restore also goes back in time for what left the gateway. Webhook events that were waiting at the time of the
backup are sent again, with the same delivery id. The exporters continue from their old cursors and send again
what the provider already has; read [Delivery is at least once](EXPORT.md#delivery-is-at-least-once) first.

## Upgrade

1. Back up.
2. Replace the binary or image, and restart the replicas one at a time. The first one applies the
   migrations that the database lacks; the others keep serving.
3. Check `/readyz`, then `GET /v1/admin/reports/spend` and one user's usage.

## Database schema

The migrations are numbered SQL files inside the binary, the same numbers for Postgres and SQLite. At
start, before it serves, the gateway applies the ones the database lacks, in one transaction under a
lock, so replicas that start together apply each once. `provant migrate` applies them without serving.

`schema_version` records each applied file with its checksum. A file that changed after it was applied
stops the start with an error.

| Version | File | What it makes |
|---|---|---|
| 1 | `001_init.sql` | every table ([Storage](REFERENCE.md#storage)) |

## Replicas

Several replicas can share one Postgres database. SQLite is for one replica.

**Shared by all replicas:**

- The ledger, the counters and the balances. Each charge locks its owner's rows, so the sums are exact.
- Admin changes: in force everywhere from the next request on.
- Webhooks: each event is recorded once, and one replica at a time delivers it.
- Deployment health ([below](#shared-health)), idempotency keys, revoked and rotated virtual keys.

**Separate on each replica:**

- The config file and its reloads. This includes admin token rotation.
- `max_streams` and `max_streams_per_user`, admin rate limits and blocked addresses.

**Connections.** Each replica opens up to `PROVANT_DB_MAX_CONNS` connections, plus one that listens for
health changes. Keep the total below the server's `max_connections`, or put PgBouncer in between in
session mode; `LISTEN` does not work in its other modes.

**Requests in flight can pass a spending limit** together, on one replica or several: nothing is
reserved for them ([SECURITY.md](SECURITY.md#threat-model)).

[LOAD.md](LOAD.md#sizing) has the figures for sizing.

### Plans across replicas

Plans are in the config file, users in the database. A replica whose file lacks a user's plan refuses
that user with 403 `plan_unknown` and serves everyone else. It never falls back to `default_plan`.
`GET /v1/admin/billing/status` lists those users.

- **To add a plan:** put it in every replica's file, reload each one, then move users to it.
- **To remove or rename a plan:** first move its users with `PATCH /v1/admin/users/{id}`, check
  `billing/status`, then change the files.

### Shared health

Every replica routes by the same deployment health, kept in the database. These count as a failure of a
deployment: no answer (a refused connection or a timeout), a 408, a 429, a 5xx, an error event of those
kinds at the start of a stream, and an answer that cannot be read. Any other answer, such as a 400, a 401
or an empty one, does not: a client's bad requests never take a deployment out of service.

A replica keeps the health it read for `PROVANT_HEALTH_CACHE_MS`. On Postgres it hears of another
replica's failure at once, through `LISTEN`. Latencies are not announced, so for routing by latency they
can be that old. `0` turns the cache off and adds two queries to every request.

## Ledger writes

A charge is one ledger row, written in one transaction with the counters, the balance and the webhook
events it causes. The answer goes out after that transaction commits.

- On Postgres, charges that arrive together are committed in batches of up to 64. Up to
  `PROVANT_LEDGER_WRITERS` batches run at once, each on one connection of the pool.
- On SQLite, charges are written one at a time.

**If the charge cannot be committed**, a request without streaming gets 503 `store_unavailable` instead
of the provider's answer, and a stream ends with the error event `charge_failed`. The user is not
charged. You may still owe the provider for the answer.

If Postgres does not confirm a commit in time, Provant waits for that transaction to end, looks for the
charge in the ledger on another connection, and answers by what it finds. Only when Postgres does not answer
that question either can a client get the error for a charge that was made. The ledger row then shows it.

**If the core refuses a charge**, the answer is served and not charged. It carries the header
`X-Provant-Charge-Error`, and `provant_unbilled_total` counts it. The alert `ProvantUnbilled` covers
both cases once content has been sent.

## Retries and double charges

Every request gets its own id (`req_...`): the ledger key and the answer's `X-Request-Id`. A client's own
`X-Request-Id` is stored as `client_request_id`, but **it never prevents a second charge**: two answers
are two charges.

To retry safely, a client sends an `Idempotency-Key`. A second request of the same user with that key gets
409 `idempotency_key_reused`, with no upstream call and no charge, whether the first is still running or
has ended. The answer names the first request in `error.provant.original_request_id`; the first answer
itself is not repeated. Keys are held for `PROVANT_IDEMPOTENCY_TTL_S` and shared by the replicas.

## Error answers

Every error answer has the shape OpenAI clients read (`Error` in [openapi.yaml](../openapi.yaml)):

```json
{"error": {"message": "The provider could not be reached.", "type": "server_error", "param": null,
           "code": "upstream_unreachable", "provant": {"origin": "provider", "retryable": true, "rule": "attempt"}}}
```

`message`, `type`, `param` and `code` are always present, and `param` and `code` can be `null`. Provant's own
data is under `error.provant`. Let a client act on the status and `code`, not on `message`.

A chat stream that fails after its 200 ends with this object as its last `data:` event. A Responses stream ends
with `event: error` and the fields `code`, `message` and `param`.

### Provider failures

What the client gets when an attempt fails and no other target answers:

| What happened | Status | `error.code` |
|---|---|---|
| the connection is refused, the name does not resolve | 502 | `upstream_unreachable` |
| no answer within `upstream_header_timeout_seconds` or `upstream_timeout_seconds` | 504 | `null` |
| a 200 cut off before its end | 502 | `upstream_reset` |
| a 200 that cannot be read (not JSON, a broken stream) | 502 | `upstream_malformed` |
| a 200 with nothing in it and no reason that explains it, `MALFORMED_FUNCTION_CALL` of Gemini for example | 502 | `upstream_empty` |
| an answer over `PROVANT_MAX_UPSTREAM_BODY_MB`, or a stream event over `PROVANT_MAX_STREAM_LINE_MB` before any content | 502 | `upstream_body_too_large` |
| a stream whose content went over `PROVANT_MAX_STREAM_CONTENT_MB` | 200, then the error event | `stream_too_large` |
| a redirect (3xx), never followed | 502 | `null` |
| an error status of the provider | as the core maps it | the provider's message is in `error.message` |

Every row except `stream_too_large` is a failed attempt, counted in `provant_upstream_errors_total`. A route
whose `on` list names its class tries the next target, as long as nothing was sent to the client. The class is
`timeout` for the 504 and `server_error` for the other gateway failures. After content was sent there is no
fallback: the stream ends with the error event. [Shared health](#shared-health) says which failures take a
deployment out of service.

A 429 or 503 that names a time sends `Retry-After` in whole seconds: until the limit's window frees, until
the provider said it would answer, or until the first resting deployment returns.

## Streams

The last event of a complete answer (`data: [DONE]`, or `response.completed` on `/v1/responses`) is held back
until the charge has committed. A client that got a complete answer therefore has it in the ledger. A stream that
breaks after content ends with an event that has an `error` object, and with none of those two. Only a stream
that is still open when a stopping gateway has run out of time ends without any of them ([Stopping](#stopping)).

The provider's own last event (`[DONE]`, `message_stop`, `response.completed`) ends the answer. Some providers
close the connection seconds later: the client does not wait for that, and nothing sent after the event is read.
Protocols without such an event, for example Gemini's, end with the connection.

**Every stream that sent content is charged once, whatever ended it:** the client left, a timeout, a cap, a
stop of the gateway, or the provider dropped it. The provider's counts win. A side it did not report is
estimated: input = ceil(request text bytes / bytes_per_token) and output = ceil(forwarded content bytes /
bytes_per_token), with the model's `bytes_per_token` (4 when absent) and the output at most the request's
token limit. The ledger row, the export, the webhook and the log line then name the `estimated_parts`. A
stream that ended before any content is not charged.

The ledger row keeps how the stream ended as `stream_end`: `clean`, `cut` (by the client, the provider or a
timeout) or `too_large`.

## Memory sizing

Ordinary streams are cheap: 1,000 at once, a few kilobytes each, took 249 MiB for the whole process
([LOAD.md](LOAD.md#results)). A few kinds of answer cost far more. This is what **one** such stream adds to
the memory of the process at its peak, measured in the default `lib` mode and under the default caps:

| One stream with | Adds |
|---|---:|
| text, 4 MiB | about 30 MiB |
| text, 31 MiB | about 105 MiB |
| a tool call with 4 MiB of arguments | about 80 MiB |
| a tool call with 31 MiB of arguments | about 390 MiB |
| a tool call with 31 MiB of arguments that are not valid JSON | about 1 GiB |
| one Gemini event of 4 MiB, one text | about 150 MiB |
| one Gemini event of 13 MiB, one text | about 440 MiB |
| one Gemini event of 13 MB made of a million one-letter parts | about 1.7 GiB |

A model writes at most a few hundred kilobytes in one answer, so the large rows are a broken or hostile
provider, not daily traffic. The caps bound one stream, not the replica. `max_streams` allows 10,000 at once by
default, and no machine has the memory for that many at the worst case.

- **Set a memory limit** on the container. `docker-compose.yml` sets none.
- **Lower `PROVANT_MAX_STREAM_CONTENT_MB`** if your providers send no images. At 4, arguments that are not valid
  JSON add about 175 MiB, so an 8 GiB replica survives about 45 such streams at once. At the default of 32 it
  survives about 8.
- **Lower `PROVANT_MAX_STREAM_LINE_MB`** to bound one event, on Gemini above all, which sends a tool call or an
  image as one event.
- **Then set `max_streams`** to what the replica can hold.
- **Do not set `PROVANT_MAX_STREAM_CONTENT_MB=0`** for a provider you do not trust.

Request bodies (`max_body_bytes`, 32 MiB) and answers without streaming
(`PROVANT_MAX_UPSTREAM_BODY_MB`, 64 MiB) are held in memory too. There is no measured figure for them at
those sizes. Lower both if you do not need them.

## Webhooks

Webhook events are stored in the database with the charge that caused them, then delivered. **Delivery is at
least once:** a receiver must drop repeats by `X-Provant-Delivery`, which is the same on every attempt.

- A 2xx answer ends the delivery. Anything else, a redirect or 10 seconds without an answer is a failed
  attempt. The next one follows after 1 s, 2 s, 4 s and so on, at most `PROVANT_WEBHOOK_RETRY_MAX_S` apart.
- The events of one charge are sent in order, one after another. Events of different charges can arrive in any
  order.
- After `PROVANT_WEBHOOK_MAX_AGE_H` hours the event is given up and stays in the table.
  `GET /v1/admin/webhooks/dead` lists such events with their last error, and
  `POST /v1/admin/webhooks/dead/{id}/retry` sends one again.

## Spend report

`GET /v1/admin/reports/spend?by=user&from=…&to=…` (scope `read`) sums cost and charge by user, account,
plan, model, route, deployment, key, day or label (`by=label&label=team`).

- The rows are read in chunks of `PROVANT_REPORT_CHUNK`. The result is the same for every chunk size. Keep the
  default: on 600,000 rows it took 3.6 s and 272 MiB, while chunks of 50,000 took 4.1 s and 1.3 GiB.
- A report stops after `PROVANT_REPORT_TIMEOUT` seconds with a 500. Ask for a shorter period.
- **On SQLite a report holds the database while it reads**, so requests wait. Run large ones off-peak.

## Stopping

On SIGTERM or SIGINT the gateway stops without losing a charge:

1. It closes its port, so a new connection is refused, a probe's too. On the listener of
   `PROVANT_METRICS_LISTEN`, which stays open, `/readyz` answers 503.
2. Requests and streams in flight may finish, for up to `PROVANT_SHUTDOWN_TIMEOUT_S`. What is still open then
   is cut off without an error event, and charged like any cut stream.
3. The exporters save their cursors, the queued charges are committed, and the webhook workers record their
   attempts.
4. The process exits with 0.

**Give it more time than that before it is killed.** `docker-compose.yml` sets `stop_grace_period: 130s`; on
Kubernetes set `terminationGracePeriodSeconds` to 130 or more. After SIGKILL or a crash, charges still in the
queue are lost.

## Rotating an app key

1. Add the new key beside the old one in `config.keys`, as `"env:NAME"` or `"file:PATH"`, with the same
   `routes`. A new `env:` name needs a restart; a file needs a reload.
2. If `virtual_key_route_key` names the old key, change it to the new one. Every virtual key is routed with it,
   and gets 401 when the key it names is gone.
3. Move your applications to the new key.
4. Remove the old one and reload every replica.

[SECURITY.md](SECURITY.md) covers admin tokens and virtual keys.

## Core slots

In `lib` mode at most `PROVANT_CORE_CONCURRENCY` core calls run at once. Further calls wait in order. The
default suits most machines.

- **Address space.** Each slot reserves `PROVANT_CORE_STACK_MB` of address space: about 64 GiB in all on 8
  threads. It is not memory, and a container's memory limit does not count it. An address-space limit
  (`ulimit -v`) and `vm.overcommit_memory=2` do. If the space cannot be reserved, the gateway exits at start
  and names both variables: lower one of them.
- **A long call holds its slot.** A few very large requests at once can delay all others.
- **Many streams.** Stream steps take at most half of the threads, and a new stream's first bytes go before the
  others' later ones. Under load, later bytes of a stream come later.

`PROVANT_CORE=exec` runs the core as separate processes instead: one per call, one per stream, and one that
holds the config. If that one ends, the next call starts it again and loads the config into it.

## Billing exporters

The Stripe and Metronome exporters are [Beta](REFERENCE.md) and off until their key is set. Before you turn one
on, map each user to a customer: an event of an unmapped user is skipped and not sent later by itself. Watch
`provant_export_lag_events` and the `last_error` in `GET /v1/admin/exporters`. **A cursor reset can bill a
customer twice**; [EXPORT.md](EXPORT.md#reset) says when.

## Live cloud check

`scripts/live-check.sh` calls a real Bedrock and Azure OpenAI account through the gateway. Run it with your own
credentials before you rely on either provider.

```sh
AWS_ACCESS_KEY_ID=… AWS_SECRET_ACCESS_KEY=… AWS_REGION=us-east-1 \
LIVE_BEDROCK_MODEL=anthropic.claude-3-haiku-20240307-v1:0 \
AZURE_OPENAI_ENDPOINT=https://<resource>.openai.azure.com AZURE_OPENAI_API_KEY=… \
AZURE_OPENAI_DEPLOYMENT=<a deployment serving chat and responses> \
./scripts/live-check.sh
```

- It makes at most 2 small paid calls for each target, one of them streamed: Bedrock Converse, Azure OpenAI chat
  and Azure OpenAI Responses. A cloud without credentials is skipped.
- It builds the gateway of the checkout and starts it on `127.0.0.1:8121` (`LIVE_PORT`) with a temporary
  database, which it removes at the end.
- For each call it prints `PASS` or `FAIL`, the status, the usage and the charge. It exits with an error if any
  call fails. Your credentials are taken out of everything it prints.

## What is proved

The core's laws cover what you bill by. They cover the core only, not the Go code, the providers or the
database. [core/docs/LAWS.md](../core/docs/LAWS.md) lists all 145.

| You rely on | Laws |
|---|---|
| A charge's cost is its usage times the price of the tier that applies, and the customer pays by your price or your markup, exactly | `ChargeAmount`, `UsageCost` |
| Counters and balances are the exact sums of their ledger rows, also when charges are committed in batches | `StepLocal`, `CountersAreSums` |
| A provider's count that is not a whole number below 2^53 is refused, never read as 0 | `BadCount` |
| A spend report has exact sums, adds up over consecutive periods, agrees with the counters and does not depend on the order of the rows; a damaged row is an error | `ReportSums`, `ReportAdditive`, `ReportCounter`, `ReportDeterministic`, `ReportMalformed` |
| A report is the same for every chunk size | `MergeIsConcat`, `MergeAssoc`, `MergeComm`, `MergeUnit`, `MergeUnits` |
| Decisions use exactly the config that was loaded, and a refused reload names the problem | `LoadShape`, `LoadErrors`, `HandleAgrees` |
| Each open target of a weighted route gets its share, also after others failed | `WeightedFair`, `WeightedFairAfterFailures`, `WeightedExamples`, `WeightedFailExamples` |
