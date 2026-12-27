# Security

Provant holds your provider keys and your customers' money, and it is built to protect both.

- **Provider keys stay inside.** Each is sent only to its own provider, and none appears in a log, a metric, a
  webhook or an error.
- **A customer cannot pose as another.** With a virtual key, the user comes from the key, never from the request.
- **Refuses rather than guesses.** When the database cannot be reached, new requests are refused.
- **Every admin change is recorded**, and admin tokens can be limited to reading.
- **Conversations are not stored** unless you turn saving on, and then they are encrypted.

To report a vulnerability, see [SECURITY.md](../SECURITY.md).

## Threat model

Provant sits between your application and paid AI providers. It holds:

- **provider keys**: files named by `secrets` in the config, read at start and at every reload, and
  sent only to the provider they belong to;
- **admin tokens**: they open the admin API and the MCP server, which change users, plans, keys and
  balances;
- **app keys** (`config.keys`): what your own applications send;
- **virtual keys** (`sk-u-…`): one per end user; only the SHA-256 and a short prefix are stored;
- **the webhook secret**: it signs every webhook (HMAC-SHA256 over timestamp and body);
- **the state secret**: it signs the routing state the core hands to clients;
- **the history key**, if you enable [saved conversations](CONVERSATIONS.md): it encrypts them;
- **the ledger**: what each answer cost and what each user is charged.

| Attacker | Wants | In the way |
|---|---|---|
| An end user with a virtual key | to spend beyond the plan, or as another user | The core checks every request against the user's counters and balance. The user comes from the key, never from the request. |
| Anyone on the network | a provider key, or free requests | Keys leave the process only toward their provider. Unknown and dead keys get 401 and count toward the failed-authentication limit. An app key published in this repository is refused at start. |
| Anyone on the network | the admin API | A bearer token per call, compared in constant time; scopes; a rate limit per token; failed attempts block the address. |
| A holder of a read token | to change something | Every mutating route and MCP tool needs the `write` scope: 403. |
| Whoever has a leaked admin token | to keep using it | [Rotate it](#admin-tokens) without a restart. |
| A client sending large or slow requests | to exhaust memory or connections | Limits on body and header size, read and idle timeouts, upstream and stream timeouts, and a limit on concurrent streams per user and in all. |
| A provider, or whoever answers in its place | to exhaust the gateway's memory | Caps on an answer, on one stream event and on a stream's content ([below](#a-provider-that-streams-without-end)). |
| A client or a provider | to hold requests by stalling the database | Every database call of a request has a deadline. Past it the request is refused with 503 `store_unavailable`, never served uncharged. |
| A reader of logs, metrics, webhooks or errors | secrets, prompts, the provider's infrastructure | None of them carries a key, a token, a secret or prompt text ([below](#what-is-stored-and-shown)). |
| A client that sets `user` | to be charged as one user and seen by the provider as another | With a virtual key, the `user` sent upstream is the key's user id, whatever the client sent. |
| Whoever puts text into the ledger | a formula run by the spreadsheet that opens `/v1/admin/ledger.csv` | A text cell that starts with `=`, `+`, `-`, `@`, a tab or a carriage return gets a `'` before it. |
| A client sending values the ledger cannot store | a free answer whose ledger row fails to insert | Labels, user, `X-Request-Id` and `Idempotency-Key` are checked before any upstream call: 400 `invalid_label`, `invalid_user`, `invalid_request_id` or `invalid_idempotency_key`. |
| A provider endpoint or a webhook receiver | a key or a prompt, sent on to another host by a redirect | No outbound client follows a redirect. A 3xx is a failed attempt. |

**Not in scope:** a compromised host or database (whoever can read the database can read the ledger
and the key hashes, and whoever can write it can change counters), a compromised provider, and denial
of service by volume beyond the limits below. Put a load balancer or a WAF in front for that.

**Concurrent requests can pass a spending limit.** Nothing is reserved for a request in flight, so
requests sent at the same moment are all checked against the same remaining amount. The overshoot is
at most the charges of the requests admitted while the limit was still open
(see [replicas](REFERENCE.md#several-replicas-on-one-postgres)).

## What is trusted

- **The core.** It makes every routing, admission, pricing and bookkeeping decision. Its sources are
  in `core/`, and `make proofs` checks its proofs: `Final.correct` (the implementation answers what
  the specification says) and `Critic.holds` (the specification satisfies the 145 laws listed in
  [core/docs/LAWS.md](../core/docs/LAWS.md)). Spend control rests on these among them:
  - the law `ChargeAmount` (the cost of a charge is its usage times the prices that apply, and the
    customer pays by your price or your markup, exact);
  - the laws `StepLocal` and `CountersAreSums` (every counter is the sum of the charges of the ledger
    rows naming its window, every balance its top-ups and adjustments minus the charges naming it);
  - the law `BadCount` (a provider's count that is not a whole number below 2^53 is refused, never
    read as 0);
  - the laws `LoadShape`, `LoadErrors` and `HandleAgrees` (the gateway decides on exactly the
    configuration it loaded, and a refused load answers the check's error).

  The laws cover the core. The Go code around it, the providers and the database are not covered.
- **Holders of an app key.** An app key speaks for your backend: its holder names the user to charge,
  in the body's `user` or in `X-User-Id`. Never give one to an end user or ship it in a client. Give
  end users virtual keys.
- **The config file** (`provant.json`) and the files it names. Whoever can write them controls the
  gateway. `scripts/init.sh` creates `provant.json` and `.env` with mode 600 and `secrets/` with mode
  700. Run as root, it gives `provant.json` to uid 65532, the user the image runs as. Run as another
  user, it sets `PROVANT_UID` in `.env` to that user, and Compose runs the container as them.
- **The database.** Use a Postgres role for Provant alone, and TLS when it is not on the same host.
- **The reverse proxy, when `PROVANT_TRUST_PROXY=1`** (see [TLS](#tls-and-the-reverse-proxy)).

Not trusted: request bodies and headers, virtual keys and admin tokens until they match, provider
answers (a malformed one is an error), webhook receivers.

## Admin tokens

An admin token has an id, scopes and a secret:

```json
"admin_tokens": [
  {"id": "ops",     "scopes": ["read", "write"], "token_file": "/run/secrets/admin-ops.token"},
  {"id": "finance", "scopes": ["read"],          "token_sha256": "<sha256 of the secret, in hex>"},
  {"id": "prom",    "scopes": ["metrics"],       "token_file": "/run/secrets/metrics.token"}
]
```

- Scopes: `read` (GET routes, read MCP tools, `/metrics`), `write` (mutating routes and tools,
  reload), `metrics` (`/metrics` only). `write` does not imply `read`.
- The secret is given as `token_file` (a file holding it), `token_sha256` (only its hash, so the
  secret exists nowhere on the server; `printf %s "$SECRET" | sha256sum` prints it) or `token`
  (inline; for tests).
- `PROVANT_ADMIN_TOKENS_FILE` names a JSON list of the same objects, kept outside the config.
  `PROVANT_ADMIN_TOKEN` or `PROVANT_ADMIN_TOKEN_FILE` is a token with every scope and the id `admin`.
  `PROVANT_METRICS_TOKEN` has the `metrics` scope only and the id `metrics`.
- Every change writes an audit row with the operation, the values before and after, the token's id and
  the actor: `admin:<id>`, or `mcp` through the MCP server. The row is written after the change. If
  that write fails, the change stands and the failure is in the log only.

**To rotate a token**, write the new secret to its file, then send `SIGHUP` or
`POST /v1/admin/reload` to **every replica**. A replica accepts the old secret until it reloads. Check
that the answer says `"reloaded": true`: a file that is missing, empty or malformed refuses the
reload, and the old tokens stay in force. A token given in `PROVANT_ADMIN_TOKEN` or
`PROVANT_METRICS_TOKEN` itself changes only with a restart.

## App keys

- `scripts/init.sh` writes a random app key into `.env` as `PROVANT_APP_KEY` and does not print it.
  The example config names it as `"env:PROVANT_APP_KEY"`. An app key in the config may be
  `"env:NAME"` or `"file:PATH"`, read at start and at every reload.
- Provant refuses to start, and refuses a reload, when an app key or `virtual_key_route_key` is one
  published in this repository (`sk-app-mock` and the other example keys). The error names the config
  field, never the key.
- `PROVANT_ALLOW_EXAMPLE_KEYS=1` lifts that only on a loopback listen address, for a local try-out.

## What a client sees of the provider

A virtual model is a stable name, not a guarantee of anonymity. By default app and virtual keys may see
`X-Provant-Deployment`, message routing state and provider error details. `X-Provant-Cost` is for an
app key, not a virtual key. External authorization suppresses private accounting headers, replaces the
model with the authorized route and seals the continuation state: the route, and the `seal` of each part
of a `provant` block, which names who made it. In the clear they are refused. A [wire policy](HOOKS.md) can further
restrict the public fields, remove optional headers, alias IDs and replace provider errors. A final
catch-all rule is important: scrubbing credentials and addresses alone does not remove a product name.

These policies do not censor generated text or rewrite function arguments. They cannot certify the
contents of arbitrary fields a policy allows. Treat configured identity sources as an explicit data
release to the selected upstream. Only grant operators write access to the config and reload API.

## Virtual keys

- The secret is shown once, in the create or rotate answer. Lists, the audit log and the MCP tools
  show the id, name, prefix, expiry, limits and times.
- **The key is checked first**, before the body is read and before any user is looked up. Every
  unknown bearer gets the same 401 `invalid_api_key`, so the answer never tells whether a user exists.
  A revoked key gets 401 `key_revoked`, an expired one 401 `key_expired`.
- **Rotate** (`POST /v1/admin/keys/{id}/rotate`): the old secret stops working on every replica from
  the next request on. The id, name, expiry and limits stay. **Revoke** (`DELETE`): the row stays, so
  the spend by key stays readable.
- Give a key its own limits to cap what a leaked key can spend, and keys of automation an
  `expires_at`.
- User ids that start with `key:` are reserved for the keys' own limits: 400 `reserved_user_id`.

## Exporter keys

The billing exporters' keys (`PROVANT_EXPORT_STRIPE_KEY`, `PROVANT_EXPORT_METRONOME_KEY`) are read
once at start. Prefer the `_FILE` forms. They are sent only to the configured endpoint and are never
stored, logged or shown. Use a restricted Stripe key that may only write Billing Meter events. See
[EXPORT.md](EXPORT.md).

## Limits

Set these under `limits` in the config; every field is optional. Header size and the read and idle
timeouts are read at start, the others at every request, so a reload changes them.

| Field | Default | When exceeded |
|---|---|---|
| `max_body_bytes` | 33554432 (32 MiB) | 413 `request_too_large` |
| `max_header_bytes` | 65536 | 431 |
| `read_header_timeout_seconds` | 30 | connection closed |
| `read_timeout_seconds` | 120 | connection closed |
| `idle_timeout_seconds` | 120 | keep-alive connection closed |
| `liveness_only` | false | remove absolute generation deadlines only; leave `upstream_timeout_seconds` and `stream_max_seconds` absent or zero. Not for external reservations. A silent non-streaming peer may retain a connection until cancellation. |
| `upstream_timeout_seconds` | 600 | the attempt fails as `timeout`; the route falls back or answers 504 |
| `upstream_header_timeout_seconds` | 120 | a stream with no first byte: the attempt fails and the route falls back |
| `stream_idle_timeout_seconds` | 120 | a stream silent this long is cut |
| `stream_max_seconds` | 3600 | a stream is cut after this long |
| `max_streams_per_user` | 50 | 429 `streams_user` |
| `max_streams` | 10000 | 429 `streams_global` |
| `admin_rps`, `admin_burst` | 50, 100 | 429 `admin_rate`, per admin token |
| `auth_fail_max`, `auth_fail_window_seconds`, `auth_fail_block_seconds` | 10, 60, 60 | 429 `auth_failures`: ten failures from one address within a minute block it for a minute, whatever key it then sends |

Stream counts, admin rates and blocked addresses are kept per replica.

These bounds are environment variables:

| Variable | Default | When exceeded |
|---|---|---|
| `PROVANT_DB_TIMEOUT_MS` | 5000 | a database call of a request: 503 `store_unavailable`; a stream whose charge cannot commit ends with `charge_failed` |
| `PROVANT_MAX_UPSTREAM_BODY_MB` | 64 | a non-streamed provider answer: a failed attempt, fallback, else 502 `upstream_body_too_large` |
| `PROVANT_MAX_STREAM_LINE_MB` | 16 | one event of a provider's stream: a failed attempt before any content; after content the stream is cut |
| `PROVANT_MAX_STREAM_CONTENT_MB` | 32 | the content one stream forwards (text, reasoning, tool calls): the stream is cut and ends with the error event `stream_too_large`; `0` means no cap |

Plan limits (allowances, windows, balances) are separate: they answer 402 or 429 with their own
reason. A 429 with a known time sends `Retry-After`; a 402 has the time in `error.provant.resets_at`.

### A stream that is cut is still charged

Ending a stream early does not make its tokens free. Every stream that sent content is charged when
it ends: also when the client leaves, a timeout or a cap cuts it, the provider drops it, or the
gateway shuts down. The provider's counts win. A side the provider did not report is estimated:
input = ceil(request text bytes / bytes_per_token) and output = ceil(forwarded content bytes /
bytes_per_token), with the model's `bytes_per_token` (4 when absent) and the output at most the
request's token limit. The ledger record then says `"estimated": true` and names the
`estimated_parts`. A stream that ended before any content is not charged.

A usage count the core refuses (negative, fractional, `1e30`) is estimated the same way, so a
provider cannot make an answer free with a bad count. Watch `provant_estimated_charges_total{part}`: a
rate far above the share of streams cut early means a provider stopped reporting usage.

### A provider that streams without end

A stream's content is held in memory until the stream ends. `PROVANT_MAX_STREAM_CONTENT_MB` bounds
it. Over the cap the gateway closes the provider's connection, charges the stream like any cut stream
and ends the client's stream with the error event `stream_too_large`. The ledger row says `stream_end`
`too_large`, and `provant_streams_total{end="too_large"}` counts them. A steady rate of them from one
deployment is a provider to look at.

**The caps bound one stream, not the replica.** Memory use can be far above the content: under the
default caps a hostile provider can make one stream take 1 to 2 GiB. Set `max_streams` and the caps to
fit the replica's memory (see [Memory sizing](OPERATIONS.md#memory-sizing)). Do not set
`PROVANT_MAX_STREAM_CONTENT_MB=0` for providers you do not trust.

### A provider whose stream contradicts itself

An OpenAI Responses-format stream repeats its content in its closing event. If the text or the
tool-call arguments already forwarded differ from the closing event, the gateway ends the client's
stream with the error event `upstream_malformed` and charges it once, as a cut stream (laws
`SessionReadsBack` and `SessionContradicts`). So a provider cannot show a client one tool call and
bill or record another. The client has already received the contradicted content. Reasoning is not
compared.

## What is stored and shown

- **Database.** No prompt or answer is stored unless you enable [saved conversations](CONVERSATIONS.md)
  for a route. Those are encrypted with AES-GCM under a key you keep outside the database. Their ids,
  links, sizes and deadlines stay readable, and expiry does not remove them from backups. Labels, user
  ids and client request ids are stored as sent: put nothing in them that you would not keep in a
  ledger.
- **Logs** are JSON lines with named fields: request id, user, route, deployment, status, timings,
  cost and charge. No request or answer body is logged at any level.
- **Metric labels** are names from the config or fixed words. A route the config does not have is
  counted as `other`.
- **Error answers** are built by the gateway. A provider's answer body is never passed through. Its
  error message is, after configured secrets, the providers' hosts and project ids, and every URL and
  network address are taken out. As a safety net, a message that contains the text of a database or
  socket error is replaced by a generic one. A provider's message can still quote the client's own request
  back to that client.
- **Database errors** go to the log. The client gets 503 `store_unavailable`.

## TLS and the reverse proxy

**Behind a reverse proxy (recommended).** Terminate TLS at nginx, Caddy, Traefik or a cloud load
balancer, and bind Provant to a private address (`PROVANT_BIND=127.0.0.1` in compose, the default).
Pass streams through unbuffered:

```nginx
location / {
  proxy_pass http://127.0.0.1:8096;
  proxy_http_version 1.1;
  proxy_buffering off;
  proxy_read_timeout 3600s;
  proxy_set_header X-Forwarded-For $remote_addr;
}
```

**Set `PROVANT_TRUST_PROXY=1` when the proxy overwrites `X-Forwarded-For`**, as above. Without it
every client has the proxy's address, and ten requests with a bad key from one client block all of
them for a minute. With it and a proxy that passes the client's own header on, a client can choose its address
and avoid the block. In compose, add the variable to the service's `environment`.

**Built in.** Give `tls.cert_file` and `tls.key_file` in the config, or `PROVANT_TLS_CERT` and
`PROVANT_TLS_KEY`. Provant then serves HTTPS only, TLS 1.2 or later. The files are read at start, so a
renewed certificate needs a restart.

**Keep `/metrics` private.** Scrape it with a `metrics` token, or serve it on `PROVANT_METRICS_LISTEN`
bound to a private address. That listener asks for no token, and with `PROVANT_PPROF=1` it also serves
Go's `/debug/pprof/`.

## Checks in CI

CI runs `gofmt`, `go vet`, `go mod tidy -diff`, `staticcheck`, `govulncheck` and the test suite on
SQLite and Postgres for every push and pull request, and a weekly job checks the core's proofs.

## Reporting a vulnerability

See [SECURITY.md](../SECURITY.md).
