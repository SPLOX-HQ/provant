# Billing export

Turn usage into invoices without writing a metering pipeline. Provant sends every charged answer to Stripe or
Metronome, or hands the ledger to your own system.

- **The same numbers everywhere.** Events are rows of the ledger, so an invoice and the gateway agree.
- **Safe to repeat.** Each event has a unique id, by which a provider recognises a repeat.
- **Goes on where it stopped.** Each exporter has its own saved position, also after a restart.
- **No silent gaps.** An event that cannot be sent is recorded with its reason, and you can send it again.
- **You decide when it starts.** Nothing leaves the gateway until you set an exporter's key.

| Part | What it is |
|---|---|
| `GET /v1/admin/usage/export` | The generic export: ledger events after a cursor, with the next cursor. |
| Stripe exporter | Runs in the background and sends one Billing Meter event per ledger event. |
| Metronome exporter | Runs in the background and sends batches of up to 100 events. |
| Customer mapping | A user's customer id in each billing system, set by the admin API. |
| Status and reset | Admin operations, and metrics on `/metrics`. |

The Stripe and Metronome exporters are [Beta](REFERENCE.md): compare the provider's totals with
the ledger before you invoice from them.

## The events

An event is one row of the ledger, which holds one row per charged answer. The export computes no
amount of its own. What it sends is an amount string of the ledger, an integer field of the ledger
(tokens, requests), or a whole number the core derives from them.

| Field | Meaning |
|---|---|
| `id` | The ledger event id: Provant's own request id (`req_...`), unique in the ledger. Providers drop repeats by it. |
| `client_request_id` | The client's `X-Request-Id`, as sent (`""` when none). Informational: it never deduplicates. |
| `seq` | The position in the export order. |
| `time` | Unix seconds of the charge. |
| `user`, `key_id`, `plan`, `account` | Who was charged; `key_id` is the virtual key (null for an app key). |
| `route`, `deployment`, `model` | What answered. |
| `tokens` | `input`, `cache_read`, `cache_write`, `output`, `reasoning`, `total` (integers). |
| `images` | An integer. |
| `cost`, `charge` | `{"num", "den"}`: exact fractions, as the ledger stores them (cost in USD, charge in `unit`). |
| `unit` | The billing unit of the charge. |
| `pricing` | Optional [price book snapshot](SETTLEMENT.md): `pricing_version`, `amounts`, and, for an external wallet, `account`, optional `attributes` and why the call is not debited, `review` or `cancelled`. Reserved mode includes `book` and `reserved`. With `policy: postpaid` both are absent: the receiver owns the funding decision. `charge` in that mode counts requests; it is **not** a second monetary amount. The snapshot is not an acknowledgement from the wallet. Do not bill it again. |
| `stream`, `labels` | Whether the answer was streamed; its labels. |
| `estimated`, `estimated_parts` | Present only when a part of the charge is an estimate because the provider did not report it: `true`, and the parts, `["input"]`, `["output"]` or `["input", "output"]`. |
| `stream_end` | Present only for a streamed answer: `clean`, `cut` (the client left, a timeout, or the provider dropped it) or `too_large` (its content went over `PROVANT_MAX_STREAM_CONTENT_MB` and the gateway cut it). |

An estimated charge is exported like any other. Its tokens are ceil(request text bytes /
bytes_per_token) for the input and ceil(forwarded content bytes / bytes_per_token) for the output.
Every stream that sent content is charged when it ends, however it ended. A stream that ended
before any content is not charged and has no event.

The amounts come from the core, under its laws ([core/docs/LAWS.md](../core/docs/LAWS.md)):
`ChargeAmount` for the cost and the price of each charge, `StepLocal` and `CountersAreSums` for the ledger rows and
the counters built from them, `ReportSums` and `MergeIsConcat` for the spend report over the same
rows.

## The cursor

`GET /v1/admin/usage/export?since=<cursor>&limit=<n>` answers

```json
{"object": "list", "data": [], "next_cursor": "0", "has_more": false}
```

It needs the admin `read` scope and is also the MCP tool `export_usage`. An empty `since` means the
start. `limit` is 1 to 1000 (default 100). Anything else is a 400. Pass `next_cursor` back as
`since` to continue.

The same cursor always returns the same events, with new ones added at the end. Paging from the
start gives every event exactly once. A page never runs past a row that is still being written: on
Postgres each call takes a short `SHARE` lock of the ledger, which waits for the writing
transactions in flight.

## The exporters

An exporter runs in each Provant process that has its key, every
`PROVANT_EXPORT_INTERVAL_SECONDS` (default 10). Each run:

1. takes the exporter's lease in the database, so that one replica exports at a time;
2. reads the events after its cursor, in pages of `PROVANT_EXPORT_BATCH` (default 100; Metronome at
   most 100);
3. finds each event's customer and value, in ledger order; an event without one is
   [skipped](#skips);
4. sends the events: Stripe one call per event, up to `PROVANT_EXPORT_STRIPE_CONCURRENCY` at once
   (default 16); Metronome one call per page;
5. after every page, commits the cursor with the counts, the skips and the carries in one
   transaction, and renews the lease.

A 429, a 5xx or a network error is retried up to 6 times with exponential backoff: 0.5 s,
doubling, at most 60 s. `Retry-After` is honoured up to 60 s. If the call still fails, the run stops
and the next run starts again from the cursor.

Stripe events go out at about `concurrency / round trip` a second: 16 calls in flight and a 100 ms
round trip give about 160 events a second. Raise `PROVANT_EXPORT_STRIPE_CONCURRENCY` if the lag
keeps growing.

### Delivery is at least once

The cursor moves only over events that are done: accepted, refused for good, skipped or carried.
After a crash, or when an event keeps failing, the next run sends everything after the cursor
again, with the same ids and the same values. That can include later events the provider had already
accepted, because Stripe calls run concurrently.

The provider is expected to drop the repeats by the ledger event id: Stripe's `identifier`,
Metronome's `transaction_id`. For Stripe the header `Idempotency-Key` holds it too, as `provant-<id>`.
A provider remembers an id for a limited time only: Stripe for 24 hours, at the time of writing. Check
its documentation before you send older events again (see [Reset](#reset)).

### The lease

A lease ends when its run ends, or `3 × interval + 60` seconds after its last renewal if the process
died. Another replica then continues from the cursor. A run that finds its lease taken stops, and
`provant_export_lease_lost_total` counts it. At most the calls it had in flight are sent twice.

### Whole units and the carry (Stripe `cost_cents` and `credits`)

A cost in cents or a charge in credits is an exact fraction: a cheap request may cost 3/8 cent. The
exporter sends whole units and keeps the rest. For each event it takes the amount plus the
customer's **carry**, sends the whole part, and stores the remainder as the new carry. By the law
`MeterValueExact` nothing is lost or invented: over a customer's events, the values sent are the
exact sum rounded down. Eight events of 3/8 cent send 3 cents, one at the 3rd, 6th and 8th event.

- An event whose value is 0 is not sent. Its amount stays in the carry, and the event counts as
  `carried`.
- Carries are stored per customer and meter, in the same transaction as the cursor, so a run that
  starts again after a crash computes the same values.
- A new `PROVANT_EXPORT_STRIPE_METER` starts new carries.

### Skips

An event that cannot be sent is recorded with its reason, counted as `skipped` and passed by the
cursor. It is **not** sent later by itself.

| Reason | Meaning | What to do |
|---|---|---|
| `no_customer` | The event's user has no customer id for this exporter. | Map the user, then [reset](#reset) the cursor to before the event. |
| `unit_not_credits` | Stripe `credits`: the billing unit of the event is not credits. | Use another `PROVANT_EXPORT_STRIPE_VALUE`. |
| `refused: <status> <message>` | The provider refused the call for good (a 4xx other than 401, 403 and 429). | Fix the cause (a meter name, a customer id), then [reset](#reset) the cursor. |

Metronome takes a page per call, so one refusal skips every event of that page.

A 401 or 403 means a wrong exporter key and skips nothing: the run stops, the cursor stays, and the
error is in the exporter's status. Fix the key and restart the gateway.

### Reset

`POST /v1/admin/exporters/{stripe|metronome}/reset` with `{"cursor": "<seq>"}` moves the cursor. Every
event after it is sent again, and the skips after it are tried again. `"0"` replays the whole
ledger.

**A reset can bill a customer twice.** Check two things first:

- **The provider must still remember the events.** Past its limit (24 hours for Stripe, at the time of
  writing) it can count a repeat as new usage. Send older events again only to a meter you are
  rebuilding.
- **With `cost_cents` and `credits`, reset only to `"0"`.** A reset starts every carry again at 0.
  Replayed from the start with the same meter, a customer's events get the values they had the first
  time. Replayed from the middle, a whole unit can fall on another event, one Stripe has not seen,
  and Stripe counts it as new usage. The same happens when you map another user to a customer id
  already in use and replay.

If a reset is not safe, read the missing events from `GET /v1/admin/usage/export` and bill them
yourself. To avoid the question, map each user before their first request.

## Stripe Billing Meters

`POST {PROVANT_EXPORT_STRIPE_URL}/v1/billing/meter_events`, form-encoded, with
`Authorization: Bearer <key>`:

| Field | Value |
|---|---|
| `event_name` | `PROVANT_EXPORT_STRIPE_METER` |
| `identifier` | the ledger event id |
| `timestamp` | the event's time |
| `payload[stripe_customer_id]` | the user's `stripe` customer id |
| `payload[value]` | an integer string, by `PROVANT_EXPORT_STRIPE_VALUE` (below) |
| `payload[estimated_parts]` | only for an estimated charge: `input`, `output` or `input,output` |

| `PROVANT_EXPORT_STRIPE_VALUE` | Value |
|---|---|
| `tokens` (default) | the event's total tokens |
| `requests` | `1` per event |
| `cost_cents` | the cost in whole US cents, with the customer's carry; 0 is carried, not sent |
| `credits` | the charge in whole credits, with the customer's carry; an event in another unit is skipped |

## Metronome

`POST {PROVANT_EXPORT_METRONOME_URL}/v1/ingest`, a JSON array of up to 100 events, with
`Authorization: Bearer <key>`:

```json
{"transaction_id": "<ledger event id>", "customer_id": "<the user's metronome id>",
 "event_type": "<PROVANT_EXPORT_METRONOME_EVENT_TYPE>", "timestamp": "2026-12-12T10:00:00Z",
 "properties": {"user": "alice", "key_id": "key_…", "plan": "pro", "route": "default",
   "deployment": "…", "model": "…", "input_tokens": "1200", "output_tokens": "50", "tokens": "1250",
   "cache_read_tokens": "0", "cache_write_tokens": "0", "reasoning_tokens": "0", "images": "0",
   "cost_num": "3", "cost_den": "2500", "charge_num": "9", "charge_den": "20", "unit": "{\"credits\":…}"}}
```

Every amount is a string copied from the ledger. A billable metric can sum the token properties, or
divide `charge_num` by `charge_den`. An estimated charge also carries `"estimated_parts"`: `"input"`,
`"output"` or `"input,output"`.

## Configuration

| Variable | Default | Meaning |
|---|---|---|
| `PROVANT_EXPORT_STRIPE_KEY` (or `_FILE`) | unset: off | The Stripe secret key. A restricted key that may write Billing Meter events is enough. |
| `PROVANT_EXPORT_STRIPE_METER` | required with the key | The meter's `event_name`. |
| `PROVANT_EXPORT_STRIPE_VALUE` | `tokens` | `tokens`, `requests`, `cost_cents` or `credits`. |
| `PROVANT_EXPORT_STRIPE_URL` | `https://api.stripe.com` | The API base. |
| `PROVANT_EXPORT_STRIPE_CONCURRENCY` | `16` | Stripe calls in flight at once. |
| `PROVANT_EXPORT_METRONOME_KEY` (or `_FILE`) | unset: off | The Metronome API token. |
| `PROVANT_EXPORT_METRONOME_EVENT_TYPE` | `provant_usage` | The events' `event_type`. |
| `PROVANT_EXPORT_METRONOME_URL` | `https://api.metronome.com` | The API base. |
| `PROVANT_EXPORT_INTERVAL_SECONDS` | `10` | Time between runs. |
| `PROVANT_EXPORT_BATCH` | `100` | Events per page (Metronome: per call, at most 100). |

The keys are read once, at start, from the environment or a file. They are never written to the
database, a log line, `/metrics`, an admin answer or the audit log. The status shows the endpoint's
host only.

## Customer mapping

`PUT /v1/admin/users/{id}/billing_customers` with `{"stripe": "cus_…", "metronome": "…"}` sets a
user's customer ids. A null or `""` removes one; a missing member keeps it. `GET` on the same path
reads them. The MCP tools are `set_billing_customers` and `get_billing_customers`. A change is
written to the audit log.

## Status and metrics

| Operation | Route | MCP tool |
|---|---|---|
| All exporters | `GET /v1/admin/exporters` | `list_exporters` |
| One exporter | `GET /v1/admin/exporters/{stripe\|metronome}` | `get_exporter` |
| Reset a cursor (audited) | `POST /v1/admin/exporters/{stripe\|metronome}/reset` | `reset_exporter` |

The status has `enabled`, `cursor`, `lag` (ledger positions between the cursor and the end of the
committed ledger), `last_success_at`, `last_error`, `last_error_at`, the counts `exported` and
`skipped` (events) and `failed` (runs that stopped on an error), the 50 newest skips
(`recent_skips`), the configuration without the key, and for `cost_cents` and `credits` the
`carries`.

| Metric | Meaning |
|---|---|
| `provant_export_events_total{exporter, result}` | Events by result: `exported`, `skipped`, `carried`, and `failed` (one per event for each attempt that was retried). |
| `provant_export_lag_events{exporter}` | Ledger positions between the cursor and the end of the committed ledger. |
| `provant_export_last_success_timestamp_seconds{exporter}` | The last cursor commit. |
| `provant_export_lease_lost_total{exporter}` | Runs that stopped because another replica had taken the lease. |

Alert on a lag that grows for longer than a few intervals. It catches every cause, including a wrong
key, which is not retried and so does not count as `failed`.
