# Provant reference

Provant lets you sell AI to your own customers and know, for every answer, what it cost you and what you
earned. Your clients keep the OpenAI SDK. Provant identifies the customer, holds them to their plan, sends the
request to a provider and writes one ledger row with both amounts.

New here? Start with the [quickstart](../README.md#quickstart). This page explains every setting, header and
endpoint.

- [Connect a client](#connect-a-client)
- [Telling end users apart](#telling-end-users-apart)
- [What happens to a request](#what-happens-to-a-request): request ids, retries, request members,
  reasoning effort, prompt caching
- [Streams and estimates](#streams-and-estimates)
- [Response headers](#response-headers) and [Errors](#errors)
- [Client endpoints](#client-endpoints)
- [Virtual keys](#virtual-keys)
- [Admin API](#admin-api)
- [Wire hooks](HOOKS.md)
- [Webhooks](#webhooks)
- [Configuration](#configuration)
- [Providers](#providers)
- [The core](#the-core) and [its proofs](#what-is-proved)
- [Several replicas on one Postgres](#several-replicas-on-one-postgres)
- [SQLite](#sqlite), [Storage](#storage) and [Tests](#tests)
- [Limits](#limits)

Other pages: [operations](OPERATIONS.md), [security](SECURITY.md), [billing export](EXPORT.md),
[load](LOAD.md), [saved conversations](CONVERSATIONS.md).

## Connect a client

Change two settings of the OpenAI SDK: the base URL and the API key. The `model` you send is the name
of a **route** in the configuration (`default` and `cheap` in the example). The key is an app key from
`config.keys`, or a user's [virtual key](#virtual-keys).

<!-- readme-test: sdk -->
```python
import os
from openai import OpenAI

port = os.environ.get("PROVANT_PORT", "8096")
client = OpenAI(base_url=f"http://localhost:{port}/v1", api_key=os.environ["PROVANT_APP_KEY"])

r = client.chat.completions.create(model="default", user="alice",
                                   messages=[{"role": "user", "content": "Hello"}])
print(r.choices[0].message.content)
```

```js
import OpenAI from "openai";
const client = new OpenAI({ baseURL: "http://localhost:8096/v1", apiKey: process.env.PROVANT_APP_KEY });

const r = await client.chat.completions.create({ model: "default", user: "alice",
  messages: [{ role: "user", content: "Hello" }] });
```

`scripts/init-env.sh` writes `.env` with random values for `PROVANT_APP_KEY` (`sk-app-` and 48 hex
digits), `PROVANT_ADMIN_TOKEN` and the other secrets, and prints none of them. Load them into your
shell with `set -a; . ./.env; set +a`. The configuration files hold no key: they refer to it as
`"env:PROVANT_APP_KEY"`.

Provant refuses to start, or to reload, with an app key that is published in this repository
(`sk-app-change-me`, for example), because anyone can read it. `PROVANT_ALLOW_EXAMPLE_KEYS=1` allows
such a key for local tests, and only when Provant listens on a loopback address.

### Start with real providers

1. Copy `provant.example.json` to `provant.json`.
2. Put one key per provider into `secrets/`: `secrets/anthropic.key` and `secrets/openrouter.key` for the
   example.
3. Run `./scripts/init-env.sh`, then `docker compose up -d`. It builds the image from source, unless
   `PROVANT_IMAGE` names a published one and you add `--no-build`.

The container runs as user 65532, which must be able to read these files; `PROVANT_UID` sets another user. If
you have the [build tools](../CONTRIBUTING.md#build), `./scripts/init.sh` creates the files for you.

## Telling end users apart

Provant authenticates a request before it looks at anything else. The bearer must be an app key of the
configuration or a valid virtual key. Any other request gets 401, whatever user, header or body it
carries, and counts toward the block on its address (`limits.auth_fail_max`).

An authenticated request belongs to one end user, found in this order:

| How | Example | Notes |
|---|---|---|
| Virtual key | `Authorization: Bearer sk-u-…` | The key is bound to its user; the client cannot name another one. |
| OpenAI `user` field | `"user": "alice"` | With an app key. |
| Header | `X-User-Id: alice` | With an app key, when the body has no `user`. |
| Default | `default_user` in the configuration | Optional. Used when a request names nobody. |

A user the gateway does not know is held to `billing.default_plan`. Without a default plan the request
gets 403 `unknown_user`. A frozen user or account gets 403 `frozen`.

Without `default_user`, all requests that name nobody count as one user with an empty id, on the default
plan: they share its limits, and their ledger rows have `"user": ""`.

**Labels.** Send `X-Label-<name>: value` headers (`X-Label-Team`, `X-Label-Project`), or put the labels
in the body's `metadata` object. Labels are stored with the ledger row and reports can group by them. A
header wins over a `metadata` member of the same name, and header names are lower-cased. `metadata` is
not sent to the provider.

**Accepted values.** They are checked before the request is admitted, and `GET /v1/models` checks the
same headers.

| Value | Rule | Error (400) |
|---|---|---|
| label name | 1 to 64 of `A-Z a-z 0-9 _ . : -` | `invalid_label` |
| label value | at most 256 bytes of UTF-8, no control characters | `invalid_label` |
| `user`, `X-User-Id` | as a label value; ids that start with `key:` are reserved | `invalid_user`; `reserved_user_id` |
| `X-Request-Id` | as a label value | `invalid_request_id` |
| `Idempotency-Key` | as a label value | `invalid_idempotency_key` |

## What happens to a request

1. **Admission.** The [core](#the-core) checks the request against the user's plan, account and key: the
   windows, the balance, and the requests and tokens charged in the last 60 seconds. A refusal names the
   limit and its reset time in `error.provant` and fires the `request.refused` webhook. Nothing is sent to a
   provider and nothing is charged.
2. **Routing.** The core picks a deployment by the route's strategy, translates the request into that
   provider's format and the answer back into the client's. When an attempt fails, the route's `on` and
   `retries` decide whether another one follows ([Routes](#routes)).
3. **Health.** The outcome of each attempt is stored in the database, so every replica avoids a failing
   deployment. A missing answer, a 408, a 429 and any 5xx count as failures. Other answers, such as 400
   or 403, do not: one client's bad request never pauses a deployment for everyone.
4. **Charge.** The core computes the cost and the charge from the provider's usage. The ledger row, the
   counters, the balance and the webhooks are then written in one database transaction. An attempt that
   produced no answer is not charged.

A route can also downgrade instead of refusing. In the example configuration, `default` sends a user who
has used 80% of the `5h` window to a cheaper deployment, and goes on doing so after 100%. On a route with a
`budget` condition, the limit that the condition reads no longer refuses a request by itself. Other limits,
`rpm`, `tpm` and a prepaid balance still do.

When a deployment is paused, routing goes on to the next branch, whatever that one costs. So the example puts
the expensive branch behind a condition of its own, `{"not": {"budget": {…, "reached": true}}}`. A user over
the limit is then refused with 402 when the cheap deployment is down, not served by the expensive one.

### Request ids

Provant makes up an id for every request (`req_…`), returns it in `X-Request-Id` and uses it as the
ledger key. Your own `X-Request-Id` is stored beside it as `client_request_id`. It never deduplicates
anything: two answers are two charges.

The id of a reply is `chatcmpl-<X-Request-Id>`, or `resp_<X-Request-Id>` on `/v1/responses`. An answer
passed through from a Responses target keeps the provider's id by default. A stateless route may
replace it with a [wire hook](HOOKS.md). Saved conversation handles remain authoritative.

### Idempotent retries

Send `Idempotency-Key: <key>` with a request to `/v1/chat/completions`, `/v1/responses` or
`/v1/embeddings`, and a retry is not served twice. The key belongs to the user and is kept for
`PROVANT_IDEMPOTENCY_TTL_S` seconds (default 86400), shared by all replicas. An active postpaid
admission or a settlement awaiting manual review keeps its key even past this deadline.

A second request with the same key gets 409 `idempotency_key_reused`, while the first is running and
after it has finished. It is not sent to a provider and not charged. The answer itself is not stored:
`error.provant.original_request_id` names the first request, whose charge you can read with
`GET /v1/admin/ledger/{request_id}`. The key stays used when the first request failed: to try again, send a
new one.

### Request members

Each member of the request is translated into the provider's format or refused by name: 400
`unsupported_for_target`, with the member in `error.param`, before anything is sent or charged. Provant
does not drop a member silently, except the cache hints [below](#prompt-caching-and-usage). A member that
asks for nothing (`null`, `"n": 1`, `"logprobs": false`, an empty `stop`) is accepted.

- `n` above 1 is refused for every provider.
- When a request gives both `max_tokens` and `max_completion_tokens`, the smaller one is used.
- `user` and `safety_identifier` must not name two different people.
- The provider is told who the end user is when its format has a field for it: `user` for `chat/*` and
  `responses/xai`, `safety_identifier` for the other `responses/*`, `metadata.user_id` for
  `anthropic/anthropic`. It gets the `user` or `safety_identifier` of the body, or the user of the virtual
  key. An id from `X-User-Id` or `default_user` stays in Provant.
- A refusal is final. If the chosen deployment cannot carry the request, the route does not try another
  one, so give a mixed route only the members all its targets support.

[What each format cannot carry](#what-each-format-cannot-carry) lists the refused members.

### Chat history

For history sent to `/v1/chat/completions`, each message has `role` and may have `content`.
A tool result uses `tool_call_id`. System and developer messages may carry `provant` for clearing
an instruction. An assistant message may also have `tool_calls`, `provant`, `reasoning_content`
and `reasoning`. An unrecognised message field is refused with its path in `error.param`.
`name`, and an assistant's `annotations` and `refusal`, are display metadata and are not sent on.
Use `content` for anything the next model must read. Legacy `function_call` and `audio` placeholders
are accepted only when null. This list applies to the message itself, not to nested objects.

When `provant` is present its ordered parts are authoritative. Otherwise the two reasoning fields
are aliases for one unsigned string. Null and empty strings count as absent. Equal strings are
read once, different nonempty strings or other types give a 400. A client can return a reasoning-only
message with `content: null`. This does not create a signature or make the text trusted.

### Function tools

Use `tools[i].function.strict` on Chat Completions and `tools[i].strict` on Responses. The value
must be `true` or `false`, not a string, number or `null`. Omitting it keeps the previous default:
translated requests to Responses send `false`; pass-through requests leave the flag out.

- Chat, Mistral, Responses, Anthropic Messages and Bedrock Converse carry the flag per tool.
- Cohere and Gemini have a single setting. When all tools request `true`, Provant sets Cohere's
  `strict_tools` or uses Gemini's validated mode for automatic choice. A forced choice stays forced.
  Mixing `true` with `false` or an omitted flag is refused with 400 `unsupported_for_target`.
- Ollama refuses `true` with the same error. `false` or omission does not prevent a provider switch.

Provant requests enforcement; support depends on the endpoint, model and schema. Validate arguments
before running a tool. Changing `strict`, even between omission and `false`, changes the history to
which reasoning is bound.

### Reasoning effort and output limits

Clients choose a reasoning effort with `reasoning_effort` (Chat Completions) or `reasoning.effort`
(Responses): `none`, `minimal`, `low`, `medium`, `high`, `xhigh` or `max`. A model's `efforts` maps these
names to the text its provider expects:

```json
"efforts": {"low": "low", "medium": "medium", "high": "high"}
```

- **The first entry is the default.** A request without an effort uses it. With the map above, a plain
  request reasons at `low`; put `"none"` first if it should not reason.
- An effort that is not in the map is refused: 400 with `error.provant.class` `unsupported_feature`. Only a
  request [passed through](#post-v1responses) to a Responses deployment keeps the client's effort unchecked.
- **A model that does not reason needs no `efforts`:** set `"reasoning": false` in its capabilities. Nothing about
  reasoning is sent, and a request that names an effort other than `none` is refused. A model with
  `"reasoning": true` needs at least one entry.
- An empty text sends nothing for that level: with `"none": ""` first, plain requests go out without a word
  about reasoning, and the provider's own default applies.
- On `anthropic/*` an effort turns on adaptive thinking. A model without it, Claude Haiku 4.5 for example,
  refuses such a request: set `"reasoning": false` for it.
- On `bedrock_converse` only `none` works: any other effort is refused with 400 `unsupported_feature`. Set
  `"reasoning": false` there.

The output limit is optional for the client. When a request gives none, Anthropic formats, which require
one, get the model's `capabilities.max_output`; other formats get no limit, and the provider's own default
applies. `max_output` is not a cap: a larger `max_tokens` from the client is sent on as it is.

### System instructions inside a conversation

You can send a `system` or `developer` message after the first turn:

| Format | What the provider gets |
|---|---|
| Chat Completions, Responses, Cohere, Mistral, Ollama | the message where the client put it |
| `anthropic/*` | a system message, moved to just before the next answer |
| `gemini/*` | a marked text part in the user's turn, without the priority of a system instruction |
| `bedrock_converse`, `gemini_interactions` | nothing: the request is refused with 400 |

`anthropic/*` and `gemini/*` need a user message or a tool result next to the instruction. They refuse one that
directly follows an answer and ends the conversation, with 400.

If your client moves such an instruction to the end of the conversation with every request, see
[`request_tail`](CONVERSATIONS.md#stateless-clients-with-a-moving-instruction).

### Prompt caching and usage

On `anthropic/anthropic` Provant asks for
[automatic prompt caching](https://platform.claude.com/docs/en/build-with-claude/prompt-caching#automatic-caching),
unless the request already contains `cache_control`. It does not do this for the other hosts of the
Messages format. The provider decides about hits, minimum length and retention. Cache writes can cost more
than plain input, so set the model's `cache_write` and `cache_read` prices.

`prompt_cache_key` and `prompt_cache_retention` on `/v1/responses` reach a Responses target. For any other
target they are accepted and have no effect.

The usage a client reads has OpenAI's meaning. `prompt_tokens` includes cache reads and writes, with the
reads also in `prompt_tokens_details.cached_tokens`; `completion_tokens` includes reasoning, also in
`completion_tokens_details.reasoning_tokens`. On `/v1/responses` the fields are `input_tokens` and
`input_tokens_details.cached_tokens`. The ledger keeps every count apart, cache writes included.

## Streams and estimates

A stream sends its headers before the answer exists. They hold the deployment, the user, and the limit and
balance as they were before the request. The cost and the charge are in the ledger, the reports and the
`usage.recorded` webhook. The stream itself carries a usage chunk when the request sets
`"stream_options": {"include_usage": true}`.

The last event (`data: [DONE]`, or `response.completed` on `/v1/responses`) is written only after the
charge is committed, and nothing follows it. If the charge cannot be committed, the stream ends with an error event with code
`charge_failed` instead.

**A broken stream ends with an error event.** When a provider fails or breaks off in the middle of an
answer, the last event has an `error` object, and there is no `[DONE]` and no `response.completed`. Its text
is cleaned as [every error message](#errors) is.

**What is charged.** Every stream that sent content is charged, once, when it ends: complete, cut by the
client, by the provider, by a timeout or by a size cap. A stream that ended before any content is not
charged. It counts as a failed attempt, and the route can try its next target when `on` contains
`stream_interrupted`.

**Estimates.** The provider's own counts are used when it reports them. When usage is missing or invalid,
streamed or not, the answer is still charged, by an estimate:

- input = ceil(request text bytes / bytes_per_token), counting the texts of the messages. Tool definitions and
  images add nothing;
- output = ceil(forwarded content bytes / bytes_per_token), at most the output limit the request asked for;
- an estimated part has no reasoning or cache counts. `bytes_per_token` is a setting of the model,
  4 by default.

An estimated charge is marked wherever it appears: `estimated` and `estimated_parts` (`input`, `output` or
both) in the ledger row, the export and the webhook, and the `X-Provant-Charge-Estimated` header.

**Size caps.** A stream forwards at most `PROVANT_MAX_STREAM_CONTENT_MB` of content (default 32 MiB; `0`
means no cap). Above it Provant closes the provider's connection, charges what was sent and ends the
stream with an error event with code `stream_too_large`. One line of a provider's stream may have at most
`PROVANT_MAX_STREAM_LINE_MB` (default 16). A longer line fails the attempt with 502 `upstream_body_too_large`;
after some content it cuts the stream, which is charged. The caps protect the gateway's memory, see
[Limits](#limits).

The ledger row's `stream_end` says how the stream ended: `clean`, `cut` (by the client, the provider or a
timeout) or `too_large`.

## Response headers

| Header | Meaning |
|---|---|
| `X-Request-Id` | Provant's id of this request, the ledger key |
| `X-Provant-Deployment` | the deployment that answered |
| `X-Provant-Replay-Status` | [Chat transcript replay](CONVERSATIONS.md#chat-sdk-replay) only: `new`, `hit`, `miss`, `mismatch` or `invalid` |
| `X-Provant-User` | the user the request was attributed to |
| `X-Provant-Cost` | what this answer cost you, in USD; not sent to a virtual key |
| `X-Provant-Charge`, `X-Provant-Charge-Unit` | what the user is charged, and the unit: `credits`, `usd`, `tokens` or `requests` |
| `X-Provant-Charge-Estimated` | the estimated parts: `input`, `output` or `input,output`; absent when nothing was estimated |
| `X-Provant-Charged` | `false` when the ledger already had this request, so it was not charged again; otherwise absent |
| `X-Provant-Limit-Name`, `X-Provant-Limit-Remaining`, `X-Provant-Limit-Reset` | the tightest window: its name (`user:5h`), what is left, and when it resets (Unix seconds) |
| `X-Provant-Limit-Scope` | `key` when a limit of the virtual key refused the request |
| `X-Provant-Balance-Remaining` | the balance after this charge, on prepaid plans |

Amounts are exact: a whole number (`100`) or a fraction (`3/800`), never a rounded decimal. What is left can
be negative after a downgrade. A stream has no cost or charge headers.

## Errors

The default shape is the same on every endpoint. A configured [wire hook](HOOKS.md) may
replace a final upstream error on a generation endpoint, not a local refusal or an admin error.

```json
{"error": {"message": "…", "type": "invalid_request_error", "param": null, "code": "request_too_large",
           "provant": {"class": "request_too_large", "origin": "gateway"}}}
```

`code` can be `null`. `provant` holds what OpenAI's shape has no place for: `class` (the kind of failure),
`origin` (`provider` when the provider failed or did not answer, else `gateway`), `retryable`, `rule`, `limit`
and `resets_at` (Unix seconds).

| Status | `type` | Causes and codes |
|---|---|---|
| 400 | `invalid_request_error` | a malformed request; `invalid_label`, `invalid_user`, `invalid_request_id`, `invalid_idempotency_key`; `reserved_user_id`; `unsupported_for_target` |
| 401 | `authentication_error` | `key_revoked`, `key_expired`; `invalid_api_key`, whose `type` is `invalid_request_error` as in OpenAI's API; the provider's 401 |
| 402 | `permission_error` | `limit_reached`, `balance_exhausted` |
| 403 | `permission_error` | `unknown_user`, `frozen`, `plan_unknown`, `route_not_in_plan`, `route_not_in_key`; the provider's 403 |
| 404 | `not_found_error` | an unknown route; `unknown_path`; the provider's 404 |
| 409 | `invalid_request_error` | `idempotency_key_reused` |
| 413 | `invalid_request_error` | `request_too_large` (`limits.max_body_bytes`); the provider's 413 |
| 429 | `rate_limit_error` | `rpm_reached`, `tpm_reached`; `streams_user`, `streams_global`; `auth_failures`; the provider's 429 or 402 |
| 500 | `server_error` | `internal_error`, whose cause is only in the log; the provider's 500 or 502 |
| 502 | `server_error` | no usable answer from the provider: `upstream_unreachable`, `upstream_reset`, `upstream_malformed`, `upstream_empty`, `upstream_body_too_large`; a redirect, which is never followed |
| 503 | `server_error` | no deployment of the route fits the request, or all are paused (`class` `no_target`); `store_unavailable`; the provider's 503 or 529 |
| 504 | `server_error` | the provider did not answer in time, or answered 408 or 504 |

- `Retry-After` is set on a 429 or 503 when Provant knows a time: for a rate limit, for a provider that sent
  one, and for paused deployments. A 402 has the time in `error.provant.resets_at` instead.
- `auth_failures` blocks the address, not the key: after too many bad keys, good keys from the same address
  are refused as well until the block ends.
- When the database does not answer, a request is refused with 503. It is never served uncharged.
- **Errors of the provider** have `code` `null`, and the provider's message in `error.message`, with your
  configured keys, URLs and project ids removed. A 401 or 403 of this kind usually means that the provider
  refused the key in `secrets`, not that the client's key is wrong.
- An error inside a stream can carry the class as its `type`, `stream_interrupted` for example.
- **A provider's error inside a stream** can give its HTTP status as a numeric `error.code`, as OpenRouter
  does. Before any content reaches the client, 429 (`rate_limited`), 504 (`timeout`) and 400 (`invalid_request`)
  follow the same `on` and `retries` rules as HTTP errors. A known error type takes precedence. Without a
  known type, string code or status, the error is `server_error` (500). After content, there is no fallback:
  the HTTP status stays 200. A Chat stream ends with an error event (`code: stream_interrupted`,
  provider status in `error.provant.status` when known), not a new answer.

## Client endpoints

### `GET /v1/models`

Lists the routes the caller may use, in OpenAI's list format. A route that the app key, the virtual key or
the user's plan does not allow is left out; limits and balances do not hide one. `GET /v1/models/{id}`
answers one route, or 404 `model_not_found`.

### `POST /v1/chat/completions`

An OpenAI Chat Completions request, as JSON or as a stream. `model` is a route.

If your SDK drops `message.provant`, plain messages alone cannot carry provider signatures.
[Chat SDK replay](CONVERSATIONS.md#chat-sdk-replay) lets a configured gateway restore them from
an encrypted branch. Send `store: true` and `X-Provant-Replay: start`, then replace `start` with
the last completed Chat `id` and resend the unchanged messages plus new input. Off by default.

### `POST /v1/responses`

An OpenAI Responses request, with the same users, limits, routing and charges. What happens to the body
depends on the deployment the route picks:

- **A Responses deployment** (`responses/*`) gets the client's body as it is, with `model` replaced and
  `metadata` taken out. The answer and the stream events are passed on as the provider wrote them. Built-in
  tools and `previous_response_id` work here, because the provider keeps the state.
- **Any other deployment** gets a translated request, and the client still reads a Responses answer or a
  Responses stream. A field that Chat Completions has no place for is refused with 400
  `unsupported_for_target`: `previous_response_id`, `background`, `"store": true`, a built-in tool such as
  `web_search`. (`metadata` is not one of them: it becomes labels.)

**Moving a conversation between providers.** A client that keeps the conversation itself (`"store": false`)
can go on with it at any deployment, also after the operator pointed the route at another provider:

- Every answer ends with one more `reasoning` item, whose `encrypted_content` starts with `provant:`. It names
  who wrote the answer. Send it back with the other items, as you do with any reasoning item. The outputs of
  the tools may stand after the answer or each right after its call.
- A provider gets its own encrypted reasoning back, and never another provider's. For the answers another
  provider wrote, a Responses deployment gets the texts and the tool calls without their item ids.
- A client that drops the item loses only this: Provant can no longer tell whose reasoning the items hold, and
  sends them on as they are. After a change of provider, that provider may refuse them.

Three settings make Provant translate for a Responses deployment too: [saved conversations](CONVERSATIONS.md)
on the route, which handle `store` and `previous_response_id` in the gateway, `request_tail` on the
deployment, and a `foreign_reasoning` other than `drop`. A translated request loses what Chat Completions has
no place for, `reasoning.summary` and a message's `phase` for example.

For a stateless client on a provider that accepts its own reasoning items even after a history edit,
see [native reasoning history](CONVERSATIONS.md#native-reasoning-history). This is an explicit exception
to ordinary pass-through, not a way of disabling prefix checks on other deployments.

With ordinary pass-through, a stored response belongs to your provider account. Provant does not check that a
`previous_response_id` belongs to the same end user. If your users must be kept apart, use saved
conversations.

### `POST /v1/embeddings`

An OpenAI embeddings request: `model` is a route, `input` a string, a list of strings or token arrays. The
model needs `"embeddings": true` in its capabilities; without it the request is refused with 400. Only input
tokens are charged. The answer is passed on as the provider wrote it. There is no streaming.

## Virtual keys

A virtual key (`sk-u-…`) belongs to one end user, so a client that holds it cannot act for anyone else.
`POST /v1/admin/keys` creates one and shows its secret once; only the SHA-256 of the secret is stored.
Requests with a virtual key are routed with the app key named by `virtual_key_route_key`.

All fields except the user are optional. `PATCH /v1/admin/keys/{id}` changes them, and `null` clears one.

| Field | Meaning |
|---|---|
| `user` | the end user the key belongs to; the user must exist |
| `name` | shown in lists and reports; unique among the user's live keys (409 `key_name_taken`) |
| `expires_at` | RFC 3339; from then on 401 `key_expired` |
| `limits`, `rpm`, `tpm` | the key's own limits, with the units and windows of a user's limits |
| `routes` | the routes the key may use; another route gives 403 `route_not_in_key` |

- A request must fit the user's limits **and** the key's. When the key's limit refuses it, the answer carries
  `X-Provant-Limit-Scope: key`.
- `POST /v1/admin/keys/{id}/rotate` gives the key a new secret and keeps everything else. The old secret gets
  401 from the next request.
- `DELETE /v1/admin/keys/{id}` revokes the key. Its usage and audit rows stay, and its name is free again.
- `GET /v1/admin/keys?user=` lists a user's keys, with `last_used_at` (updated at most once a minute).
- `GET /v1/admin/reports/spend?by=key` reports spend per key.

## Admin API

Every admin endpoint needs `Authorization: Bearer $PROVANT_ADMIN_TOKEN`. Tokens with fewer rights are
described in [admin tokens](SECURITY.md#admin-tokens). A change takes effect without a restart. It is checked
before it is stored, by the core's `load`, the same check the configuration file passes at start: a user on a
plan that does not exist, for example, is refused with the path and the problem.

These calls work in this order against the [quickstart](../README.md#quickstart) stack. They need `jq`.

<!-- readme-test: admin -->
```sh
set -a; . ./.env; set +a          # PROVANT_ADMIN_TOKEN, from .env
T="Authorization: Bearer $PROVANT_ADMIN_TOKEN"; B=http://localhost:${PROVANT_PORT:-8096}/v1/admin

# accounts (limits shared by their users, overdraft, frozen, anchor), before the users that name them
curl -H "$T" $B/accounts -d '{"id":"acme","limits":[{"name":"month","window":"calendar_month","amount":20000}]}'

# users: plan, account, limits (override plan limits by name), rpm, tpm, frozen, anchor
curl -H "$T" $B/users -d '{"id":"alice","plan":"pro","account":"acme"}'
curl -H "$T" $B/users/alice -X PATCH -d '{"limits":[{"name":"5h","window":{"rolling_hours":5},"amount":1000}]}'
curl -H "$T" $B/users -d '{"id":"bob","plan":"free"}'
curl -H "$T" $B/users/bob -X PATCH -d '{"frozen":true}'
curl -H "$T" $B/users            # list (database and config rows)
curl -H "$T" $B/users/bob -X DELETE

# virtual keys: the answer shows the secret ("key") this once (only its SHA-256 is stored); K is its id
K=$(curl -sS -H "$T" $B/keys -d '{"user":"alice","name":"ci","expires_at":"2027-06-30T00:00:00Z","routes":["cheap"],
  "limits":[{"name":"day","window":"calendar_day","amount":200}],"rpm":30}' | tee /dev/stderr | jq -r .id)
curl -H "$T" "$B/keys?user=alice"
curl -H "$T" $B/keys/$K -X PATCH -d '{"expires_at":null,"limits":null}'
curl -H "$T" $B/keys/$K/rotate -X POST
curl -H "$T" $B/keys/$K -X DELETE

# billing export (docs/EXPORT.md): the ledger after a cursor, the customer mapping, the exporters
curl -H "$T" "$B/usage/export?since=0&limit=100"
curl -H "$T" $B/users/alice/billing_customers -X PUT -d '{"stripe":"cus_123","metronome":"0c9b6f2e-5a41-4c1e-9d7b-3f8a2e6c1b90"}'
curl -H "$T" $B/exporters
curl -H "$T" $B/exporters/stripe/reset -X POST -d '{"cursor":"0"}'

# balances, in the billing unit; idempotent by op_id (a negative amount is an adjustment).
# The core's ledger_step applies it ({"balance_op": …}); a replayed op_id answers "applied": false.
curl -H "$T" $B/balances/user:alice/credit -d '{"op_id":"stripe-pi_123","amount":500}'
curl -H "$T" $B/balances/account:acme

# usage: the core's usage_view: every window of the user and its account
# ({status: {scope, owner, limit, window, start, resets_at, spent, amount, overdraft}, remaining}),
# the tightest, the balance (exact {num, den}); ?at=<time> views another moment
curl -H "$T" $B/users/alice/usage

# reports: spend (cost in USD, charge in the unit) by user|account|model|route|deployment|plan|key|day|label
curl -H "$T" "$B/reports/spend?by=day&from=2026-12-01&to=2027-01-01"
curl -H "$T" "$B/reports/spend?by=label&label=team"
curl -H "$T" "$B/ledger.csv?from=2026-12-01" > ledger.csv
# the core's charge record of one request; R is a request id (an answer's X-Request-Id), here the
# first one of the export
R=$(curl -sS -H "$T" "$B/usage/export?since=0&limit=1" | jq -r '.data[0].id')
curl -H "$T" $B/ledger/$R

curl -H "$T" -X POST $B/reload          # same as SIGHUP

# the audit log: every admin mutation, newest first (?limit=, ?before=<id>)
curl -H "$T" $B/audit
```

`from` and `to` take Unix seconds, RFC 3339 or `YYYY-MM-DD` (UTC). The period includes `from` and excludes
`to`.

A row that comes from the configuration file can be read here but is changed in the file. Plans exist only in
the file.

### OpenAPI

`GET /v1/admin/openapi.json` serves an OpenAPI 3.1 document of the admin API and the client endpoints. The
same document is in the repository as [`openapi.yaml`](../openapi.yaml), and a test fails when it is out of
date. To write it again after a change to `internal/gateway/adminapi.go`:

```sh
PROVANT_STATE_SECRET=x PROVANT_APP_KEY=x PROVANT_DB=sqlite::memory: \
  dist/provant openapi provant.example.json > openapi.yaml.new && mv openapi.yaml.new openapi.yaml
```

### MCP

Each admin operation is also a tool for MCP clients: `get_user_usage`, `update_user`, `credit_balance`,
`report_spend` and so on. Tools that only read have `readOnlyHint: true`; the others are described as
mutating, and their calls are audited.

- **Streamable HTTP**: `POST /v1/admin/mcp` with the admin token. A POST carries one JSON-RPC message or a
  batch. The server keeps no session and does not stream.
- **stdio**: `provant mcp [config]`, one JSON-RPC message per line. It loads the configuration as the gateway
  does, so give it the gateway's environment: `PROVANT_DB`, the app key, the state secret and, with webhooks,
  the webhook secret.

### Audit log

Every successful change through the admin API writes one row: the actor (`admin:<token id>`, or `mcp` for a
call through MCP), the token, the operation, the path, the state before and after, and the time. Reads and
failed calls write nothing, and a key's secret is never written. Read the log with `GET /v1/admin/audit`.

## Webhooks

Set `webhooks.url` in the configuration, and the secret with `PROVANT_WEBHOOK_SECRET`, `webhooks.secret` or
`webhooks.secret_file`.

| Event | When |
|---|---|
| `usage.recorded` | an answer was charged; `data.record` is its ledger record. Off unless `webhooks.usage_recorded` is `true`. |
| `limit.warning` | a window reached 80% of its amount; once per limit and window |
| `limit.reached` | a window reached its amount; once per limit and window |
| `balance.low` | a charge took a balance below `webhooks.balance_low` (in the billing unit) |
| `request.refused` | the core refused admission, including a virtual key's own limit; `data.user` identifies the end user |

**Refusals.** With webhooks enabled, Provant queues the event before it returns the admission
refusal. It does not wait for the receiver. If the store cannot confirm the write, the client gets
503 `store_unavailable` instead. Neither case sends the request to a model or charges it. A failure
before admission (for example, failed authentication) is not a `request.refused` event.

**Delivery.** The events of a charge are stored in the transaction that writes the charge, so an event exists
exactly when its charge does. Provant sends an event until your endpoint answers 2xx. Anything else, a
redirect included, is a failed attempt: it is repeated after 1 s, 2 s, 4 s and so on, at most
`PROVANT_WEBHOOK_RETRY_MAX_S` seconds apart (default 300). After `PROVANT_WEBHOOK_MAX_AGE_H` hours (default
72) the event is set aside: `GET /v1/admin/webhooks/dead` lists such events, and
`POST /v1/admin/webhooks/dead/{id}/retry` sends one again. A slow receiver never delays a client's request.

**An event can arrive more than once**, for example when a replica stops just after a delivery. Use
`X-Provant-Delivery`, which is also the body's `id`, to recognise a repeat. The events of one charge arrive in
order; events of different charges can arrive in any order.

The body is `{"id", "event", "created_at", "data"}`. The headers are `X-Provant-Event`, `X-Provant-Delivery`,
`X-Provant-Timestamp` and `X-Provant-Signature`. Check the signature before you trust an event:

```python
import hmac, hashlib
def verify(secret: bytes, ts: str, body: bytes, sig: str) -> bool:
    want = "v1=" + hmac.new(secret, ts.encode() + b"." + body, hashlib.sha256).hexdigest()
    return hmac.compare_digest(want, sig)
```

## Configuration

The configuration is one JSON file. Its path is the first argument or `PROVANT_CONFIG`
(default `/etc/provant/provant.json`). [`provant.example.json`](../provant.example.json) is a complete example.
Users, accounts, balances and virtual keys normally live in the database and are managed through the
[admin API](#admin-api); plans, prices and routes exist only in the file.

| Member | Meaning |
|---|---|
| `config` | `"version": 1` (required), and the providers, models, deployments, routes, health and app keys (below) |
| `billing` | the unit, plans, prices and costs ([Billing](#billing)) |
| `secrets` | a name for each provider key, and the file that holds it |
| `secret`, `secret_file` | the secret that signs the routing state clients send back; `PROVANT_STATE_SECRET` sets it too. Required. |
| `virtual_key_route_key` | the app key whose routes and tags apply to virtual keys |
| `default_user` | the user of a request that names nobody |
| `cloud` | the region or token URL of a cloud provider ([Providers](#providers)) |
| `classifiers` | the models that `decision_model` routes ask |
| `history` | [saved conversations](CONVERSATIONS.md#enable-it) |
| `hooks` | optional [wire policies](HOOKS.md) applied locally, separate from delivery webhooks |
| `webhooks` | `url`, `secret`, `secret_file`, `usage_recorded`, `balance_low` ([Webhooks](#webhooks)) |
| `admin_tokens` | admin tokens with fewer rights ([Admin tokens](SECURITY.md#admin-tokens)) |
| `limits` | body sizes, timeouts, concurrent streams, failed logins ([Limits](SECURITY.md#limits)) |
| `tls` | `cert_file` and `key_file`, to serve HTTPS without a proxy |
| `listen` | the address of the listener (default `:8096`) |
| `health_ttl_seconds`, `health_cache_ms` | how long attempt outcomes are kept (default 300), and how long a replica reuses the health it read (default 1000) |

Prices and amounts are read exactly. Write a number, or a fraction such as `{"num": 7, "den": 2}`.

**Checks.** The file is checked when Provant starts and at every reload (`SIGHUP` or
`POST /v1/admin/reload`). The error names every wrong or missing member by its path,
`config.deployments[0].issuer is missing` for example, and an app key only by its reference or its hash.
Provant does not start with a bad file; at a reload it keeps the old configuration and returns the error.

**A misspelled optional field is not an error.** It has no effect, and Provant logs the warning
`config file: unknown field` with its path. In a strategy or a condition an unknown member is refused.

### Providers, models and deployments

A **provider** is an endpoint with a key. A **model** has capabilities and a price. A **deployment** is a
model at a provider; its id is `provider/name`.

| `config.providers.<name>` | Meaning |
|---|---|
| `module` | the wire format ([Providers](#providers)) |
| `url` | the base URL, or `project` and `region` for Vertex |
| `key` | the name of the key in `secrets` |
| `data_collection` | `false` marks a provider that does not keep data, for clients that ask for one (default `true`) |

| `config.models.<name>` | Meaning |
|---|---|
| `capabilities.tools`, `.vision`, `.reasoning` | what the model can do. A deployment is skipped when the request needs something its model lacks. |
| `capabilities.context` | the context window in tokens; a larger request skips the deployment |
| `capabilities.max_output` | the output limit used when a format requires one and the client gives none; not a cap |
| `capabilities.embeddings` | `true` for an embeddings model (default `false`) |
| `efforts` | [reasoning efforts](#reasoning-effort-and-output-limits); the first entry is the default |
| `price` | your cost in USD per million tokens: `in`, `out`, `cache_read`, `cache_write`, optionally `reasoning`, and `tiers` with `above_input_tokens` for long inputs |
| `bytes_per_token` | the bytes that count as one token in an [estimate](#streams-and-estimates) (default 4) |

`capabilities` (all but `embeddings`) and `price` are required. The same model can have several deployments.

| `config.deployments[]` | Meaning |
|---|---|
| `model`, `provider`, `name` | the model, the provider, and the model's name at that provider |
| `issuer` | who runs the endpoint, `anthropic` for example; signed reasoning blocks go back only to the same issuer |
| `provider_policy` | optional, for Chat deployments without embeddings only. The core sets the translated body's `provider` from the deployment, not from caller overrides. Specify `only` (a nonempty list of distinct nonempty endpoint names), `allow_fallbacks` (boolean) and optionally `order` (a nonempty list without repeats drawn from `only`). No other fields. Use only with a service that enforces these restrictions. This is separate from gateway retries; use one price schedule only when it applies to every eligible endpoint. |
| `account_bound` | `true` when a reasoning block is valid only in the account that made it |
| `account_scope` | an account name of your own; it also makes the deployment account-bound. Set it when a route uses [several accounts of one provider](CONVERSATIONS.md#several-accounts-of-one-provider) |
| `model_rule` | which models' reasoning blocks may be sent back here: `any`, `exact`, `same_family` or a list of names (default `same_family`; `exact` with `account_scope`) |
| `foreign_reasoning` | reasoning of another model: `drop` (default), `as_text`, or `as_reasoning` |
| `request_tail` | see [stateless clients](CONVERSATIONS.md#stateless-clients-with-a-moving-instruction) (default `false`) |
| `reasoning_history` | `default` or [`native`](CONVERSATIONS.md#native-reasoning-history) (stateless Responses only) |

The policy also applies to unsigned text and blocks the target cannot take back. On plain chat
modules choose `as_reasoning` and an `always` dialect to keep unsigned text on every turn.
On other modules `as_reasoning` does not send it. `as_text` puts nonblank reasoning into the
assistant's visible text on supported targets. The native `anthropic/*` adapter **never** sends
unsigned or foreign reasoning, even as text. It can only replay the provider's own eligible blocks.
A Claude model served by a Chat Completions proxy instead follows that proxy's chat dialect.

`as_text` and `as_reasoning` can send one provider's reasoning to another. Keep `drop` if that is not wanted, and
for a Claude model behind another provider, such as OpenRouter. Anthropic refuses some conversations that
contain the reasoning of other models, because they look to it like an attempt to copy a model's outputs. The
answer is then empty, with the `finish_reason` `content_filter`, and its input is charged.

### Routes

A route is the `model` name a client sends.

| `config.routes.<name>` | Meaning |
|---|---|
| `strategy` | how a deployment is chosen (below) |
| `on` | the error classes after which the next deployment is tried; a `fallback` of several deployments requires it |
| `retries` | how often the same deployment is tried again after a temporary error that is not in `on` (default 0) |
| `stick` | how long a conversation stays on its deployment: `turn` (default), `chat` or `request` |

**Without `on` there is no fallback after an error:** the client gets the first one. A file with a `fallback`
strategy and no `on` is therefore refused; write `[]` if you mean none. A usual list is
`["rate_limited", "overloaded", "server_error", "timeout"]`. The other classes are
`quota_exceeded`, `stream_interrupted`, `authentication`, `permission`, `not_found`, `invalid_request`,
`request_too_large`, `context_length_exceeded`, `unsupported_feature` and `refused`.

| Strategy | Picks |
|---|---|
| `{"deployment": "provider/name"}` | that deployment |
| `{"model": "name"}` | the deployments of a model, in the order of the file |
| `{"fallback": [S, …]}`, `{"first": [S, …]}` | the first one that is available |
| `{"loadbalance": [{"weight": 2, "then": S}, …]}`, `{"weighted": […]}` | one at random, in proportion to the weights |
| `{"conditional": [{"if": C, "then": S}, …], "otherwise": [S, …]}` | the first branch whose condition holds |
| `{"guard": C, "then": S}` | `S`, if the condition holds |
| `{"decision_model": "classifier", "choices": {"answer": S}, "otherwise": [S, …]}` | the branch a small model names |
| `{"ref": "route"}` | what that route picks |

| Condition | Holds when |
|---|---|
| `{"budget": {"scope": "user", "limit": "5h", "used_at_least": 0.8}}` | the user (or `account`) has used 80% of the limit; also `"remaining_below": 10` and `"reached": true` |
| `{"needs": "vision"}` | the request needs `tools`, `vision` or `reasoning` |
| `{"input_at_least": 50000}` | the estimated input has at least that many tokens (4 bytes each, 1600 for an image) |
| `{"price_in_at_most": 1}`, `{"price_out_at_most": 5}` | the deployment's model costs at most that |
| `{"latency_at_most": 2000}` | the last answer took at most that many milliseconds, or none is known |
| `{"key": "…"}`, `{"key_tag": "team-a"}` | the request came with that app key, or with one that has the tag |
| `"turn_boundary"`, `"tool_loop"` | the last message is a user message, or a tool result |
| `{"not": C}`, `{"and": [C, C]}`, `{"or": [C, C]}` | `C` does not hold; both hold; at least one holds |
| `"always"` | always |

**Sticking.** With `turn`, the deployment stays the same while tools are running and is chosen again at each
new user message; with `chat` it stays for the whole conversation; with `request` it is chosen every time. The
choice travels in the `provant` member of the assistant message, so the client must send that message back
unchanged. A conversation leaves its deployment early when that one is paused or lacks something the request
needs, `vision` for example: then the deployment is chosen as for a new conversation.

**Decision models.** Provant sends the last user message to `classifiers.<name>` (`url`, `key`, `model`,
`instructions`, `descriptions`), an OpenAI-compatible endpoint, and follows the branch it names. When the
answer is unknown, or does not come within 30 seconds, `otherwise` applies. The cost of these calls is not in
the ledger.

**Health.** `config.health` is required. A deployment with more than `allowed_fails` failures in the last
`cooldown_seconds` is paused, and so is one whose provider sent `Retry-After`, until that time. A failure is no
answer, a status 408, 429 or 5xx, or an answer that cannot be read. A client that leaves before the answer begins
is none: it tells nothing of the deployment. `allowed_fails` is a count, not a share: set
it above the failures a healthy deployment has in that time under your load.

### App keys and request overrides

`config.keys` maps each app key to its `routes`, and optionally `expires` (Unix seconds) and `tags`. Write the
key as `"env:NAME"` or `"file:PATH"`.

A client can influence the choice with a `provider` object in the request, as far as
`config.request_overrides` allows. Each member is off unless it is set to `true` there; a member that is
off is refused.

| Member | Effect |
|---|---|
| `order` | a list of provider names: deployments of other providers are skipped, and an earlier provider is preferred |
| `sort` | `"price"` (of the input) or `"latency"`: the lowest is preferred |
| `max_price` | `{"prompt": 1, "completion": 5}`, in USD per million tokens: a deployment that costs more is skipped |
| `require_parameters` | `true` skips a deployment whose model lacks the reasoning effort or the output limit asked for |
| `data_collection` | `"deny"` skips a provider without `"data_collection": false` in the configuration |
| `allow_fallbacks` | `false`: no other deployment is tried after an error |

A preference (`order`, `sort`) decides between the deployments the strategy could pick at that moment: those of
a `loadbalance`, but not those of a `fallback`, where only the first available one can be picked.

### Settings that are refused

Provant does not start with a setting it could not carry out:

| Field | Use instead |
|---|---|
| `config.keys.<key>.rpm`, `.tpm`, `.budget` | limits of plans, users or virtual keys |
| `config.deployments[].rpm`, `.tpm` | `on` with `rate_limited`, which moves on when the provider answers 429 |
| `config.deployments[].timeout`, `.ttft_timeout` | `limits.upstream_timeout_seconds` and `limits.upstream_header_timeout_seconds`, for all deployments |
| `per_audio_second` in a price or a cost | nothing: no provider reports seconds of audio, so it would never be charged |

### Billing

For [named price books, JWT authentication and an external wallet](SETTLEMENT.md), see the
separate integration guide. `billing.settlement.mode` is `external`; `policy` is `reserved` (default) or `postpaid` (authorization and actuals only, no holds or hard concurrent budget). The local balance and budget rules below describe standalone mode.

```json
"billing": {
  "unit": {"credits": 0.01},
  "default_plan": "free",
  "plans": {
    "free": {"limits": [{"name": "month", "window": "calendar_month", "amount": 100}], "rpm": 20},
    "pro": {"limits": [{"name": "5h", "window": {"rolling_hours": 5}, "amount": 500},
                       {"name": "7d", "window": {"rolling_days": 7}, "amount": 3000}]},
    "payg": {"prepaid": true}
  },
  "prices": {"markup_percent": 20}
}
```

- **`unit`**: `usd`, `tokens`, `requests`, or `{"credits": 0.01}` with the USD value of one credit.
- **`plans.<name>`**: `limits`, `rpm` and `tpm` (requests and tokens charged in the last 60 seconds), `routes`
  (default: all), `overdraft` (how far a window may go over), and `prepaid` (the user needs a balance).
- **Windows**: `calendar_day` and `calendar_month` in UTC, `{"rolling_hours": n}` and `{"rolling_days": n}`.
  Rolling windows are blocks laid end to end from the user's `anchor` (default: when the user was created).
  They do not slide.
- **`accounts`** group users under shared limits. A request must fit the user's limits and the account's.
- **A user's own limit** replaces the plan's limit of the same name; others are added.
- **What a user pays**: `prices.routes.<route>` if set, else `prices.models.<model>`, else the cost plus
  `markup_percent`. With the units `tokens` and `requests` and no price, the charge is the number of tokens, or
  1 for each answer.
- **`costs.<model>`** adds what tokens do not cover: `per_request` for every answer, `per_image` for each image
  the provider generated, and `per_tool_call` for the provider's own tools, by name (`web_search`, `web_fetch`,
  `file_search`, `code_execution`, `google_search`). Images in a request and calls of the client's tools are not
  counted.

A request that starts below a limit is served, even if it crosses the limit; the next one is refused.

### Environment variables

[Operations](OPERATIONS.md#environment-variables) lists every variable with its default. The ones you need
first:

| Variable | Meaning |
|---|---|
| `PROVANT_CONFIG` | the configuration file |
| `PROVANT_LISTEN` | the listener's address; it takes precedence over `listen` |
| `PROVANT_DB` | `postgres://…` or `sqlite:/path` (default `sqlite:provant.db`) |
| `PROVANT_APP_KEY` | the app key the example configuration refers to |
| `PROVANT_ADMIN_TOKEN` | an admin token with every right |
| `PROVANT_STATE_SECRET`, `PROVANT_WEBHOOK_SECRET` | the secrets that sign the routing state and the webhooks |
| `AWS_ACCESS_KEY_ID`, `AWS_SECRET_ACCESS_KEY`, `AWS_SESSION_TOKEN` | Bedrock credentials, when the provider's key has no file in `secrets` |
| `PROVANT_EXPORT_*` | the [billing exporters](EXPORT.md) |
| `PROVANT_PPROF` | `1` serves Go's profiler on the metrics listener |

## Providers

- **Stable**: exercised against the provider's real API.
- **Beta**: implemented to the provider's published format and covered by format tests; not yet exercised
  against the live service by the project. Test it with your account before you rely on it.

The path is added to the provider's `url`. For Vertex, Provant builds the whole URL from `project` and `region`.

| `module` | Service | Path | Authentication | Support |
|---|---|---|---|---|
| `chat/<reasoning>/<pass_back>` | OpenAI-compatible | `/chat/completions` | `Authorization: Bearer` | Stable |
| `responses/openai` | OpenAI | `/responses` | `Authorization: Bearer` | Stable |
| `responses/azure` | Azure OpenAI | `/responses` | `api-key` | Beta |
| `responses/xai` | xAI | `/responses` | `Authorization: Bearer` | Beta |
| `anthropic/anthropic` | Anthropic | `/v1/messages` | `x-api-key` | Stable |
| `anthropic/vertex` | Google Vertex AI | `…/models/{model}:rawPredict` | OAuth token | Beta |
| `anthropic/bedrock_invoke` | Amazon Bedrock | `/model/{model}/invoke` | SigV4 | Beta |
| `anthropic/bedrock_mantle` | Amazon Bedrock | `/v1/messages` | `x-api-key` | Beta |
| `anthropic/foundry` | Microsoft Foundry | `/v1/messages` | `api-key` | Beta |
| `anthropic/deepseek` | DeepSeek | `/v1/messages` | `x-api-key` | Stable |
| `anthropic/kimi`, `/doubao`, `/zai`, `/minimax`, `/perplexity` | the named service | `/v1/messages` | `x-api-key` | Beta |
| `gemini/ai_studio` | Google AI Studio | `/models/{model}:generateContent` | `x-goog-api-key` | Stable |
| `gemini/vertex` | Google Vertex AI | `…/models/{model}:generateContent` | OAuth token | Stable |
| `gemini_interactions` (no streaming) | Google AI Studio | `/interactions` | `x-goog-api-key` | Stable |
| `bedrock_converse` | Amazon Bedrock | `/model/{model}/converse` | SigV4 | Beta |
| `cohere` | Cohere v2 | `/chat` | `Authorization: Bearer` | Beta |
| `mistral` | Mistral | `/chat/completions` | `Authorization: Bearer` | Beta |
| `ollama` | Ollama | `/api/chat` | `Authorization: Bearer` | Stable |

For OpenAI-compatible endpoints the module also says how the endpoint returns reasoning, and when it wants it
back:

- `<reasoning>` is the field: `reasoning_content`, `reasoning`, `reasoning_details`, `encrypted_content`,
  `think` (inside `<think>` tags in the text) or `none`.
- `<pass_back>` is `always`, `in_tool_loops` or `never`.

OpenRouter is `chat/reasoning_details/always`; an endpoint without reasoning is `chat/none/never`.

### Keys and endpoints

`secrets` names a file for each key. When a provider's `key` has no entry there, or the file cannot be read,
Provant logs a warning and calls the provider with an empty key. For an Ollama server without authentication,
name an empty file.

| Provider | `url`, or `project` and `region` | Key file |
|---|---|---|
| Vertex | `"project": "my-project", "region": "europe-west1"` | a Google service-account key (JSON) |
| Bedrock | `https://bedrock-runtime.{region}.amazonaws.com` | `{"access_key_id", "secret_access_key", "session_token"}` as JSON; `session_token` is optional |
| Azure OpenAI | `https://{resource}.openai.azure.com/openai/v1` | the API key |
| Microsoft Foundry | `https://{resource}.services.ai.azure.com/anthropic` | the API key |
| Google AI Studio | `https://generativelanguage.googleapis.com/v1beta` | the API key |

- **Vertex.** Provant exchanges the service-account key for an access token and renews it five minutes before
  it expires. If Google refuses the key, the attempt fails with the class `authentication`, which `on` can name.
  `cloud.<provider>.base_url` and `token_url` replace Google's addresses for a private endpoint.
- **Bedrock** (SigV4). When the provider's `key` has no entry in `secrets`, Provant uses `AWS_ACCESS_KEY_ID`,
  `AWS_SECRET_ACCESS_KEY` and `AWS_SESSION_TOKEN`. The region comes from the host name in `url`, else from
  `cloud.<provider>.region`.

[Live cloud check](OPERATIONS.md#live-cloud-check) describes a script that tests your Bedrock and Azure
accounts.

### What each format cannot carry

These members of a Chat Completions request are refused with 400 `unsupported_for_target`, never dropped. For
every provider: `n` above 1, `audio`, `modalities`, `prediction`, `prompt_cache_key`, `service_tier`, `top_k`,
`verbosity`, `web_search_options`, and `store` outside [saved conversations](CONVERSATIONS.md). See
[Function tools](#function-tools) for restrictions on `strict`. In addition:

| Format | Refused |
|---|---|
| `chat/*` | nothing more; the endpoint itself may refuse a member |
| `responses/*` | `frequency_penalty`, `presence_penalty`, `logit_bias`, `logprobs`, `seed`, `stop` |
| `anthropic/*` | `frequency_penalty`, `presence_penalty`, `logit_bias`, `logprobs`, `seed`, `response_format`; while the model reasons, a `temperature` other than 1 and a `top_p` below 0.95 |
| `gemini/*` | `logit_bias`, `logprobs`, `"parallel_tool_calls": false` |
| `bedrock_converse` | `frequency_penalty`, `presence_penalty`, `logit_bias`, `logprobs`, `seed`, `response_format`, `"parallel_tool_calls": false`; any reasoning effort but `none`; images by URL; a system message inside the conversation |
| `gemini_interactions` | streaming; `frequency_penalty`, `presence_penalty`, `logit_bias`, `logprobs`, `response_format`, `"parallel_tool_calls": false`; a system message inside the conversation |
| `cohere` | `logit_bias`, `logprobs`, `"parallel_tool_calls": false`; a `tool_choice` that names a function |
| `mistral` | `logit_bias`, `logprobs` |
| `ollama` | `logit_bias`, `logprobs`, `"parallel_tool_calls": false`; any `tool_choice` but `auto`; images by URL |

Anthropic and Bedrock refuse an empty text, and a message or system prompt of nothing but white space. Provant
leaves both out of what it sends them.

## The core

The core is a Lean program in [`core/`](../core/README.md). For each request it decides whether the user may
send it, which deployment gets it, what the provider is sent, what the client reads, what the answer costs,
and which rows the ledger gets. The Go gateway does the rest: HTTP, authentication, the database, the admin
API, webhooks and exports. It writes the rows the core returns and does no arithmetic on money.

```
client (OpenAI SDK)
      │ HTTP
┌─────▼──────────────────────── provant: one binary ───────────────────────────┐
│ Go gateway: auth, users, provider HTTP, storage, admin API, webhooks         │
│      │ JSON                                                ▲ JSON            │
│ ┌────▼─────────────────────────────────────────────────────┴───────────────┐ │
│ │ core (Lean, linked in as a C library)                                    │ │
│ │ admit ─► route ─► translate ─► read the reply ─► charge ─► ledger_step   │ │
│ └──────────────────────────────────────────────────────────────────────────┘ │
└──────────────────────────────────────┬───────────────────────────────────────┘
                                       ▼
                  Postgres or SQLite: exactly the rows ledger_step returned
```

- **Linked in.** The core is compiled into the `provant` binary. [Core slots](OPERATIONS.md#core-slots)
  explains how many calls run at once.
- **Configuration checked once.** The core's `load` checks the configuration together with every user, account
  and key, and all requests use the result. It runs at start, at a reload and after each admin change. A
  request keeps the configuration it started with.
- **Open.** `core/` holds its specification, its implementation and the proofs.
  [CONTRIBUTING.md](../CONTRIBUTING.md) explains how to build it, how to check the proofs and how to propose a
  change.

### What is proved

`make proofs` checks two theorems:

- `Final.correct`: the implementation (`Impl.run`) gives the answer of the specification (`Spec.answer`) for
  every input;
- `Critic.holds`: the specification satisfies 145 laws.

Both rest on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) and on nothing else.
[core/docs/LAWS.md](../core/docs/LAWS.md) states every law, with the theorem that proves it, and
[core/docs/SPEC.md](../core/docs/SPEC.md) describes the specification.

**What the proofs do not cover:**

- the Go gateway: HTTP, authentication, database writes, the admin API, webhooks and exporters. These have
  tests, not proofs;
- the C code between Go and the core, the Lean and C compilers, and the operating system;
- what providers and clients really do. The specification follows the published formats; a provider that
  behaves differently is outside it;
- speed and memory;
- whether the specification is what you need. A law shows that the core does what is written there.

The laws are listed below by what they guarantee. Laws *on examples* speak of chosen requests, answers or
streams. The others hold for every input of the kind they name, and that kind can be narrow: a weighted route
with any weights, or a plain text request with any text. LAWS.md describes the conditions, and
[Claims.lean](../core/Critic/Claims.lean) states them exactly.

**Every command**

- Each command answers every input, and has one answer for it. Laws: `Total`, `Deterministic`, `CommandsTotal`,
  `CommandsDeterministic`, `AccountingTotal`, `AccountingDeterministic`, `AccountingKinds`, `Determined`, `RouteDetermined`.
- `load` accepts exactly the documents it was given, or returns the error the check found. Laws: `LoadShape`,
  `LoadErrors`. On examples, the law `BytesPerTokenChecked`: `bytes_per_token` must be positive.
- A command that uses a loaded configuration answers as if it were sent the documents. Laws: `HandleAgrees`,
  `HandleForms`, `HandleFollows`, `AnswerHandleForms`; on examples: `UsageHandleForms`.

**Routing**

- A request goes only to a deployment that its key and route allow, that can do what the request needs, and
  whose context window holds its images and each of its texts by the router's estimate. Laws: `TargetAllowed`,
  `DowngradeAllowed`.
- An embeddings request goes only to an embeddings model. Laws: `EmbeddingsTargetAllowed`,
  `EmbeddingsNeedCapability`, `EmbeddingsRefused`, `EmbeddingsAccepted`.
- An unknown deployment is refused by name; a known one speaks its module's format. Laws:
  `UnknownDeployment`, `DialectOfModule`.
- Weighted routing picks each open target with a probability proportional to its weight, up to the rounding of
  a 32-bit random number. This also holds after failures, and a failed or paused target is never picked. Laws:
  `WeightedFair`, `WeightedFairAfterFailures`, `NoFailedChoice`; on examples: `WeightedExamples`,
  `WeightedFailExamples`.
- When every target of a weighted route has failed, the route ends with the last error, or a `fallback` around it
  goes on. Law: `ExhaustedNode`.
- An error that is not in `on` is retried on the same deployment, up to `retries` times, and then the request
  ends. An error in `on` goes to another deployment at once. Law, on examples: `RetriesFirst`.
- A conversation stays on its deployment as long as `stick` says, and leaves it when that one is paused. Law, on
  examples: `StickRule`.
- On a weighted route without a `budget` condition, admission shows the router's own decision. Law:
  `AdmitFollows`.
- The core's list of the paths a route can take is complete for requests without a `provider` object. Law:
  `ExplainComplete`.
- A routed request is sent, and its answer read, as if it had been made for that deployment alone. That the
  routing state in the messages changes nothing is checked on examples. Laws: `ChatRoutedIsChat`,
  `ReplyRoutedIsReply`.

**Costs and charges**

- The cost is the token counts times the prices that apply, plus any extra prices, as an exact fraction. The
  customer pays by the price of the route, else the price of the model, else the cost plus the markup, exactly.
  Laws: `ChargeAmount`, `UsageCost`, `EmbeddingsChargeInputOnly`; on examples: `ChargeExact`.
- In Chat Completions and Anthropic answers, a value that is not a whole number below 2^53 is never taken as a
  token count. Laws: `UsageInvalidChat`, `UsageBoundedChat`, `UsageInvalidAnthropic`. For the other formats there
  are laws on examples: `UsageEveryModule`, `BadCount`, `UsageStreams`, `InvalidBeforeInconsistent`.
- In a stream, a count the provider reported is charged as it is, and a missing one is marked as estimated. Law:
  `ReportedWins`.
- An [estimate](#streams-and-estimates) follows its formula for plain text requests and never exceeds the
  request's output limit. Laws: `EstimateFormula`, `EstimateBounded`, `EstimateMonotone`, `SamePriceFormula`,
  `WholeEstimated`; on examples: `StreamReportsRead`.
- A plain text request whose stream was cut after some content is charged. Law: `IncompleteCharged`. Requests
  with tools or images are charged too, but no law says so.
- A request without an answer is not charged. Law: `NoAnswerNotCharged`.
- A complete answer with valid usage is charged without an estimate, after the same checks. Laws:
  `CompleteUnchanged`, `ChargeNotEstimated`, `ChecksAsCharge`.
- Conversions between USD and credits are exact; tokens and requests have no value in USD. Laws: `UnitExact`,
  `ConvertExact`, `ConvertNoValue`, `ConvertZeroDenominator`.
- An export in whole numbers loses nothing: the remainder is carried to the customer's next event. Laws:
  `MeterValueExact`, `MeterValueNoDrift`, `MeterValueErrors`.

**Ledger and reports**

- Each counter is the sum of the charges in its window. Each balance is its top-ups and adjustments minus its
  charges. Law: `CountersAreSums`.
- A ledger step reads and writes only the rows of the keys it concerns. Law: `StepLocal`.
- A window's start and reset follow from the time and the anchor alone. Law: `Windows`.
- The groups of a report divide the rows of its period, each with exact sums, and the total is the sum of all
  rows. Laws: `ReportSums`, `ReportCounts`, `ReportReplicate`, `ReportOrdered`, `ReportNothing`, `ReportShape`.
- Consecutive periods add up, and the report of a window equals its counter. Laws: `ReportAdditive`,
  `ReportCounter`.
- The order of the rows does not matter, and a report made in chunks equals the report of all rows. Laws:
  `ReportDeterministic`, `ReportOrderFree`, `MergeIsConcat`, `MergeAssoc`, `MergeComm`, `MergeOrderFree`,
  `MergeUnit`, `MergeUnits`, `MergeSums`, `MergeCounts`, `MergeOrdered`, `MergeNothing`, `MergeShape`,
  `MergeDeterministic`.
- A report of any size has an answer. It is an error only when an amount has the denominator 0. Laws:
  `ReportAnswers`, `ReportMalformed`, `ReportZeroDen`, `ReportZeroCost`, `MergeAnswers`, `MergeTotal`,
  `MergeZeroDen`, `MergeZeroCost`.

**Requests**

- Each documented member of a request is sent to the provider or refused by name, in every format; one that
  asks for nothing is accepted. Laws, on examples: `ParamsNeverDropped`, `ParamsPassedThrough`,
  `ParamsTranslated`, `ParamsRefusedForm`, `NothingNeverRefused`, `ParamsMalformed`, `ResponsesParams`.
- The smaller of two output limits is sent, and two different end users are refused. Laws, on examples:
  `OutputLimitSmaller`, `EndUserConflict`.
- An embeddings request reaches an OpenAI-compatible provider with the client's `input`, `dimensions` and
  `encoding_format` unchanged. Law: `EmbeddingsRoutedPreserves`.
- A `/v1/responses` request keeps its text, instructions and output limit when it is translated;
  `previous_response_id` and built-in tools are refused. Laws: `ResponsesReadSound`, `ResponsesReadRefuses`.
- Translated requests ask OpenAI Responses and Gemini Interactions to store nothing. Law: `Stateless`.
- Leading system messages become one prompt, and later ones go where
  [this table](#system-instructions-inside-a-conversation) says. Laws, on examples: `LeadingSystemMerged`,
  `MidSystemProjection`.
- The automatic cache marker is added only for Anthropic's own API and only when the request has none. Law, on
  examples: `DirectCache`.
- Unrecognised chat message fields are refused (`HistoryAccounted`). This is not a guarantee about
  fields a client omitted, nested data or any provider's use of the fields it receives.
- Either name of the same unsigned reasoning works, including both together (`PlainReasoning`):
  any nonempty text in a three-message history, with exact forwarding checked on two plain-field
  profiles. For other targets the examples in `AsReasoning` compare the result with `drop`.
- Numbers with huge exponents travel as text, and large or deeply nested requests are translated like small
  ones. Laws, on examples: `NumLitRead`, `NumLitCarried`, `NumLitNoValue`, `LargeAccepted`.

**Answers and streams**

- How a text stream is cut into network reads changes nothing. Laws: `StreamChunking`, `StreamLongEvents`.
- A Responses stream starts with `response.created`, and nothing follows `response.completed`. Laws:
  `ResponsesStreamOrder`, `StreamWire`.
- When the end of a provider's stream contradicts what was already forwarded, the stream ends with an error
  event. Laws: `SessionReadsBack`, for every format but `bedrock_converse` and `gemini_interactions` and for
  streams without `\u` escapes; on examples: `SessionContradicts`, `SessionAgrees`, `SessionRefusals`.
- An answer sent back as history gives the provider the turn it came from, even when the client reformatted the
  tool arguments. Laws: `ArgsReadback`, `ArgsReadbackStream`; on examples: `ArgsExamples`.
- A reasoning item of `/v1/responses` can be sent back and is read as the original block; one from another
  source is read as its summary text. Laws: `ReasoningItemOut`, `ReasoningItemRoundTrip`; on examples:
  `ReasoningItemForeign`.
- A text answer translated for `/v1/responses` keeps its text, id, time and usage, and an error stays an error.
  Laws: `ResponsesReplyText`, `ResponsesReplyError`; on examples: `ReplyStamp`, `LogprobsPassedBack`,
  `UsageOpenAI`.
- Laws on single examples: `AgentRequestRead` (a request as Pydantic AI sends it is accepted), `AccountingCases` and
  `WrongAnswersRefused` (lists of right and wrong answers).

`make proofs` also checks theorems outside this list, about
[instruction placement](../core/Critic/GeminiProjection.lean), [request tails](../core/Critic/MovingTail.lean) and
[changes of model](../core/Critic/Transitions.lean): which reasoning blocks a target gets depends on the
conversation and not on earlier routing choices.

## Several replicas on one Postgres

Several gateway processes can share one Postgres database. Give every replica the same configuration file and
the same secrets.

- **Charges are exact.** A charge locks the counters and the balance it changes, whether their rows exist yet or
  not. Two replicas that charge the same user wait for each other, and every counter stays equal to the sum of
  its ledger rows.
- **Admission does not lock.** It reads the counters and the balance and reserves nothing, so requests in flight
  at once can overshoot a limit ([Limits](#limits)).
- **Shared through the database:** users, keys and other admin changes, which every replica sees at its next
  request; the health of deployments; idempotency keys; webhook events, each sent by one replica at a time.
- **Separate on each replica:** the configuration file, the number of concurrent streams, admin rate limits and
  blocked addresses.
- **Starting together is safe.** Database migrations run under a lock.

[Operations](OPERATIONS.md#replicas) covers connections, changing plans and rolling changes.

## SQLite

On one machine Provant needs no other service:

```sh
make build
PROVANT_DB=sqlite:./provant.db PROVANT_APP_KEY=… PROVANT_STATE_SECRET=… PROVANT_ADMIN_TOKEN=… \
  dist/provant provant.json
```

The tables are created at the first start, as on Postgres. The Docker image uses `/data/provant.db` when
`PROVANT_DB` is not set. SQLite allows one writer at a time and is for a single replica.

## Storage

| Table | Holds |
|---|---|
| `ledger` | one row per charged answer: tokens, cost and charge as exact fractions, labels, windows and the full record |
| `key_ledger` | the charges that count toward a virtual key's own limits |
| `counters` | what is spent in each window, and when the window resets |
| `balances`, `balance_ops` | the prepaid balances, and every top-up and adjustment |
| `users`, `accounts`, `keys` | what the admin API manages; a key is stored as a hash |
| `billing_rev` | a number that grows with every admin change, so that replicas load again |
| `audit` | the changes made through the admin API |
| `idempotency_keys` | the `Idempotency-Key` values in use |
| `settlements` | external admissions, durable deliveries and reconciliation |
| `conversation_turns` | [saved conversations](CONVERSATIONS.md): encrypted content; ids, links, sizes and expiry times in the clear |
| `webhook_outbox`, `webhook_marks` | events waiting for delivery, and the limit events already sent |
| `health_events`, `health_latency` | failed attempts, and the latest latency of each deployment |
| `billing_customers`, `export_cursors`, `export_skips`, `export_carries` | the state of the [billing exporters](EXPORT.md) |
| `schema_version` | the migrations that were applied |

## Tests

```sh
make test                                                         # go vet and the tests, on SQLite
PROVANT_TEST_DB=postgres://user:pass@host:5432/db go test ./...   # the same tests on Postgres
./scripts/static-checks.sh                                        # formatting, linters, known vulnerabilities
./scripts/acceptance.sh                                           # everything, end to end
```

The tests use mock providers and make no paid calls. `scripts/acceptance.sh` builds everything and checks the
proofs. It runs the tests on both databases, starts two replicas, tries a backup and a restore, and
runs the commands of the README. It needs Docker, `jq` and the Python package `openai`, and takes long. It prints
PASS or FAIL for each step and stops at the first failure.

On a shared machine two variables keep such a run apart: `ACCEPT_PORT_BASE` (default 8400) moves all its ports
into the hundred that starts there, and `ACCEPT_NAME_PREFIX` is put before the name of every container, volume,
network and image.

`make loadtest` runs the load test ([LOAD.md](LOAD.md)).

## Limits

`limits.liveness_only: true` removes the absolute deadline for generation attempts, not caller
cancellation or the stream first-byte and inactivity watchdogs. It is incompatible with explicit
nonzero `stream_max_seconds` / `upstream_timeout_seconds` and external `reserved` settlement.
Normal defaults are unchanged. See [settlement and crash recovery](SETTLEMENT.md).

- **Budgets and rates can be overshot.** They are checked before a request and count only answers that are
  already charged. Requests in flight at the same moment all pass, whatever `rpm` says, and can go over a limit by
  their own charges. Set limits below the amount you cannot exceed. `limits.max_streams_per_user` caps a user's
  parallel streams; nothing in Provant caps parallel requests without streaming, so limit those in your own
  application or proxy.
- **A downgrade has no end of its own.** On a route with a `budget` condition, a user who has reached that limit is
  served by the cheaper branch without a further bound. To stop the user at some point, give the plan a second limit
  that no condition of the route reads. Put every expensive branch behind a condition too: a branch without one is
  open to every user when the branches before it are paused.
- **App keys and deployments have no limits of their own.** Plans, users and virtual keys do. A file that sets one is
  refused ([Settings that are refused](#settings-that-are-refused)).
- **Most provider formats and both billing exporters are Beta** ([Providers](#providers)). Test them with your own
  account first.
- **`finish_reason` has the four values of Chat Completions.** A reason they do not cover reads as `stop`, also when
  the model failed after some text (Gemini's `MALFORMED_FUNCTION_CALL`, for example).
- **A tool call can hold arguments that are not JSON.** The model may write them wrong, or the output limit may cut
  them (`finish_reason` `length`). The client gets the text as the model wrote it, as from the provider itself. When
  the conversation goes on, a provider that takes only objects gets `{"INVALID_JSON": "<the text>"}`.
- **A translated answer keeps what Chat Completions has a place for.** Citations, `system_fingerprint`, `service_tier`
  and generated audio of the provider do not reach the client. A chat client has no way to use a provider's own
  tools (web search, code execution), to send audio or to name a file the provider stores.
- **An answer the provider refused is charged** by the tokens the provider reported, and the client's `usage` says 0.
  The ledger row has the counts.
- **An admin change reloads the whole billing section on every replica**: all users, accounts, keys and plans. The
  more there are, the slower each change is: with 2,000 users, expect about 16 changes per second.
  Create users ahead of time, not during a request.
- **Plans live in the file, users in the database.** A replica whose file lacks a plan refuses that plan's users
  with 403 `plan_unknown`. Add a plan to every replica before you use it, and move its users before you remove it.
  `GET /v1/admin/billing/status` lists the users concerned.
- **Very large tool calls and stream events cost memory.** The largest tool call the default caps let through, 31 MiB
  of arguments, takes about 400 MiB while the stream ends, and about 1 GiB when the arguments are not valid JSON. One
  Gemini event of a million tiny parts takes about 1.7 GiB.
  `PROVANT_MAX_STREAM_CONTENT_MB` (default 32) and `PROVANT_MAX_STREAM_LINE_MB` (default 16) bound one stream. Lower
  them on small machines ([memory sizing](OPERATIONS.md#memory-sizing)).
- **One long core call can delay others.** It holds one of the `PROVANT_CORE_CONCURRENCY` slots until it ends. Lower
  `limits.max_body_bytes` if your clients do not need 32 MiB requests.
- **Many routes that refer to each other are slow to check.** Keep chains of `ref` short if a start or a reload
  takes long.
- **Numbers with an exponent of 50 or more** (`1e50`, `1e-50`) are passed on as written inside tool arguments and
  schemas, but have no value. Where Provant needs a number, it answers 400.
- **A spend report reads every ledger row of its period.** The core adds them up in chunks of
  `PROVANT_REPORT_CHUNK` rows (default 5000). Ask for shorter periods on a large ledger; a report stops with an error
  after `PROVANT_REPORT_TIMEOUT` seconds (default 60).
- **An estimate is not the provider's count.** Set a model's `bytes_per_token` to what you see in your own traffic,
  and look at `estimated_parts` to find estimated charges.
- **There is no admin UI.** Use the API, [`openapi.yaml`](../openapi.yaml) or [MCP](#mcp).

## License

Provant and its core are licensed under the Apache License 2.0 ([LICENSE](../LICENSE), [NOTICE](../NOTICE)). The
binaries and the image contain third-party software under its own licences:
[THIRD_PARTY_LICENSES](../THIRD_PARTY_LICENSES) has the texts, and [docs/LICENSING.md](LICENSING.md) says what is
linked where and how to relink Provant with a modified library.
