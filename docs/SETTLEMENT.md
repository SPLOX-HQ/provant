# Bring your own wallet

Keep your users, subscriptions and balances where they are. Provant asks your service whether a call may
run, meters the answer, prices it, and tells your wallet what to debit.

- **One debit per call.** Every repeat carries the same id, so your wallet can recognise it and debit once.
- **No debit on a guess.** A call with missing or doubtful usage goes to a review list instead.
- **Nothing is forgotten.** The debit is stored in the same transaction as the usage and is sent again until
  your wallet confirms it, also after a restart.
- **Several prices for one answer.** Name a price book for each way to pay, such as `subscription` and
  `retail`. Your wallet gets every price and picks the one that applies.
- **Your provider cost stays separate**, so the margin is visible on every call.

Choose a policy:

| Policy | Before the call | After the answer | Use it when |
|---|---|---|---|
| `postpaid` | Your service allows or refuses | The wallet is debited for the actual usage | You want the simplest integration |
| `reserved` (default) | The wallet holds the highest possible price | The wallet is debited for the actual usage, and the rest is released | A debit must never exceed what the customer has |

The prices are alternatives: debit one of them, never their sum. Without a wallet service, Provant's own plans
and balances keep working, and price books can be added there for reporting.

## How a call runs

1. Your client calls Provant with a JWT from your identity service.
2. Provant checks the token and asks your authorization URL whether this call may run.
3. Provant picks the provider and stores the call in its database. With `reserved`, your wallet then holds the
   highest possible price.
4. The provider answers, and Provant prices the actual usage in every price book.
5. Your wallet gets the debit and confirms it.

You provide two HTTP endpoints, one that authorizes and one that debits. They can be one service.

## Configure it

These fields go at the top level of the file, beside `config` and `secrets`. Replace `example` with your public
route.

```json
{
  "virtual_key_route_key": "internal-router",
  "external_auth": {
    "issuer": "https://identity.example.org",
    "audience": "models",
    "jwks_file": "/run/auth/public.json",
    "url": "https://policy.example.org/authorize",
    "secret_file": "/run/auth/authorization"
  },
  "identity_scope": ["workspace"],
  "billing": {
    "plans": {"meter": {}}, "default_plan": "meter", "unit": "requests",
    "pricing_version": "v17",
    "price_books": {
      "prepaid": {
        "unit": "microUSD", "round": "total",
        "routes": {"example": {"input": 500000, "cache_read": 200000, "cache_write": 500000, "output": 2000000, "reasoning": 2000000}}
      },
      "included": {
        "unit": "points", "round": "bucket", "merge_reasoning": true,
        "routes": {"example": {"input": 120000, "cache_read": 10000, "cache_write": 120000, "output": 300000, "reasoning": 300000}}
      }
    },
    "settlement": {"mode": "external", "policy": "postpaid", "url": "https://wallet.example.org/v1", "secret_file": "/run/auth/settlement"}
  }
}
```

- `virtual_key_route_key` names a key of `config.keys` that is limited to the routes you sell. It only selects
  routes: a client cannot log in with it here.
- Start with a fresh database, and keep the admin API private: on its own listener or behind a strict allowlist.
- Never mount the key that signs your JWTs. Provant needs only the public one.

### Price books

A book has a unit, a rounding rule and one entry for each public route, with all five rates: `input`,
`cache_read`, `cache_write`, `output` and `reasoning`. A rate is a whole number of units **per one million tokens**.

| `round` | How a price is rounded |
|---|---|
| `total` | all parts are added, then rounded up once |
| `bucket` | each part is rounded up, then added |

- With `merge_reasoning: true`, output and reasoning are rounded together and must have the same rate. The token
  counts sent to your wallet stay separate.
- You can have 1 to 128 books. A rate of 0 is a price. A missing, negative or fractional rate rejects the file.
- Units are names: Provant does not convert between them.
- Amounts are whole numbers of up to 64 bits (signed). Read them as integers, never as floating point.
- `pricing_version` reaches your wallet as your version and a digest of the books, so each debit names the exact
  prices it used. A call keeps the prices it started with, also across a reload.

**To change the wallet's URL, the policy or the authentication**, stop Provant after its pending debits are
delivered, then start it with the new settings. Use a new database for a different wallet.

### What changes in this mode

Your services own the users and the money, so these local features cannot be combined with it: local prices, users,
accounts and virtual keys, balances, spend windows, overdraft, classifiers, usage webhooks and the Stripe and
Metronome exporters.

`charge` in the ledger and in reports counts requests here. The money is in `pricing` of the
[usage export](EXPORT.md) and in your wallet's confirmations. `cost` is still what the provider charges you. Do not
bill a second time from the export.

## Authorize a call

All calls between Provant and your services are JSON POSTs over HTTPS. Plain HTTP is accepted only for a loopback
address. Redirects and proxies are not used. Each service checks `X-Gateway-Secret` against its own secret file,
refuses other callers and rejects unknown or repeated fields. Keep the services on a private network, and never log
the token or this header.

**The token.** The client sends `Authorization: Bearer <JWT>` to Chat Completions or Responses. Provant accepts only
EdDSA tokens signed by a key of the JWKS file (Ed25519, chosen by `kid`), with the configured issuer, a valid `exp`,
a valid `nbf` if there is one, and the configured audience. Without an `audience`, use an issuer that serves only
Provant. To rotate keys, replace the JWKS file atomically. Listing models is the task of your identity service.

**The question.** Your authorization URL gets the client's token and this body, without the conversation:

```json
{"id": "req_123", "model": "example", "api": "chat"}
```

`api` is `chat` or `responses`. Only this answer, with status 200, lets the call run:

```json
{"allowed": true, "user": "u1", "account": "a1", "model": "example", "attributes": {"workspace": "w1"}}
```

- Check everything here: who owns the account, whether access is still valid, whether this model is allowed and
  whether the customer can pay. A signed token alone is not enough.
- Answer 402 when the customer cannot pay.
- Provant asks for every call and caches no answer.
- `attributes` are optional verified strings. `identity_scope` names those that separate customers, such as a
  workspace: idempotency keys and history then never cross them. A missing attribute counts as empty, so require it
  in your service when it separates tenants.
- A client cannot choose the payer or the price through labels or metadata.

Clients see public route names, and the state a client carries between requests is sealed to its identity. Clients
must return those fields unchanged; a new token does not break a conversation. State from a gateway that did not
seal it is refused, so finish or migrate such conversations before you switch them over.

After this, Provant claims the `Idempotency-Key`, if there is one, and stores the call **before** it goes to the
provider.

## Postpaid

Nothing is held. Before you allow a call, store its `id` with the verified customer and model. A call you allowed
may never lead to a debit, for example when a key is repeated, and that costs nobody anything.

When the usage is confirmed, Provant sends `POST <url>/commit`. With the books above:

```json
{
  "id": "req_123", "account": "a1", "user": "u1", "attributes": {"workspace":"w1"},
  "model": "example", "pricing_version": "v17:example-digest",
  "amounts": {"prepaid": {"value": 8, "unit": "microUSD"}, "included": {"value": 3, "unit": "points"}},
  "tokens": {"input": 7, "cache_read": 1, "cache_write": 0, "output": 1, "reasoning": 1}
}
```

Your wallet then:

1. checks that the id belongs to this customer and model, and that every book and unit you expect is there;
2. picks one amount and stores the choice, the debit and a receipt under the id, in one transaction;
3. answers `200 {"id":"req_123"}`, with no other field, only after that transaction is durable.

Give the same answer to an identical repeat, and refuse one that differs. Do not choose again or recalculate the
price; zero is a price too. If a rule of yours debits less, keep the full price beside it. A token that expired
after the call was allowed does not void the debit. Keep the ids of calls that are not settled.

**This policy sets no hard budget.** Calls that run at the same moment all see the same balance. Use `reserved` when
the debits must stay within it. `text_bound_overhead` belongs to `reserved` and is rejected here.

## Reserved

The wallet sets money aside before the call. Set `policy` to `reserved`, or leave it out.

**1. Hold.** `POST <url>/reserve`, before the provider is called:

```json
{
  "id": "req_123", "account": "a1", "user": "u1", "attributes": {"workspace":"w1"},
  "model": "example", "pricing_version": "v17:example-digest",
  "amounts": {"prepaid": {"value": 2100, "unit": "microUSD"}, "included": {"value": 550, "unit": "points"}}
}
```

Check the customer again, hold the amount of one book and name it: `200 {"id":"req_123","book":"included"}`. Answer
402 or 403 if you refuse. After an unknown book, a timeout or a malformed answer, the provider is not called and
Provant releases the hold.

**2. Debit.** `POST <url>/commit` repeats the id, customer, model and version, with the **actual** `amounts`, the
`book` you chose and the five `tokens` counts. Check them against the hold, then debit and return the rest in one
transaction. Do not recalculate the price.

**3. Or release.** `POST <url>/release` with `{"id":"req_123"}` returns the whole hold. Remember a release that
arrives before its hold, so that a late hold cannot revive the call.

Answer `200 {"id":"req_123"}` to 2 and 3. Accept identical repeats and refuse different ones, also after a restart.
These calls carry no JWT.

### How much is held

By default Provant holds the highest price the model allows: its whole `context` for each kind of input, and its
`max_output` for output and for reasoning. So a model with a large context needs a large hold even for a short
request.

`billing.settlement.text_bound_overhead` can lower the hold for requests of plain text. It maps a deployment to a
positive whole number. The hold for each kind of input is then the size of the translated request in bytes plus that
many tokens, and the hold for output is the limit the request sets, never more than the model's own. Set it only if you can guarantee that the provider never bills more than this and respects the output limit
it is sent; an average you measured is no guarantee. Requests with references, tools, images or unknown parts still
use the full bound.

- If a provider bills more than the bound, the call goes to review and the hold never grows.
- Set `context` and `max_output` to limits the provider enforces.
- A request can ask for one answer only (`n` is 1). A second target must fit the first hold.
- If the hold does not fit, refuse the call; do not switch to another source of payment without the customer
  knowing.
- The hold limits what your customer pays, not what the provider bills you.

## How each call ends

The core decides, by the same rules for both policies:

| What happened | Result |
|---|---|
| A complete answer, with usage reported by the provider and within its limits | debited |
| Never sent, or refused by the provider with a 4xx other than 408 | cancelled, the hold is released, and the route can try another target |
| The client left before the usage was known, `postpaid` | cancelled without a debit; `pricing.cancelled` is `client_left` |
| The client left before the usage was known, `reserved` | review, and the hold stays |
| Anything uncertain | review, without a debit |

The provider can still bill you for a call whose client left, even after it read most of the answer, so watch how
many there are. A call that Provant cuts because it is stopping goes to review. A call that may already have reached a
provider is not sent again.

`pricing.review` in the [usage export](EXPORT.md) gives the reason:

| Reason | Meaning |
|---|---|
| `upstream_indeterminate` | the call was sent, and no clear answer came back: a timeout, a 408 or a server error |
| `projection_rejected` | the answer could not be shown under your [hooks](HOOKS.md) |
| `client_left` | the client left before the usage was known |
| `incomplete_stream` | the stream did not end properly |
| `estimated_usage` | the provider reported no complete usage |
| `exceeds_reservation` | the price is above the hold |
| `usage_outside_contract` | the reported usage is outside the model's limits |
| `no_verdict` | the core gave no verdict |

### Work through the review list

`GET /v1/admin/settlements/review?after=<id>` returns up to 100 calls in `data`, and `next_after` for the next page.
Start again from the beginning now and then. Compare each call with the provider's records and your wallet by its id,
and settle it there. The list is read-only: Provant never debits or refunds these calls by itself. A row can hold
just the original request to the wallet if the provider's result was lost.

## Delivery and recovery

- **The debit cannot get lost.** The usage, the prices and the debit to send are stored in one transaction. The
  client's last event means that this transaction is done, not that your wallet has confirmed.
- **A debit can arrive more than once**, also from another replica. The id tells your wallet that it is a repeat.
- **Client retries.** Send the same `Idempotency-Key` for retries of one operation; `X-Request-Id` does not prevent a
  second call. A repeat gets 409 with the id of the first call. The key is kept for 24 hours by default, and as long
  as its call is running or in review.
- **After a crash.** A running postpaid call renews its record every five minutes, however long it takes. A record not
  renewed for 26 hours goes to review. With `reserved`, a hold that was never confirmed is released after 26 hours,
  and an old confirmed one goes to review.

**What to watch.** In the `settlements` table, `admitted` calls are running, `commit` and `release` are waiting, `committed` and `released` are
confirmed. Alert on old waiting rows, on rows in `review`, and on the gateway's warnings about delivery and renewal.

### Long generations

By default an answer without streaming may take 600 seconds and a stream 3,600. To remove only these two limits, set
`"limits": {"liveness_only": true}` at the top level. It works with `postpaid` and in standalone mode, not with
`reserved`. Leave `upstream_timeout_seconds` and `stream_max_seconds` out or at zero, or the file is rejected.

A stream still needs its first byte within `upstream_header_timeout_seconds` and each next one within
`stream_idle_timeout_seconds`, both 120 seconds by default. An answer without streaming can be silent until it is
complete, so set a deadline in your client. All other timeouts stay.

## What is proved

| Check | What it covers |
|---|---|
| `PriceBooks.correct` | the prices of every book, their rounding, and the `reserved` protocol |
| `PriceBooks.Postpaid.correct` | the `postpaid` protocol: fixed prices, no payment on unknown, estimated or ambiguous usage, and at most one justified debit per id |
| `Settle.correct` | how each call ends, for the functions the gateway runs |
| `Limits.correct` | the size of a hold |

The two protocols are checked as models: each step is applied one at a time, and a debit and its receipt are stored
together. HTTP, the database, your wallet and a provider's own token counts are outside them. Tests cover the
gateway's side:
`go test -race ./internal/identity ./internal/store ./internal/gateway ./core/tests`, after building the core. For
Postgres, point `PROVANT_TEST_DB` at a test server only.

More: [the specification](../core/docs/SPEC.md), [price arithmetic](../core/PriceBooks.lean),
[postpaid transitions](../core/PriceBooks/PostpaidSafety.lean).
