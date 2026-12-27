# Wire hooks

Decide exactly what your clients see and what your providers get, in a few lines of configuration.

- **Your brand, not your supplier's.** Clients read your model name and your request ids.
- **Your error messages.** Replace a provider's error with your own status and text.
- **Only the fields you allow.** Everything else stays inside the gateway, in JSON answers and in streams.
- **Your defaults.** Set, add or remove options such as `temperature` before a request is sent.

Hooks run inside the gateway, with no scripts and no network calls. Set them once for every route, or per
route. They live under `hooks` at the top of the JSON file, beside `config` and `billing`. A
[failed reload](OPERATIONS.md#reloading-the-configuration) keeps the previous rules, and a running request
keeps the rules it started with.

| Hook | What you control |
|---|---|
| [`on_request`](#change-a-request) | the options a provider gets |
| [`on_response`](#choose-what-a-client-sees) | names, ids, fields and headers of an answer |
| [`on_stream_event`](#streams) | the events of a stream |
| [`on_error`](#write-your-own-errors) | what a client reads when a provider fails |

## Example

This file hides the supplier on every route. On the route `public` it also sets a default temperature and a
prompt cache key for each session. The route uses [external authorization](SETTLEMENT.md) and
[native reasoning history](CONVERSATIONS.md#native-reasoning-history).

```json
{
  "hooks": {
    "on_error": [
      {
        "when": {"origin": "provider", "status": [400, 413, 422]},
        "respond": {"status": 400, "body": {"error": {"message": "The request was rejected.", "type": "invalid_request_error", "code": 400}}}
      },
      {
        "when": {"origin": "provider"},
        "respond": {"status": 529, "body": {"error": {"message": "The model is temporarily unavailable.", "type": "overloaded_error", "code": 529}}}
      }
    ],
    "on_response": {
      "model": "route", "id": "request",
      "allow": ["id", "model", "output", "usage", "incomplete_details"],
      "allow_items": ["type", "status", "summary", "encrypted_content"],
      "allow_parts": ["text", "annotations"],
      "delete_headers": ["X-Provant-Deployment", "X-Provant-Cost"]
    },
    "on_stream_event": {"strip_framing": true, "delete": ["obfuscation"]},
    "routes": {
      "public": {
        "on_request": {
          "add": {"temperature": 0.4},
          "delete": ["metadata"],
          "set": {
            "prompt_cache_key": {"from": "attributes.session", "fallback": "account"},
            "prompt_cache_retention": "24h",
            "safety_identifier": {"from": "account"}
          }
        },
        "on_response": {"item_ids": "request"}
      }
    }
  }
}
```

- Hooks directly under `hooks` apply to every route. `hooks.routes` adds hooks for one route, by its exact public
  name.
- Without `hooks`, every endpoint behaves as the [reference](REFERENCE.md) describes.
- A mistake inside `hooks` rejects the file: a misspelled member, an unknown route, an unsupported operation or
  an invalid status.
- The section may have up to 256 KiB, and each list of field names 1 to 128 distinct names.

## Change a request

`on_request` edits the request just before it goes to a provider, after it was admitted and translated. It works
on Chat and Responses targets, not on embeddings.

| Operation | Effect |
|---|---|
| `delete` | removes the option |
| `add` | supplies the option if the request has none |
| `set` | supplies or replaces the option |

These options can be edited:

| Option | Value |
|---|---|
| `temperature`, `top_p`, `frequency_penalty`, `presence_penalty`, `seed` | a number |
| `parallel_tool_calls` | true or false |
| `reasoning_effort`, `verbosity`, `prompt_cache_retention`, `prompt_cache_key` | a nonempty string |
| `metadata` | a map of strings |
| `safety_identifier` | only a value from the authorization result (below) |

- Global edits run first, then those of the route. An option can occur only once in each of the two.
- Provant puts each option where the provider's format wants it, `reasoning.effort` and `text.verbosity` on
  Responses for example. A Responses target gets no penalties and no `seed` from a hook.
- Every retry or fallback starts again from its own translation.
- Use only options that every target of the rule supports. An option can change how many tokens a model uses, and
  the provider decides whether it follows a cache hint.
- Nothing else can be edited: not messages, tools, route, target, limits, labels, keys, prices or settlement.
  A hook cannot run code or read headers, files or environment variables.

### Values from the caller's identity

With `external_auth`, `set` can fill `prompt_cache_key` and `safety_identifier` from the authorization result:

```json
{"from": "attributes.session", "fallback": "account"}
```

`from` is `user`, `account` or `attributes.NAME`, and `fallback` is optional. If the value is missing, the request
is refused before it is sent. A client still cannot supply fields that belong to the server. The value you choose
is shown to the provider, not to the client.

## Choose what a client sees

`on_response` filters a copy of the answer, in JSON and in streams. The ledger always reads the original.

| Setting | Effect |
|---|---|
| `model: "route"` | shows your public model name |
| `id: "request"` | shows Provant's request id, with the prefix of the protocol |
| `item_ids: "request"` | gives output items ids of your own, the same in the answer and in its stream |
| `allow` | the optional fields kept on the answer, on an event and on the `response` inside it |
| `allow_items` | the fields kept on output items |
| `allow_parts` | the fields kept on the parts of an item's `content` and `summary` |
| `allow_usage` | the fields kept directly under `usage` |
| `delete` | removes optional fields by name |
| `delete_headers` | removes optional `X-Provant-*` headers, except the replay status, and `Retry-After` |

When a global rule and a route rule both apply, the stricter result wins: deletions add up, only fields on both
`allow` lists stay, and a renamed value stays renamed.

**The supplier stays hidden by default outside the content.** Whatever the lists allow, service fields hold only
null, a number, true or false, or a word of the protocol. `tools`, `tool_choice` and `text` repeat the client's own
request. Only an id, or a model name you did not rename, still comes from the provider. A field that you add to a
list and the protocol does not know is passed on as the provider wrote it.

**The content is passed on as the provider wrote it**: the model's text with its `annotations` and `logprobs`, tool
calls (`name`, `call_id`, `server_label`, `arguments`), `encrypted_content`, and what a tool run by the provider gave
(`action`, `input`, `result`, `output`). `allow_parts` can leave out whole fields of it. A hook is not a text filter, so a model
can still name its supplier in its own words.

Fields the protocol needs always stay: ids, content, choices, output, tool calls, the usage object, event types and
indices. [View.lean](../core/Impl/Edge/View.lean) has the full list. A provider's own headers are never passed on.

### Renamed ids

- Use `id: "request"` on routes without saved conversations. A saved conversation keeps its own handle.
- `call_id`, arguments and text do not change with `item_ids`. With native reasoning, the original id travels
  inside the [authenticated envelope](CONVERSATIONS.md#native-reasoning-history). A passthrough route without native
  reasoning refuses `item_ids`.
- MCP approvals get public ids too. The client sends the public id back in `approval_request_id`. It works only for
  the same caller and destination, and a changed or foreign id is refused. An attempt can have up to 256 different
  approvals, with original ids of up to 1,024 bytes.
- Rename under `on_response`. A rule set only for stream events does not cover whole answers.
- With external authorization, the minimum privacy rules apply even without hooks.

## Streams

`on_stream_event` can narrow a stream further than `on_response` does.

- `strip_framing: true` rebuilds each event from its JSON and drops the provider's comments, retry lines and
  transport ids.
- `allow_events` lists the event types you accept. Any other type stops the stream instead of losing a piece
  silently, so do not use it on routes whose tools send events you have not listed.
- The last event is sent only after the charge is committed.

**If an event cannot be shown safely**, the stream ends with an error event and the text not sent is not charged.
If nothing had been sent yet, the attempt fails and the router decides what follows; under external settlement an
ambiguous call is not retried. The evidence is kept for review under external settlement. In standalone mode the
failed delivery is not charged.

## Write your own errors

`on_error` replaces what a client reads when a provider fails. Refusals by Provant itself, such as a missing key,
an empty balance or an invalid request, keep their own text.

- Up to 64 rules globally and 64 per route, read in order. The first matching rule of the route wins, then the
  first global one.
- `origin` must be `provider`.
- `status` lists the provider's HTTP statuses, 400 to 599. Without a list, or with an empty one, the rule catches
  every provider failure.
  For an error inside a stream, Provant uses its numeric code, or 502 if it has none.
- `respond` holds the status, 400 to 599, and a JSON object of your own. Nothing of the provider's answer is added,
  and the body may not contain a configured key, a private address or a URL.

**End with a rule that has no status list.** Without a match the client gets the standard error, which has keys
and addresses removed but may still name the provider.

A replaced error changes only what the client reads. Retries, provider health, logs and
[settlement](SETTLEMENT.md) go by the original one. If a later attempt succeeds, the client sees no error at all.
When no provider was tried, the error is Provant's own.

**After a stream has started**, its HTTP status is already sent. Chat then gets an error data frame, and Responses
an `event: error` with your message and code. Give your `error` object both a `message` and a `code`, so that it
works on both. A client should not conclude from an error whether the call was charged: retry with an
`Idempotency-Key`.

## What is proved

Hooks are read and carried out by the Lean core, in [core/Impl/Edge](../core/Impl/Edge/Policy.lean). What the core
cannot read or may not show becomes a failure, never an unfiltered answer.
[Edge.correct](../core/Edge.lean) covers those functions for any provider, any bytes and any order of steps:

- **Errors.** With a rule without a status list, a client of a failed route reads one of your own answers. Two
  provider errors with the same status look the same.
- **Streams.** Everything written comes from an event the policy has shown, from your own error or from Provant's.
  Nothing is written before the first content or after the end.
- **Charges.** The closing event is written only when the charge is known.
- **Hidden fields.** A field the policy does not keep is not written, at any level it covers. The text around a
  sealed value does not depend on that value.
- **Malformed answers.** Whatever a provider writes where the protocol has an object, a list or a text is dropped
  if it is something else.
- **Service fields.** Beside the content stands only null, a number, a truth value or a word of the protocol. An id
  and a model name are a text or null. What repeats the request does not depend on the provider.
- **Routing.** With external authorization, the readable part of a `provant` block does not reveal the route or who
  made it.
- **Configuration.** A file loads only if every route's policy is sound: edits stay within the listed options, an
  identity comes from the authorization, your errors are 400 to 599 and hold no configured secret, and an event
  shows nothing that a whole answer hides.

These statements do not cover the content itself, the JSON reader and printer, the C bridge between Go and Lean,
HTTP and TLS, the cipher or the database. Tests run the whole path against synthetic providers:
`go test ./internal/gateway -run 'TestEdge|TestWireHooks|TestNativeHistory|TestInBandHTTPError'`.
