# Saved conversations

Send only the new message. Provant keeps the rest of the conversation and lets it continue on any model.

- **Smaller requests.** The client sends the answer's ID instead of the whole history.
- **Free choice of model.** Each turn can go to another model or provider, and each gets its own reasoning back.
- **Branches for free.** Continue the same answer twice, and you have two independent branches.
- **Encrypted at rest**, with a key of yours.

Saving is off until you name the routes it applies to. An answer's ID stands for one fixed branch: that answer,
its input and everything before it. Clients that send the whole conversation themselves need none of this.

- [Enable it](#enable-it)
- [Continue a response](#continue-a-response)
- [Chat SDK replay](#chat-sdk-replay)
- [Edit, compact and branch](#edit-compact-and-branch)
- [When the model changes](#when-the-model-changes)
- [Limits and failure behavior](#limits-and-failure-behavior)
- [Stateless clients with a moving instruction](#stateless-clients-with-a-moving-instruction)
- [Native reasoning history](#native-reasoning-history)

## Enable it

Add a top-level `history` section to the gateway's file, next to `config` and `billing`:

```json
{
  "history": {
    "routes": ["smart"],
    "key_file": "/run/secrets/history.key",
    "ttl_seconds": 86400
  }
}
```

| Field | Meaning |
|---|---|
| `routes` | the routes that can save answers; other routes work as before |
| `key_file` | a file with a 32-byte encryption key in standard base64, used for nothing else |
| `ttl_seconds` | how long a conversation can be continued, counted from its first saved answer |
| `chat_replay` | optional [Chat SDK replay](#chat-sdk-replay) on the listed routes: `private` or `reasoning`; omit to disable |

Create the key once, in a private directory:

```sh
(umask 077; set -C; openssl rand -base64 32 > history.key)
```

- Give every replica the same key file, read-only.
- Keep the key apart from the database and its backups. If you lose or replace it, the saved
  conversations cannot be continued. A restored database needs the key it was written with.
- Each provider these routes use needs a non-empty key file in `secrets`. A saved call is refused
  when the credentials come from the environment, as `AWS_*` variables do.

## Continue a response

Send the first request to `POST /v1/responses` with `"store": true`:

```json
{"model":"smart","store":true,"input":"Compare these two proposals."}
```

Read `id` from the response, or from the completed response at the end of a stream. Send it as the
parent of the next request, with only the new input:

```json
{"model":"smart","previous_response_id":"resp_pv_example","input":"Which is cheaper?"}
```

On `POST /v1/chat/completions`, send `"store": true` with the first request, then the previous
completion's `id` in the `X-Provant-Parent` header with only the new messages. You can also send
the whole transcript: the part before the new messages must then be unchanged.

Rules for these routes:

- **Same caller.** A branch belongs to the key, user, route and endpoint that created it. After a
  virtual key is rotated or an app key is replaced, the branches saved under the old secret cannot
  be continued.
- **What is saved.** A request with a parent is always saved. A request with neither `store` nor a
  parent is not. `"store": false` cannot be combined with a parent.
- **Send instructions and tools again.** `instructions` and `tools` are not taken from the parent.
- **Do not send reasoning back** with this protocol. A request that carries private reasoning fields,
  or any text that contains `provant:{`, is refused with 400, saved or not. The only exception for
  reasoning text is explicit [Chat SDK replay](#chat-sdk-replay) in `reasoning` mode.
- **No pass-through.** Responses targets get a translated request here, not the client's body as it
  was sent. Built-in tools and other features that need the provider's own state can be refused.

If a client library picks the parent for you, check the request it sends after a tool call and after
a page reload. Without a parent the gateway starts a new conversation; it never looks for a matching
text.

Do not let untrusted clients share one app key and choose the `user` value themselves: a client that
learns another user's ID can continue that user's conversation. Give them
[virtual keys](REFERENCE.md#virtual-keys), which are bound to a user.

## Chat SDK replay

Use this when the SDK resends the full `messages` array but drops the assistant's `provant`
member. On `/v1/chat/completions` the gateway can keep that member, including tool signatures,
for both whole and streamed answers. It never searches for a matching chat by text.

**Operator:** set `"chat_replay": "private"` inside `history` above. This keeps reasoning off the
client wire. Set `"chat_replay": "reasoning"` only if clients may read the model's plain reasoning
text and can echo it unchanged. That setting exposes potentially sensitive thinking or summaries
on explicit replay requests, not seals, signatures, or encrypted artifacts. It does not change
ordinary Chat or Responses calls. Use `private` for SDKs that discard reasoning too.

**Client:** use a dedicated virtual key or a trusted backend that authenticates the user. On
**every** turn pass `store=True` and one `X-Provant-Replay` header. Start with `start`; after
success, keep the returned completion `id` with this chat and use it for the next turn. Do not mix
this with `X-Provant-Parent`, `previous_response_id`, or IDs from another protocol. For example,
with an OpenAI Python client configured for Provant on a trusted backend (`user` comes from
your authenticated session; with a per-user virtual key you can omit it):

```python
messages = [{"role": "user", "content": "Compare these two proposals."}]

def send(parent):
    return client.chat.completions.create(
        model="smart", user="alice", messages=messages, store=True,
        extra_headers={"X-Provant-Replay": parent},
    )

first = send("start")
m = first.choices[0].message
answer = {"role": "assistant", "content": m.content}
if getattr(m, "reasoning_content", None):
    answer["reasoning"] = m.reasoning_content
messages += [answer, {"role": "user", "content": "Which is cheaper?"}]
second = send(first.id)
```

- Send the full unchanged prefix, including instructions and tool results, then new messages.
  Only the gateway can add assistant turns. Preserve the exact text, role, content (including
  `null` for a tool-only answer), ordered `tool_calls` with IDs, types, names and argument
  strings **including whitespace**. Do not add SDK defaults or client-supplied private fields.
  For a tool call, include its `tool_calls` in `answer` and append one `role: tool` result per
  call with the original `tool_call_id` before another user message. Resend the tool definitions.
- In `reasoning` mode, if reasoning was shown, echo `reasoning` **or** `reasoning_content`
  (two nonempty strings must agree; `null` and `""` count as absent). A reasoning-only reply
  with no tool calls may have `content: null` instead of `""`. For `stream=True`, concatenate one alias, not both,
  and concatenate `content` and each call's `function.arguments` deltas in order. Assemble calls
  by `index` and omit that stream-only index from the final call. The chunks share one `id`;
  use it only after a successful finish and `[DONE]`, never after a cut or error.
- Keep the same key, resolved user and account, route, replay mode and end-user fields (`user`,
  `safety_identifier`, `X-User-Id`, including omissions). A nonempty resolved user is required.
  This also binds client identifiers that a virtual key overrides for the provider. Keep IDs
  confidential; use TLS and exclude replay headers and bodies from proxy logs.
- `X-Provant-Replay-Status` reports **input restoration**, not delivery: `new` for a new root,
  `hit` for an exact match. The core still checks the prefix (including tools), issuer, model,
  account and applicable end-user binding before sending any sealed item to a provider. A changed
  tool definition or issuer can therefore prevent reuse even on a hit.
- A replay refusal is HTTP 400: `miss` for unavailable history (unknown, expired, purged, damaged
  or out of scope), `mismatch` for a different transcript or invalid continuation on an accessible
  branch, `invalid` for invalid setup or input such as conflicting aliases. There is no automatic
  fallback. With no replay header the ordinary rules above apply, **not** a lookup. To stop saving,
  omit the header and parent, and set `store` to `false` on a history route.
- Each ID names one immutable branch. Continue twice to branch; for edits go back to an unchanged
  parent or start a fresh chat without assistant history. The same [encryption, non-sliding TTL,
  size and backup limits](#limits-and-failure-behavior) apply. Disabling replay stops access, not
  expiry cleanup. Only a completed answer committed with its charge can become a parent.

## Edit, compact and branch

- **Try two answers**: send two requests with the same parent.
- **Edit an older message**: continue from the last unchanged answer before it and send the
  replacement.
- **Compact**: replace the part you drop with your own summary and the messages you keep. Keep tool
  calls and their results together.
- **Change the beginning**: leave out the parent and start again with `"store": true`.

The original branch stays available until it expires.

## When the model changes

The next model gets the visible transcript. The gateway only replays a sealed block to its original
source, subject to the core's history checks. The source includes the model, the provider's settings
and its credential. Rotating that credential invalidates earlier seals, even within the same account.

`X-Provant-Parent`, stored Responses and `chat_replay: private` never send another source's reasoning.
In `chat_replay: reasoning`, a target with `foreign_reasoning: as_text` or `as_reasoning` may receive
**the text the client saw and returned**, according to its [adapter policy](REFERENCE.md#providers-models-and-deployments).
No signature or opaque artifact goes with it. If a closing block's reasoning differs from the text
shown in the stream, the gateway refuses a request that enables this projection. Keep the default
`drop` when the text should stay with its source.

A tool cycle must finish where it started. When the last answer called a tool, the request with the
tool results is refused with 400 if the route picks another deployment, for example because the first
one is down. Send it again later, or go back to the answer before the tool call.

Not every provider returns a readable reasoning summary. Neither the quality of an answer after a
switch nor a prompt cache hit is guaranteed.

## Several accounts of one provider

A provider can refuse a signed reasoning block that another of its accounts made. When a route can send
one conversation to two accounts, give each deployment an `account_scope`, a name of your own for the account,
and set `"stick": "chat"` on the route:

- `account_scope` returns each block only to the account that made it;
- `"stick": "chat"` keeps a conversation on its deployment until that one is paused.

Without `account_scope`, blocks go to every deployment with the same `issuer`, and the provider's refusal
reaches the client as an error.

## Limits and failure behavior

- **Lifetime.** A continued answer expires with its parent. A conversation therefore ends
  `ttl_seconds` after its first saved answer, however active it is.
- **Size.** A branch holds at most 2,048 saved answers and 32 MiB of text. The model's context window
  applies as well.
- **Unavailable parents.** An unknown, expired, damaged or foreign parent gives 400
  `invalid input or unavailable conversation`. The gateway does not say which. Chat SDK replay
  reports all four as `miss` for a well-formed ID.
- **Cut streams.** An answer and its charge are written in one transaction. A stream cut after some
  content can be charged, but it is not saved and its ID cannot be a parent.
- **No reading or deleting.** There is no endpoint to read, list or delete saved answers, and none
  for `/responses/compact`. They are deleted from the database after they expire.
- **Data at rest.** Prompts, answers and tool data are encrypted with AES-GCM. IDs, links, sizes and
  expiry times stay readable in the database. Expiry does not remove them from your backups: give the
  backups their own retention.

A saved conversation is not a provider's prompt cache. `"store": false` does not turn off the
provider's cache, and a cache entry cannot be a parent. See
[prompt caching and usage](REFERENCE.md#prompt-caching-and-usage).

## Stateless clients with a moving instruction

This section is about clients that send the whole conversation and save nothing in the gateway.

The gateway sends a reasoning block back to a provider only when everything before the block is
unchanged. Some clients append a system instruction after the newest message and move it to the new
end with the next request. That changes what precedes the older blocks, so they are dropped.

For such clients, set `"request_tail": true` on each deployment they use, in `config.deployments`.
When the usual check fails, the gateway tries once more as if the final instruction still stood where
it was. The request is sent as the client wrote it, and the client must still send the original
reasoning block.

- It works for `anthropic/anthropic`, `gemini/*`, `responses/*` and for Chat Completions deployments
  that return reasoning in `reasoning`, `reasoning_content` or `reasoning_details`.
- The module, issuer, account, model and end user must be the ones that wrote the block.
- The instruction must be plain text and follow a user message. After tool results, one other system
  instruction may stand between them; it must stay unchanged.
- It has no effect on saved conversations or on a deployment with `account_scope`.
- On a Responses deployment it replaces pass-through with translation, so built-in tools are refused.

Enable it only if the final instruction really belongs to a single request: the gateway cannot tell a
moved instruction from an edited one. As with any stateless replay, the client could have changed the
text. Use saved conversations when the history must be authentic.

## Native reasoning history

For `/v1/responses` only, on a deployment whose provider accepts its own reasoning after earlier
messages change, set `"reasoning_history": "native"`. Use a stateless route, request
`"include": ["reasoning.encrypted_content"]`, and return each reasoning item unchanged. The SDK may
omit the output-only `status`: the gateway restores the original value and rejects substitutions.
You may move a system message, change tools, or shorten a tool result. This **does not authenticate the
transcript**. Do not use this mode with a provider that requires the original prefix.

- The deployment needs a `responses/*` module, a provider key file and an issuer. Omit `request_tail`
  or set it to `false`. Only `foreign_reasoning: drop`, `account_bound: true` and `model_rule: exact`
  are compatible; omitted values use those restrictions in this mode.
- Provant sets `store: false` and refuses storage, conversations, previous-response and item references.
  Saved conversations take a different path; this setting does not relax their replay checks.
- Provant wraps `encrypted_content` with authenticated encryption and binds it to the caller, route,
  deployment, provider credentials, issuer, model and the rest of that reasoning item. There is no
  extra trailing block. With [item aliases](HOOKS.md), that same seal authenticates the public ID
  and holds the original ID and filtered fields for recovery. Never rewrite a `call_id` to match an
  item ID. A missing, foreign, modified or unrecognized item is not replayed. A key
  rotation can therefore invalidate earlier items. Keep the state secret consistent across replicas.
- Use distinct authenticated identities. A shared key with no user identity is **one caller**.
  Client-supplied `user`, `safety_identifier` and `X-User-Id` can narrow replay, not establish identity.
  Check actual provider behavior, not just HTTP success: a provider can ignore a valid item.
