# Specification of the core

The core is a function. It takes one command and gives one answer; it opens no connection, reads no
clock and keeps nothing between two commands. The Go host sends the requests, stores the rows, draws
the random numbers and passes the time in. This document says what the core answers. The exact
definitions are in [../Spec/](../Spec/), starting at `Spec.answer` in Spec.lean for the main
command set, `Spec.PriceBooks.Prices` in Spec/PriceBooks.lean for `price_books`, Spec/Settle.lean
for `settle` and `receipt`, and Spec/Limits.lean for `retry_after_h`, `fields` and `bounds`. If a sentence here and a
definition differ, the definition holds.

Related documents: [DESIGN.md](DESIGN.md) gives the reasons and the provider documentation behind
the rules, [LAWS.md](LAWS.md) lists the proved laws, and [IMPLEMENTATION.md](IMPLEMENTATION.md)
describes the program that computes these answers.

## Commands

| Subject | Commands |
|---|---|
| Requests and answers | `chat`, `reply`, `chat_routed`, `reply_routed`, `embeddings_routed`, `responses_read`, `responses_reply` |
| Streams | start (for a chat or a Responses client), feed, finish, report |
| Routing | `route`, `route_embeddings`, `explain`, `dialect_of` |
| Usage and money | `usage`, `charge` (of a whole answer or of a stream report), `price_books`, `settle`, `receipt`, `convert`, `window_of`, `meter_value` |
| Limits and ledger | `admit`, `admit_embeddings`, `ledger_step`, `usage_view` |
| Waits, supplied values and bounds | `retry_after_h`, `fields`, `bounds` |
| Configuration | `load` |
| Reports | `report`, `report_merge` |

A command whose name ends in `_h` works through a [handle](#handle). Four more operations exist in
Lean only and are the base of the others: `encode`, `decode`, `decodeStream` and `mapError`. In Lean
the main command set has 47 forms of input (`Spec.Input`) and 34 forms of answer (`Spec.Obs`), both
in Spec/Types.lean. `price_books` takes five counts and a list of books and returns a list of amounts.
`settle` takes what happened to a call and returns a verdict.

Every answer is determined: the same command gives the same answer. Where a provider or a client
would accept several (the order of members, a rewritten call id, the wording of an error), the
specification fixes one.

## Terms

- A **conversation** is a system prompt, tool definitions and a list of turns. A **turn** has a role
  (user, assistant, or an instruction in the middle of a conversation) and parts.
- A **part** is text, an image, a file, a tool call, a tool result, reasoning, or an artifact: a
  provider's block with no common meaning, such as redacted thinking. A part may carry a seal.
- A **seal** is the provider's own block, byte for byte, with a tag that says who issued it, for
  which model and after which history. Providers sign or encrypt reasoning and expect it back
  unchanged; see [Seals and histories](#seals-and-histories).
- A **module** is one provider protocol. A **profile** is a module together with what is known of
  one deployment: issuer, model, limits, reasoning levels, how reasoning is returned.

## The chat client

`chat` turns a client's chat completion request into the provider's request. `reply` turns the
provider's answer into the client's. Both are in Spec/Client.lean.

**Reading a request.** The members are those of [Parameters](#parameters) and `model`, `messages`,
`tools`, `tool_choice`, `reasoning_effort`, `stream`, `stream_options`. Any other member is refused
by name. A top-level member with the value null counts as absent.

- The system and developer messages at the start form the system prompt, joined by blank lines. A
  later one is an instruction at its place in the conversation.
- User content is text, `image_url` (a data URL is taken as bytes, any other as a URL) or `file`
  with `file_data` as a data URL. A `file_id` or an audio part is refused.
- `tools` takes functions only. A tool that a provider runs itself, such as its web search, cannot
  be asked for through the chat API. `tools[i].function.strict`, if present, must be boolean.
  The seal binds the tool definition, distinguishing an omitted flag from both `false` and `true`.
- Consecutive tool messages form one user turn. A tool result whose text is a JSON object or array
  is a structured result.
- `cache_control` on a content part marks a cache breakpoint.
- The end user is `safety_identifier`, otherwise `user`. Two different values are refused.
- The output limit is the smaller of `max_completion_tokens` and `max_tokens`. Without
  `reasoning_effort` the first level of the profile applies.

**The answer.** The client gets a standard chat completion. `id` and `created` come from the host,
`model` is the name the client asked for. The assistant message has `content`, `tool_calls` and one
more member, `provant`. It lists the parts of the turn in order, with their seals. A text is named
there by its length, the arguments of a call are repeated as an object, and everything else stands
there in full.

- A client that sends the message back unchanged gets the exact turn back, seals included.
- Without `provant`, either `reasoning_content` or `reasoning` is plain unsigned reasoning.
  Null and empty strings are absent. Two equal nonempty strings are read once. Conflicting strings
  and non-string values are refused. When `provant` is present its parts are authoritative.
- The message envelopes are checked before grouping. An unrecognised key, even on a leading
  system message, is refused. `name`, and an assistant's `annotations` and `refusal`, are display
  metadata, not content. Legacy `function_call` and `audio` are only accepted when null. This
  check concerns message members, not keys inside nested objects such as a tool's arguments.
- A `provant` that no longer fits the message's content or tool calls is refused. Arguments fit when
  they are the same JSON value; white space and the order of members do not matter.
- The reasoning of a whole answer stands only in `provant.parts`, not in a member
  `reasoning_content` of the message. A stream does show it, in the deltas `reasoning_content` and
  `reasoning`.
- An image the model generated stands only in `provant.parts`.
- The arguments of a tool call that spell no JSON object are not an error: a model can write such a
  text, and the output limit can cut one. The client is shown the text as the model wrote it, and the
  history keeps the object `{"INVALID_JSON": "…"}` with that text, which is what the next provider gets.
- An answer with nothing in it is an answer when the provider says why it ended: the model had nothing
  to say, or the output limit came first. It has empty content and is charged. Without a reason that
  explains it, it is malformed.
- A tool call that Anthropic ran itself stands in `tool_calls` like any other, and its result in
  `provant.parts`. Only the finish reason, which is not `tool_calls`, says that the client has
  nothing to run. Such calls of OpenAI Responses and Gemini Interactions stand in `provant.parts`
  only.
- A refusal by the provider is an answer with `finish_reason` `content_filter`, empty content and
  `provant.refused`, which names the kind of refusal but not the provider's text. Its `usage` shows
  0 tokens, while `charge` counts the tokens the provider reported.

The provider's own response id and model name are removed before the answer is read, so they never
reach the client. Members with no place in the common form are not passed on, whole or streamed:
citations and search results, generated audio, `system_fingerprint`, `service_tier`. Only the
citations of OpenAI Responses and Gemini Interactions survive, inside the seal of their text.

## Modules

| Module | Endpoint | Reasoning that is sealed |
|---|---|---|
| Anthropic Messages | `/v1/messages`; Vertex `:rawPredict`; Bedrock `/invoke`. Also Bedrock Mantle, Foundry, and the compatible endpoints of DeepSeek, Kimi, Doubao, Z.ai, MiniMax and Perplexity | thinking with signature, redacted thinking, server tool blocks |
| Gemini | `:generateContent` of AI Studio and Vertex | thought signatures, thoughts, function calls |
| Gemini Interactions | `/interactions` | every output step |
| OpenAI Responses | `/responses` of OpenAI, Azure and xAI | every output item |
| Bedrock Converse | `/model/{id}/converse` | reasoning text with signature, redacted content, unknown blocks |
| Chat completions | `/chat/completions` | reasoning in the field its dialect uses: `reasoning_content`, `reasoning`, `reasoning_details`, `encrypted_content`, `<think>` tags, or none |
| Mistral | `/chat/completions` | thinking chunks |
| Cohere v2 | `/chat` | thinking content, tool plan |
| Ollama | `/api/chat` | `thinking` |

Anthropic and Bedrock refuse an empty text, and a message or system prompt of nothing but white space, so
both are left out of a request to them. Bedrock Converse is sent no text of white space at all. It takes only
roles that alternate, so messages of one role in a row are sent there as one message.

Every request is stateless: the whole history is sent, and Responses and Interactions requests say
`store: false`. A request a target cannot express is refused with the class `unsupported_feature`
and a `param` that names the message or member, so that a router can try another target. Nothing the
client asked for is silently left out, except the end user, as [Parameters](#parameters) says. The
refusals, besides those listed there and under [Function tools](#function-tools):

| Target | Refused |
|---|---|
| all | a system prompt that is not text |
| Anthropic | an instruction with no user turn next to it, an image or file outside a user turn, a file that is neither PDF nor plain text, no output limit in the request or the configuration, more than four cache breakpoints; on DeepSeek a forced tool call with thinking on |
| Responses, Chat, Mistral, Cohere, Ollama | an instruction that is cleared at the next user message |
| Converse | a reasoning effort, an instruction in the middle of a conversation, tool choice `none`, images and files by URL or of an unknown format |
| Interactions | streaming, an instruction in the middle of a conversation, a tool result marked as an error |
| Gemini | an image in a tool result, an instruction with no user turn next to it |
| Chat, Mistral, Cohere, Ollama | a file, an image in a tool result |
| Cohere | a named tool choice |
| Ollama | a tool choice other than `auto`, an image by URL |

A request is also refused when it has no turn, an output limit of 0, a tool choice that names no
tool, an effort the profile does not list, or a body larger than the profile's limit (32 MiB for a
routed request). It is never shortened to fit.

### Function tools

Chat and Mistral put `strict` on the nested `function`, Anthropic on the tool, Converse on
`toolSpec`. Omission leaves it out. A translated Responses request puts it on the tool, defaulting
an omitted flag to `false` as before. The flag is not part of the JSON schema.

Cohere and both Gemini formats have one switch for the whole request. When every tool asks for
`true`, Cohere gets `strict_tools: true` and Gemini's automatic choice becomes `VALIDATED`
(`validated` for Interactions). A forced selection keeps `ANY` and a disabled one keeps `NONE`.
Without a `true`, automatic choice stays automatic; Cohere gets `strict_tools: false` only for an
explicit `false`. A `true` mixed with an unmarked tool or a `false` is refused on these formats.
Ollama refuses any `true` and otherwise gets ordinary tools. These refusals name the first strict
function. The core asks the provider for enforcement; it does not validate generated arguments.

## Parameters

Each member is written to the target in the form its documentation gives, or the request is refused
with the class `unsupported_feature` and the member's name. The one exception is the end user
(`user` or `safety_identifier`). Only the targets that name it in the table get it; to all others
the request is sent without it. A value that asks for nothing is never a reason to refuse: `n` 1,
`logprobs` false, a `response_format` of type `text`, a penalty of 0, an empty `logit_bias`,
`parallel_tool_calls` true. `n` above 1 is refused for every target.

| Target | Written | Refused |
|---|---|---|
| Chat | all members as given, the end user included; the limit is `max_completion_tokens` where the dialect has no reasoning field, `max_tokens` elsewhere | |
| Mistral | as Chat without the end user, `seed` as `random_seed` | `logprobs`, `top_logprobs`, `logit_bias` |
| Anthropic | `temperature`, `top_p`, `stop` as `stop_sequences`; on Anthropic's own API the end user as `metadata.user_id` | `seed`, `response_format`, `logprobs`, `top_logprobs`, penalties, `logit_bias`; with thinking on, a `temperature` other than 1 and a `top_p` below 0.95 |
| Gemini | `temperature`, `top_p`, `stop`, `seed`, penalties, a JSON `response_format` as `responseMimeType` and `responseJsonSchema` | `logprobs`, `top_logprobs`, `logit_bias`, `parallel_tool_calls` false |
| Responses | `temperature`, `top_p`, a JSON `response_format` as `text.format`, the end user as `safety_identifier` (xAI: `user`) | `stop`, `seed`, `logprobs`, `top_logprobs`, penalties, `logit_bias` |
| Interactions | `temperature`, `top_p`, `stop`, `seed` | `response_format`, `logprobs`, `top_logprobs`, penalties, `logit_bias`, `parallel_tool_calls` false with tools |
| Converse | `temperature`, `top_p`, `stop` | `seed`, `response_format`, `logprobs`, `top_logprobs`, penalties, `logit_bias`, `parallel_tool_calls` false with tools |
| Cohere | `temperature`, `top_p` as `p`, `stop` as `stop_sequences`, `seed`, penalties, a JSON `response_format` | `logprobs`, `top_logprobs`, `logit_bias`, `parallel_tool_calls` false with tools |
| Ollama | the same in `options`, a JSON `response_format` as `format` | `logprobs`, `top_logprobs`, `logit_bias`, `parallel_tool_calls` false with tools |

A `response_format` of an unknown type is refused by Gemini, Responses, Cohere and Ollama, and
passed on by Chat and Mistral. The output limit reaches every target; Anthropic requires one and
takes the model's configured `max_output` when the request has none. `logprobs` of a chat provider
are passed back in the answer.

## Instructions inside a conversation

A system or developer message after the first user message is an instruction at that place. A client
may ask Anthropic to clear it at the next user message (`"provant": {"clear_at":
"next_user_message"}`). Each protocol gets it in the form it allows. This changes only the request
that is sent; seals, call ids and prefix hashes use the original order.

- **Chat, Mistral, Responses, Cohere, Ollama** keep the instruction where it stands. If it would
  stand between a tool call and its results, it follows the results.
- **Anthropic** requires a system message directly after a user message. An instruction therefore
  moves to the end of the user messages around it, before the next assistant message. Neighbouring
  instructions become one message whose text blocks stay separate. An instruction with `clear_at`
  does not move. If it has no user message directly before it, or would split tool results, the
  target refuses the request.
- **Gemini** has no such role. The text is sent as `<system>…</system>` at the end of the user turn
  before it, or at the start of the next user turn if none stands before it. Tool results stay
  directly behind their calls. An instruction with `clear_at` is left out once a later user turn
  exists. Models follow such a wrapped text less strictly than a system prompt.
- **Converse and Interactions** refuse it.

## Automatic prompt caching

A request to Anthropic's own Messages endpoint without any `cache_control` gets one at the top
level, `{"type": "ephemeral"}`. A mark anywhere in the body, set by the client or inside a block
sent back, turns this off. A request with more than four marks is refused. Other hosts of the
Messages protocol and other modules get no automatic mark.

## Seals and histories

Providers bind reasoning to the request that produced it. A changed, missing or foreign block is
answered with an error or silently ignored. The core therefore keeps each block exactly as it came
and sends it back only where it belongs.

**The tag.** A seal names its module, issuer, account, model, model family, end user, and the
SHA-256 binding of everything before the turn: system prompt, tools, all earlier turns including
seal payloads but not their tags or cache marks (`prefixHash`, Spec/Seal.lean). A `prefix_hash` is
`v2:` plus 64 lowercase hex digits. The hashed text starts with `V2;`, then the counted system and
tool lists, then self-delimiting turn frames and a final `.`. A user or assistant frame is the
encoding of the whole turn. A system frame is `S` and a length-prefixed SHA-256 hex string of the
full turn, including placement. As with the outer hash, this assumes collision resistance.

**When it is sent back.** All of these must hold (`accepts`):

- the module and the issuer are the same;
- the account is the same, if the deployment binds accounts or the seal was made under an account
  scope;
- the model may read it, by the deployment's `model_rule`: `any` model of the issuer, the `exact`
  model, the `same_family`, or a list of models;
- the history before the turn is unchanged;
- for Responses, the end user is the same.

**Otherwise** the part is sent in its common form and never with its seal. Text, images and tool
calls stay. A tool call that Anthropic ran itself and its result become text. An artifact is
dropped. Reasoning follows the deployment's `foreign_reasoning`:

| Value | A foreign reasoning text is |
|---|---|
| `drop` (default) | not sent |
| `as_text` | sent as plain text at the start of the assistant's turn, followed by an empty line; Anthropic never gets it |
| `as_reasoning` | sent in the target's own reasoning field, on a chat target that has a plain one (`reasoning_content` or `reasoning`); elsewhere not sent |

DeepSeek's Anthropic endpoint, with thinking on, refuses a tool call that comes without a thinking
block. There a message that has a tool call and no thinking of its own starts with an empty one.

**Switching models.** A turn appended later changes no earlier hash. So after a fallback or a change
of route, a conversation can return to its first model and that model's blocks are accepted again.

**Account scope.** A deployment with `account_scope` is meant for stored histories. The value names
the boundary in which a provider accepts its own blocks (endpoint, account, protocol version), and
should be changed when that boundary changes. It binds the account and makes `exact` the default
model rule. Without it the provider's name is the account and the default is `same_family`.

**Call ids.** An id the target cannot take (Mistral wants nine letters or digits) is replaced in the
call and its result in the same way. The replacement depends only on the ids before it, so a longer
history does not change earlier requests.

A new call never gets an id that the conversation already has. Some models count from 0 again in every
answer, and some providers refuse a request with one id used twice. Such a call, and one that came
without an id, is given `call_{turn}_{part}`.

### The moving last instruction

Some clients put an instruction at the end of every request and drop it from the history afterwards.
Then the next request no longer has the history that a block was sealed after, and the block would
be dropped. A deployment with `request_tail: true` allows exactly this case (`RequestTail` in
Spec/Gateway.lean):

- The last turn is an instruction made of text only, directly after a user turn or after tool
  results and one other instruction.
- A block whose hash does not match is compared a second time: against the history up to its turn,
  followed by that same last instruction.
- For this second comparison the module, issuer, account, model, model family and end user must all
  be equal, whatever the model rule says.

The stored conversation and new seals are not changed by this. It works for Anthropic's own
endpoint, Gemini, Responses, and chat dialects that carry plain or listed reasoning and accept it
back. It is off for a deployment with `account_scope`, where the host keeps the full history.

## Errors

Every error has one of fourteen classes. The class decides the HTTP status and whether a retry can
help. The core writes its name in `error.type`; the gateway gives its clients the name in
`error.provant.class` and one of OpenAI's own types in `error.type`.

| Class | Status | Retryable |
|---|---|---|
| `invalid_request` | 400 | no |
| `authentication` | 401 | no |
| `permission` | 403 | no |
| `not_found` | 404 | no |
| `request_too_large` | 413 | no |
| `context_length_exceeded` | 400 | no |
| `unsupported_feature` | 400 | no |
| `rate_limited` | 429 | yes |
| `quota_exceeded` | 429 | no |
| `overloaded` | 503 | yes |
| `server_error` | 500 | yes |
| `timeout` | 504 | yes |
| `refused` | 400 | no |
| `stream_interrupted` | 502 | yes |

- An error of a provider is classified by its string code, else its type, else its HTTP status, with
  one table per provider family. For an error inside a body or stream, an exact numeric `code` in
  the error object supplies the status if it is a standard error status or 402. Other numbers supply
  no status. A standard status is kept, any other becomes the status of the class. The provider's
  type, string code and message are passed on unchanged.
- `retry_after` is read from `Retry-After` (seconds or a date), from Gemini's `RetryInfo` and from
  OpenAI's rate limit headers, rounded up to whole seconds.
- An error of the gateway carries the rule that failed and, in `param`, the path of the member.
- An answer that is not what the protocol describes is a `server_error` with status 502. A stream
  without its end mark is `stream_interrupted`.
- A timeout while waiting for a provider answers 504, a failed connection 502.

## The public edge

What a client reads of a provider is decided by the functions in Impl/Edge, over the types of
Spec/Edge.lean. EdgeGlue.lean is their JSON, for the binary and for the library.
[Edge.correct](../Edge.lean) states what they keep.

- **Policy** (Impl/Edge/Policy.lean). `load` takes `edge`: the operator's hooks, whether callers are
  authorized elsewhere, and the texts no client may read. An unknown member, a member named twice or
  an unsafe literal refuses the file. A route's rules come before the file's; its views can only hide
  more.
- **View** (View.lean). An answer, or one event, member by member: what the policy hides is left out,
  names and ids become the gateway's, private state becomes a sealed value. The items, their parts and
  the usage are narrowed too, whatever an item's type. A provider may write its error where the protocol
  has an item, a part or a list of them: a value of another kind there is not shown, and the answer is
  the provider's failure. Beside the content stands a word of the protocol, a number, a truth value or
  null, and `tools`, `tool_choice` and `text` are the request's own. An id or a model name the policy
  leaves alone is a text or null. A list of another protocol, `choices` or `data` in an answer of
  Responses, is null. A sealed value is given to the host as `[key, aad, plain]`; the host's cipher
  writes it.
- **Failure** (Failure.lean). An attempt that gave the client nothing has a class for the router, a
  message, the status it counts as, the status the rules match and whether health counts it. Only a
  client that left before the answer began tells nothing of the deployment's health. The first
  rule that takes the status answers.
- **Stream** (Stream.lean). The public side of a session, over the core's own session (`Impl.run`).
  Until the first content nothing is written and a failure goes back to the router. After it, an event
  that may not be shown ends the stream with one error event. The event a provider's protocol ends an
  answer with (`[DONE]`, `message_stop`, `response.completed`) ends the stream: nothing after it is read,
  and the host does not wait for the connection to close. Before the connection closes, no other event ends
  an answer as a whole one. The closing event is kept until the host says what became of the charge.
- **Turn** (Turn.lean). A conversation the gateway keeps: its client reads the answer without the
  model's private state, and the host is given the message and the state to store.
- **Keep** (Keep.lean). A request of such a conversation: whether it is accepted and which turn it
  goes on from, what is sent of the stored turns and of the client's messages, and which targets may
  answer it. The host makes the ids and the digests and keeps the turns.
- **Request** (Request.lean, Send.lean). What a target is sent: the core's translation, or the client's
  own Responses request, with the edits and without the gateway's sealed state. Values the client sends
  back sealed are opened by the host between two calls.
- **Seals** (Seals.lean). The route state of a block and the seals of its parts name who made an answer.
  A caller authorized outside the gateway reads them only sealed, and what it reads in the clear is the
  same whoever made them. A seal it brings back in the clear refuses the request.
- **Access** (Access.lean). Whether a caller authorized outside the gateway comes in. `caller` refuses a
  request before anyone is asked about it, `token` reads the claims of a token whose signature the host
  has checked, and `principal` reads the authority's answer: the caller is the one it names for this
  model, and what it did not say clearly is a refusal. The texts it answers keep one caller's
  conversations and idempotency keys apart from another's.
- **Scrub** (Scrub.lean). The one shape of an error, without secrets, provider addresses and internal
  text.

## Real streaming

A stream session is a value, `StreamState`, that the host passes from step to step
(Spec/Stream.lean, StreamCore.lean, StreamEvents.lean):

1. **start** reads the client's request and answers the first state, or an error in place of a
   stream. A Gemini Interactions target cannot stream.
2. **feed** takes the next bytes from the provider and answers the pieces to send to the client. The
   bytes may be cut anywhere, inside a line, an event or a character.
3. **finish** says how the connection ended: closed, cut, or an HTTP error instead of a stream.
4. **report** can be asked at any time and changes nothing.

**What the client sees.** One chunk per piece of text, piece of reasoning, start of a tool call or
fragment of its arguments, as soon as the event that carries it is complete. At the end come the
parts of the answer not shown yet, a delta with `provant` (all parts with their seals, and the route
state of a routed request), the finish reason, a usage chunk if the client asked for one, and `data:
[DONE]`. How the bytes were cut makes no difference to the text and calls shown or to the final
answer.

- Seals, encrypted reasoning and the route state appear only in that last delta.
- Argument fragments are passed on as the provider wrote them. In `provant` the same arguments stand
  as an object.
- In a dialect that writes reasoning between `<think>` tags, up to seven characters are held back
  while they may be part of a tag. A tag that is never closed was no tag: its content is text.
- Whether a stream is whole is decided by the provider's own end mark, not by how the connection
  closed.

**Phases.** A state is `streaming` until its end is shown. After that it is one of:

| Phase | Meaning | Client sees |
|---|---|---|
| `completed` | the answer is whole | the final pieces |
| `interrupted` | an error after some content was sent | an error of class `stream_interrupted`, then `[DONE]` |
| `failed` | an error before any content was sent | nothing, if the host falls back; otherwise the error and `[DONE]` |

For `failed` the step also answers the error itself, so that the router can choose another target. A
later step on an ended state shows nothing. The gateway leaves out the `[DONE]` after an error: its
client sees `[DONE]` only at the end of a whole answer.

**Streams that contradict themselves.** A provider may repeat at the end what it already sent. If
the end does not continue what the client was shown, the stream ends with the error "a stream whose
events do not add up as they arrive", and reading the stream as a whole gives the same error. This
is compared for OpenAI Responses providers, whose last event is the whole response and whose
`response.output_item.done` repeats an item: the text shown must be the beginning of the final text,
and each call must keep its id, its name and arguments of the same JSON value. Reasoning is not
compared, because such a provider may stream summaries that its final response spells differently.
In all other protocols the answer is built from the pieces that were shown, except for call
arguments that arrive whole at the end.

**Framing.** Bedrock streams are binary frames. Their lengths and headers are checked, their CRC
checksums are not. Ollama sends one JSON value per line. All others send server-sent events. An
event that does not parse ends the stream with an error. Before using a numeric status from an
SSE error, the core checks that the event is valid JSON: `0429` and `429.` cannot trigger a retry
as a rate limit.

**The report** holds what the stream has shown and said so far (`Answer.report`, Spec/Answer.lean):
the phase, the token usage as far as the provider has sent it (each side is present or missing), the
number of images and server-side tool calls, and the bytes of content sent to the client. The output
side counts as reported only once the stream has completed.

**The state does not grow with the number of events.** It keeps one entry per part. On the chat wire
a text part is kept as a length. Kept whole are reasoning, tool-call arguments, seals, every text on
the Responses wire, and every part of a stream from an OpenAI Responses provider, because the last
events repeat them or are compared with them.

## Config

A tenant has one configuration document (Spec/Config.lean, types in Spec/Types.lean): providers,
models with capabilities and prices, deployments, routes, health limits, client keys and permitted
request overrides. Prices, weights, budgets and timeouts are exact fractions; there is no floating
point anywhere. A provider's `key` is only the name of a secret, which the host resolves.

A configuration is accepted or refused as a whole. A refusal names the first problem in document
order and its path, such as `routes.main.strategy.first[1]`. Checked are:

- `version` is 1, names are unique in each section, and a deployment's id `provider/name` is unique;
- every provider, model, deployment and route that is referred to exists;
- weights and `bytes_per_token` are above 0, and no list of options is empty;
- price tiers rise strictly in `above_input_tokens`;
- a model with reasoning lists its effort levels in `efforts`;
- `on` names only error classes of the core;
- no route reaches itself through references.

A request without `reasoning_effort` uses the first level in `efforts`, or `none` if the list is
empty. A level that is not listed is refused, except `none` with an empty list. The provider gets the
name the list gives the level. With an empty name, or an empty list, it gets no word about reasoning,
and its own default applies.

**Strategies.** A route is a tree of these forms. The first five are basic. The others are
shorthand: every command replaces them by the basic ones first, so both ways of writing a route
behave the same.

| Form | Meaning |
|---|---|
| a deployment, or a model | that deployment; a model stands for its deployments in document order, as `first` |
| `ref` | the tree of another route |
| `guard` | the tree below, for deployments its condition holds for |
| `first` | the first option that has a usable deployment |
| `weighted` | one option by the random number, in proportion to the weights |
| `single`, `fallback`, `loadbalance` | a leaf, `first`, `weighted` |
| `conditional` | `first` of one guarded tree per branch, then the options of `otherwise` |
| `decision_model` | the same, each branch guarded by the answer of a classifier the host asked |

A condition can ask for a needed capability, an estimated input of at least n tokens, an input or
output price of at most x, an observed latency of at most x, a key or a key's tag, the classifier's
answer, a turn boundary, a running tool loop, or the state of a budget, and combine these with
`not`, `and` and `or`. A budget condition is false in `route`, which knows no end user.

## Router

`route` answers where a request goes, or why it goes nowhere (Spec/Router.lean). The host gives it
the request, the key, the failed attempts of this request, the health table, the key's meter, the
time and a random number.

**Before any choice**, in this order. The first that fails is the answer:

| Refusal | Status and type |
|---|---|
| unknown key, or expired key | 401 `authentication` |
| the request names no route (`model`) | 400 `invalid_request` |
| unknown route | 404 `not_found` |
| the key may not use the route | 403 `permission` |
| a member of `provider` that is unknown, malformed or not permitted by the configuration | 400 `invalid_request` |
| the key's budget is used up | 402 `budget_exceeded` |
| the key's requests or tokens per minute are used up | 429 `rate_limited` |
| no deployment qualifies | 503 `no_target` |
| the attempts are used up | the last provider error, unchanged |

**A deployment is passed over** for the first of these reasons that applies:

1. It lacks a capability the request needs: tools, vision or reasoning.
2. Its context window is smaller than the estimated input, which is the bytes of the messages' text
   divided by 4, plus 1,600 tokens per image. Tool definitions and files are not counted.
3. The client's overrides exclude it: `require_parameters` (output limit or effort not supported),
   `order`, `max_price`, `data_collection`.
4. It is paused, or failed more than `allowed_fails` times in the last `cooldown_seconds`.
5. It has reached its requests or tokens per minute.

**The first attempt.** A conversation keeps its deployment as the route's `stick` says: for the
whole `chat`, until the next user message (`turn`, the default), or not at all (`request`). The kept
deployment comes from the route state in the last assistant message. A conversation leaves it when
`stick` ends, after a failed attempt, as described below, or when the deployment would be passed over
now. Without a kept deployment the tree is evaluated: options without a usable deployment take no
part, and the random number is spread over the weights that remain. If the client sent `order` or
`sort`, the preferred deployment among all that the tree may pick is taken instead.

**After a failed attempt**:

- If the error's class is listed in `on`, a new choice is made among the deployments that have not
  failed in this request. The client can forbid this with `allow_fallbacks: false`.
- Otherwise, if the error is retryable and the deployment is still healthy, it is tried again, at
  most `retries` times.
- Otherwise the attempts are used up.

**The random number** is taken modulo 2³². For a weighted choice between n usable options, the count
of these 2³² values that lead to an option differs from its exact share by at most n. This says
nothing about real traffic, which also depends on the random numbers the host draws and on
conversations that keep their deployment.

**The route state** is a text with the route, the deployment and whether a tool loop is running,
signed with HMAC-SHA-256 under a secret of the host. It travels in `provant.route` of the assistant
message. A state that was changed, is not signed, belongs to another route, or names a deployment
that has left the route counts as absent.

## Routed chat and reply

A deployment can additionally specify `provider_policy` for Chat targets without embeddings.
After the ordinary translation, [EndpointPolicy.correct](../EndpointPolicy.lean) checks a separate
function against [the endpoint contract](../Spec/EndpointPolicy.lean). A valid pin has a nonempty,
duplicate-free allowlist of nonempty names, a boolean for fallback and an optional nonempty,
duplicate-free ordering within the allowlist. On an object request exactly one `provider` field
is installed, preserving the path, headers and every other field in order. A non-object body cannot
be dispatched with a pin. No pin leaves the original observation unchanged, and a pin does not
turn a refusal into a request. Configuration decoding, association with a handle and the supplier's
own enforcement are outside this theorem. The host asks for `chat_pinned_h` when a pin is mandatory;
an old core or an unpinned deployment cannot satisfy that command.

`chat_routed` and `reply_routed` are `chat` and `reply` for a request that went through the router
(Spec/Routed.lean). The member `provider` and the route state in every message are removed before
the core reads the request, so they never change the conversation or its hashes. The answer carries
the new route state as the last member of `provant`. Everything else is the same.

## Explain

`explain` lists every way a request can take through a route, and checks properties on that list
(Spec/Explain.lean).

- A path starts with the capabilities a request needs, the deployment the chat has kept, if any, and
  whether it stands at a turn boundary, in a tool loop, or neither.
- It then branches wherever the outcome may differ: which deployment is chosen, and how each attempt
  ends. One error class stands for all classes with the same effect: leave, retry, give up.
- Conditions on size, latency, key, classifier and budget may hold or not. Those on capabilities,
  prices, turn boundary and tool loop are decided.

The list therefore covers every deployment `route` can send a request to, attempt after attempt, and
may contain paths that cannot occur. A property is answered with yes, or with the first path that
breaks it. Properties are: the price of the deployment that answers is at most x (input or output),
a request that needs one capability only tries models with another, only certain deployments are
tried, at most n attempts are made.

The list grows with the number of orders in which deployments can fail, which is factorial in their
number: a route that can fall back over more than five or six deployments gives an answer too large
to use. `explain` is meant for checking a configuration, not for the path of a request.

## Usage and cost

`usage` reads the token counts of a provider's answer (Spec/Usage.lean). Every module's documented
fields become one record of five counts that do not overlap: input, cache read, cache write, output
and reasoning. A stream is read as the body it adds up to.

- A count must be a whole number below 2⁵³. A count that is present and anything else (negative, a
  fraction, a string) makes the whole usage `invalid`, with the path of that member.
- A part that is larger than its total, such as more cached tokens than prompt tokens, makes the
  usage `inconsistent`.
- An answer without usage is the error `notReported`; an HTTP error or a broken connection is
  `noAnswer`.
- Reasoning tokens are a count of their own where the provider names them. Anthropic, Bedrock
  Converse, Cohere and Ollama count them within the output.

The cost is the sum of each count times its price, divided by one million, as an exact fraction in
lowest terms. A price tier applies to the whole request once its input, cached parts included, is
above `above_input_tokens`; the highest such tier wins, and a price missing in a tier is the base
price. Reasoning without a price of its own costs what output costs.

## Sale price books

`price_books` computes sale amounts, not provider cost. Both `usage` and each `rates` array have
five nonnegative integers, in order: input, cache read, cache write, output, reasoning. A rate is
in the book's units per million tokens. Multiply each count by its rate. For `bucket`, round each
product up to whole units and sum. For `output_bucket`, round the sum of output and reasoning
products once and each of the other products separately, then add. For `total`, sum the products first and round up once. An exact
multiple stays exact, including zero. For example:

```json
{"usage":[1,1,1,1,1],"books":[{"rates":[1,1,1,1,1],"round":"bucket"},{"rates":[1,1,1,1,1],"round":"total"}]}
```

The answer is `{"amounts":[5,1]}`. The order and number of books are preserved. Arithmetic in
Lean is unbounded; the gateway must reject an amount that does not fit its integer type. The same
command quotes upper bounds: reducing any counts cannot increase the price of a fixed book.

The settlement model in [../PriceBooks/Settlement.lean](../PriceBooks/Settlement.lean) is not a
wire command. It studies one request id, with operations serialized and available funds supplied
by the caller. A reservation selects a book by index in an immutable offer. The hold cannot exceed
those funds. A debit uses that version, book and exact amount, at most once and never above the
hold. An overrun goes to review, not a smaller debit. Release on an unknown id blocks later holds.
The model covers wallet effects, not acknowledgements, authorization, assignment of names to
indices, version creation, cross-request balances, recovery or the implementations of the gateway,
store and wallet.

The separate [postpaid model](../PriceBooks/Postpaid.lean) pins the authenticated binding, version
and books before the dispatch permission. A valid measurement partitions inclusive input into
ordinary input, cache reads and writes, and inclusive output into visible output and reasoning.
Unknown, estimated, ambiguous or inconsistent evidence cannot reach payment. A receiver chooses
one exact offer after measurement. A limited draw is the minimum of that offer and available
funds, without changing the saved offer. `PriceBooks.Postpaid.correct` proves that every debit
has that justification, and any finite trace for this ID contains at most one debit. Identical
retries acknowledge the same bill, conflicts cannot replace it. The model assumes correct
classification and serialized, durable transitions; it makes no cross-request budget guarantee.

`settle` gives that classification for a call settled outside the gateway. Without dispatch, or with
a provider status from 400 to 499 other than 408, the verdict is `cancel`. When the client left before
the usage was known, the verdict is `cancel` with the reason `client_left` under `postpaid`, where nothing
is held, and `review` with that reason under `reserved`. For a priced answer it is
`commit` when no part was rejected by the public projection, the stream ended clean or there was none,
no count was estimated, all five counts are within the ceiling and, under `reserved`, the amount is
within the hold. Every other call gets `review` with a reason, the first that applies of
`projection_rejected`, `client_left`, `incomplete_stream`, `estimated_usage`, `exceeds_reservation` and
`usage_outside_contract`, or `upstream_indeterminate` when no answer was priced.
An input with contradictory facts is refused.

`receipt` reads a wallet's answer to an operation on a call. It is `confirmed` only with status 200 and
a body that names this call and nothing else, but for the book after `reserve`, one of those offered.
A status of 402 or 403 denies a `reserve`. Anything else is `unconfirmed`: the operation is asked for
again and nothing is taken as done. [Settle.correct](../Settle.lean) checks both functions against
these rules.

## Waits, supplied values and bounds

`retry_after_h`, on a loaded configuration, answers how many whole seconds to wait after a failure, at
least 1, or nothing:

- after an attempt, what the provider's `Retry-After` asks for: a decimal number, rounded up, or the
  time until an HTTP date in one of its three forms. An answer with status 200, a header of more than
  64 bytes or a wait of 2^62 seconds and more asks for nothing;
- after an admission refused with 429, the time until the limit frees;
- after a route without an answer, with 429 the shortest wait of the attempts answered 429, and with
  503 the time until one of the deployments that rest returns. A deployment rests while the health rule
  of the router passes it over for a pause or for its failures. The wait is at most the cooldown, or
  60 seconds when there is none.

`fields` answers whether the values a request supplies may be stored. A label, a user, a request id
or an idempotency key is at most 256 bytes of UTF-8 without control characters, and the name of a
label is 1 to 64 of `A-Z a-z 0-9 _ . : -`. The refusal is that of the first thing wrong: metadata or
a user that is not UTF-8, a function whose `strict` is not a boolean, the metadata, the `X-Label-*`
headers, the user, `X-User-Id`, `X-Request-Id`, `Idempotency-Key`.

`bounds` answers the most tokens a reserved call is held for: the model's context in each input
bucket and its `max_output` in each output bucket. A lower bound takes a deployment with a
`text_bound_overhead` and a body of inline text alone, and is then the bytes of the body and that
overhead, and the output limit in the body. Any other member, a file, an image or a tool keeps the
ceiling. When an earlier attempt holds an amount already, the answer is whether it covers this bound.

[Limits.correct](../Limits.lean) checks the functions that run against these rules, and the wait for
a deployment against `Know.unhealthy`, the health rule itself.

## Billing

The billing section of the configuration describes end users: plans, accounts, users, virtual keys
and prices (Spec/Billing.lean). Amounts are counted in one **unit**: US dollars, credits of a fixed
value in dollars, tokens, or requests. It is checked like the configuration, as a whole and with the
path of the first problem. That includes budget conditions in routes: the limit they name must
exist.

**Limits** apply to a user, or to an account over all its users. A user's own limit replaces the
plan's limit of the same name. A limit counts within a window: a calendar day or month in UTC, or a
rolling window of N hours or days. Rolling windows lie end to end from the owner's `anchor`, so the
window of any moment follows from that moment alone (`window_of`).

**Admission.** `admit` answers whether a request of a user may be sent, together with the router's
decision. The checks come in this order, and the first that fails refuses the request:

| Check | Status |
|---|---|
| the virtual key is known; the user is known, or there is a default plan | 401; 403 |
| neither the user nor the account is frozen | 403 |
| the plan and the virtual key allow the route | 403 |
| requests and tokens of the last minute are below the user's `rpm` and `tpm` | 429 |
| no limit is used up: spent is below amount plus `overdraft` | 402 |
| for a prepaid plan, balance plus `overdraft` is above 0 | 402 |

A refusal for a limit names it and says when its window resets. The router's own refusals are part
of the admission's answer.

**Downgrade instead of refusal.** A route can hold a condition on a limit, such as "less than 2
dollars remain", and send such requests to a cheaper model. When the route asked for has a condition
on the very limit that is used up, and the router finds a deployment, the request is admitted. It
may be any deployment of the route: if the cheaper one is unhealthy and the route goes on to the
expensive one, the request is sent there although the limit is used up. A route that must not do
this needs a condition on the expensive option too.

**Requests in flight are not reserved.** A limit is checked against the charges that have been
recorded. All requests admitted before the first of them is charged can pass the same check, so
spending can exceed a limit by the cost of every request in flight at that moment.

**Charge.** `charge` meters an answer and computes two amounts:

- The **cost** is what the provider takes, in dollars: tokens by the model's price, plus prices per
  image, per server-side tool call, per second of audio and per request from `billing.costs`.
- The **charge** is what the user pays, in the unit: the price of the route if there is one, else
  the price of the model, else the cost plus `markup_percent`. For the units tokens and requests
  without a price it is the count itself.

The record also names the windows the charge counts in and the prepaid balance it lowers. The host
gives labels, which the record repeats unchanged. The cost of an embeddings answer is that of its
input tokens, without the prices beyond tokens.

What is metered besides tokens:

| Quantity | Source |
|---|---|
| images | image parts of a Gemini answer, image generation items of a Responses answer |
| server-side tool calls | Anthropic: `web_search` and `web_fetch`, as counted in the usage; Responses: one `web_search`, `file_search` or `code_execution` for each such item; Gemini: one `google_search` for a grounded answer, however many searches it made. These are the names a price in `per_tool_call` uses |
| seconds of audio | always 0: no provider's answer is read for it, so a price per second is never charged |

**Estimates.** If a provider reports no valid count and `charge` is given the client's request, the
answer is still charged. The input is estimated from the bytes of text in the request's messages,
the output from the bytes of text, reasoning and tool calls in the answer. Both are divided by the
model's `bytes_per_token` (4 if not set) and rounded up. The output estimate is never above the
output limit of the request. The record says which side was estimated: a stream that was cut after
the provider named its input tokens has only its output estimated. Without the request, `charge`
answers the usage error.

An estimate is too low for a request that holds more than text: tool definitions, the arguments of
earlier tool calls, images and files are not counted. It contains no cache reads or writes and no
reasoning tokens, so reasoning a provider bills without showing it is missing as well. Images and
server-side tool calls in the answer are counted as in any other record. A stream that failed before
its first content is not charged.

`convert` turns an amount from dollars into the unit or back, exactly. Tokens and requests have no
value in dollars.

## Ledger

`ledger_step` computes what one event changes in the stored billing state (Spec/Ledger.lean). The
host loads the rows the event touches in one database transaction, gets back the rows to write and
the webhooks to send, and does both. There are three events.

- **A charge** adds a ledger row under its request id, adds the charge to the counter of each of its
  windows, and takes it from the prepaid balance if there is one. A request id that is already in
  the ledger changes nothing; the answer says so.
- **A balance operation**, a top-up or a correction, adds a signed amount under its own id, once.
- **A refusal** writes no row and sends `request.refused`.

Webhooks of a charge: `usage.recorded` if switched on, `limit.warning` when a window reaches 80% of
its limit, `limit.reached` when it reaches the limit, `balance.low` when a balance falls below the
configured value. The two limit webhooks are sent once per window, which a stored mark remembers.
Every step answers explicit values to store, not increments.

If a limit was removed from the configuration after the request was admitted, the charge still
counts in its window, but there is no limit left to warn about, so no limit webhook is sent.

`usage_view` answers what a user sees: every limit with its current window, the amount spent and
what remains, the tightest one, and the balance of a prepaid plan.

An event with an empty id or a fraction with denominator 0 is refused with the path of the member.

## Meter values

Payment services count whole units. `meter_value` turns an exact amount into a whole number of units
and a remainder, which is added to the next amount of the same customer and meter (Spec/Meter.lean).
Nothing is lost by rounding: over a sequence of amounts, the whole numbers and the last remainder
add up to the exact total.

## Embeddings

`embeddings_routed` reads an OpenAI embeddings request and writes it for a deployment
(Spec/Embeddings.lean). `route_embeddings` and `admit_embeddings` are `route` and `admit` for such a
request. It needs the capability `embeddings` and nothing else, and has no route state.

- The members are `model`, `input`, `dimensions`, `encoding_format` and `user`. `input` is a string,
  a list of strings, a list of tokens or a list of token lists. `user` is not sent on.
- OpenAI-compatible providers get these members as written, with their own model name. Mistral takes
  text only, without `dimensions` and `encoding_format`. Ollama takes text only, without
  `encoding_format`. The other protocols have no embeddings endpoint.
- A member the target does not support is refused by name.
- The host passes the answer on as it came. Its usage is the input tokens.

`dialect_of` answers which protocol a deployment speaks, so that the host knows its endpoint.

## Handle

`load` checks a configuration and its billing section once and answers a handle, or the first
problem (Spec/Handle.lean). Every command that takes a configuration has a second form that takes a
handle in its place and gives the same answer without checking again.

## Report

`report` sums ledger rows of a period, the end excluded, by one field (Spec/Report.lean): user,
account, plan, model, route, deployment, UTC day, or a label. Each group and the whole period get

- the number of requests,
- the five token counts,
- the cost in dollars,
- the charge, separately for each unit.

All sums are exact. Rows without the field, such as users without an account, form a group of their
own. Images, server-side tool calls and seconds of audio are in the ledger rows but not in the sums.

## Report merge

`report_merge` adds reports into one (Spec/ReportMerge.lean). Merging the reports of parts of a
period gives the same answer as one report over all rows, so a large period can be summed in pieces
and in any order.

## Responses API to chat targets

A client may speak the OpenAI Responses API to deployments of any protocol. `responses_read` turns
its request into a chat request, which then goes the usual way; `responses_reply` turns the chat
answer into a Responses answer (Spec/ResponsesApi.lean). A stream is started for a Responses client
and writes Responses events (Spec/ResponsesStream.lean).

**The request.**

| Member | Becomes |
|---|---|
| `instructions` | the system message |
| `input` | messages: a string is one user message; a run of assistant messages, function calls and reasoning items is one assistant message; a call's output is a tool message |
| `max_output_tokens` | `max_tokens` |
| `reasoning.effort` | `reasoning_effort` |
| `text.format` | `response_format` |
| `tools`, `tool_choice` | [function tools](#function-tools) and the choice between them; `tools[i].strict` must be boolean if present and becomes `tools[i].function.strict` |
| `model`, `stream`, `temperature`, `top_p`, `parallel_tool_calls`, `user`, `safety_identifier` | the same member |
| `reasoning.summary`, `reasoning.generate_summary`, `store: false`, `include` with only `reasoning.encrypted_content`, `prompt_cache_key`, `prompt_cache_retention` | nothing; accepted without effect |

Everything else is refused as `unsupported_feature` with the member's name, for example
`previous_response_id`, `store: true`, `metadata`, `truncation`, built-in tools, and images or files
by id. A malformed member is an `invalid_request`.

**The answer.** The text is a message item, each tool call a function call item. The finish reasons
`length` and `content_filter` make the answer `incomplete`. An error is passed on in the form of the
chat API.

**Seals.** The block a chat client gets as `provant` travels here in a reasoning item: its
`encrypted_content` holds the block, its `summary` the text of the reasoning. A client that sends
its output items back, as the Responses API asks, thereby returns the seals. In a whole answer the
reasoning item is the first one, in a stream the last; the gateway moves it to the end of a whole
answer too. A reasoning item of another origin is read as reasoning without a seal.

**The stream** begins with `response.created`. Text and arguments arrive as deltas between the
events that open and close their items, and `response.completed` repeats the whole answer. Reasoning
is not shown while it arrives; it comes at the end, in the reasoning item. Every event has a
`sequence_number`, counted from 0. A failure is an `error` event.

## Trusted

The specification takes these things as given. A fault in one of them is not excluded by any proof.

- **The providers' documentation.** What a provider accepts and answers is written down from its
  documentation; [DESIGN.md](DESIGN.md) lists the sources. If a provider behaves differently, the
  core is wrong in the same way as the specification.
- **SHA-256.** It is written out in Spec/Sha256.lean. That no two histories have the same hash is
  assumed.
- **The client's copy of an answer.** Only the route state in a `provant` block is signed. The rest
  goes to the client and comes back in the clear, so a client can change it. The core checks that a
  block fits the visible message and where its seals belong. Whether a seal is genuine is decided by
  the provider that signed it.
- **What the host passes in**: the bytes a provider sent, the clock, random numbers, health and
  usage tables, response ids and secrets.
- **Everything outside the core.** [LAWS.md](LAWS.md#what-is-not-proved) lists it.

## Validation

A specification can be wrong too. Three checks guard it, and `make proofs` runs them:

1. Critic/Claims.lean states, separately from the definitions, what must hold: 145 laws, a list of
   command and answer pairs that must be allowed, and a list that must be forbidden. `Critic.holds`
   proves all of them for `Spec.spec`, without any assumption.
2. `Final.correct` proves that the program answers what the specification says.
3. Both theorems rest on the three standard axioms of Lean only (`propext`, `Classical.choice`,
   `Quot.sound`). scripts/axioms.lean prints them and the build fails on any other.

How far each law reaches, from every input to a few fixed cases, stands in [LAWS.md](LAWS.md).
