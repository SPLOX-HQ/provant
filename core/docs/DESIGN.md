# Design notes

Why the core's answers are exact: no floating point, no silent loss of a field, and signed reasoning that goes back only to the provider it came from. Each section takes one subject
and gives the reason for the rule. [SPEC.md](SPEC.md) states the rules, and
[the sources](#provider-documentation) are at the end.

## One function

The core is a function from a command to an answer. Clock, random numbers, ids and secrets come from
the host as arguments. Three things follow: it can be reasoned about in Lean, any answer can be
reproduced from its command, and many threads can call it without sharing anything.

- **Both sides are JSON values.** The client's request and reply are values of type `Json`, not
  opaque text, so the laws can speak about what a client really reads. Members keep their order and
  may repeat.
- **A request is path, headers and body.** The host adds only the base URL and the credentials.
- **No limits inside.** The core knows no "too large" and no "too deep". Such a limit would refuse
  requests that are valid. Limits on sizes belong to the host.

## Numbers

There is no floating point. A JSON number is an integer and a power of ten; money, prices, weights
and shares are fractions.

- **Large exponents stay text.** `1e999999999` is ten characters to read and a billion digits to
  write. A number whose exponent has an absolute value of 50 or more is therefore carried as the
  text it came as. It is passed on unchanged and refused only where its value is needed, such as a
  token count. A request is not refused for a number that nobody reads.
- **Smaller exponents are written out.** `1e3` is printed as `1000`. A number is at most 50 digits
  longer than it was written, so a body of such numbers stays within a few times its size.
- **Long mantissas are ordinary numbers.** Their reading and printing is fast enough not to need a
  special case.

## Conversations and modules

- **One module per protocol, not per provider.** Vertex, Bedrock, Foundry and a dozen compatible
  endpoints speak a protocol of someone else with another path, header or field. They are parameters
  of a module (`AnthropicHost`, `GeminiHost`, `ResponsesHost`), so a rule is written once.
- **A chat dialect is two parameters**: the field that carries reasoning, and when reasoning is sent
  back (always, only while tools are used, or never). An effort goes to `reasoning_effort` with the
  name the operator configured for that model.
- **The issuer is configured.** Two providers can speak the same dialect and still not accept each
  other's reasoning. Only the operator knows whose endpoint it is.
- **File ids are part of a seal.** An id means something to one provider only. The common part
  always has the bytes or the URL, so that every target can be served.
- **A tool call the provider ran itself goes back to that provider in its seal**, because no other
  can continue it. Another target gets the call and result of Anthropic as text. The items of OpenAI
  Responses and the steps of Gemini Interactions have no common form and are left out there.
- **The size limit of a request is counted in bytes** of the body that is sent. The core has no
  tokenizer it could trust, and bytes can be counted exactly.

## Seals

The rules exist because providers disagree about reasoning: some require it back, some reject it,
some ignore it without a word, and each accepts only what it issued.

- **The block is kept as it came.** A signature covers bytes. Rebuilding the block from its fields
  would lose anything the provider adds later.
- **The history is bound by a hash.** A block is valid after exactly the conversation that led to
  it. Keeping that conversation in each block would make a stored chat grow with the square of its
  length; the binding has a version marker and 64 hex digits. The laws about histories assume
  no SHA-256 collision for an instruction or the history as a whole.
- **Cache marks are not part of the hash.** Moving a cache mark changes the price of a request, not
  its meaning.
- **The end user is part of the seal** for OpenAI Responses, whose encrypted reasoning belongs to
  the end user it was issued for.
- **Foreign reasoning is dropped by default.** Another model's reasoning is neither an instruction
  nor an answer. An operator can choose `as_text` or `as_reasoning` for a deployment. Anthropic
  never gets foreign reasoning, whatever the setting.
- **Ids are rewritten from the front.** The new id of a call depends only on the calls before it, so
  a growing conversation keeps the provider's prompt cache.

## The client side

- **The visible message is standard.** Everything the standard message can carry stands there, and
  `provant` adds only what it cannot. A client that knows nothing of Provant loses reasoning, never
  text or tool calls.
- **Texts are named by their length** in `provant`, which keeps an answer from being sent twice. It
  also detects a message that was edited: the lengths no longer add up.
- **A `provant` that does not fit is refused** instead of ignored. Ignoring it would drop reasoning
  without telling anyone, and the next answer would be worse for no visible reason.
- **No member of a request is dropped in silence**, except the end user, which not every target gets
  ([Parameters](SPEC.md#parameters)). Any other member a target cannot take is refused by its name.
  The router can then choose a target that can, or the client learns what to change. A member that
  asks for nothing, such as `n: 1`, is not refused, because SDKs send such members by default.
- **`n` above 1 is refused.** An answer, its seals and the state of a stream belong to one assistant
  turn; a second choice would be lost.
- **`logprobs` only for chat targets.** No other protocol answers them in a form the client could
  read.
- **Of two output limits the smaller counts**, as the only one that satisfies both. **Two different
  end users are refused**, as a seal can belong to only one of them.
- **Thinking is never switched off** to make another parameter possible. With thinking on, Anthropic
  allows few sampling values; the request is refused instead of losing the effort it asked for.

## The Responses API

- **It is a translation in front of the chat path.** `responses_read` answers an ordinary chat
  request, which then goes through the same routing, seals and billing. If the chosen deployment
  speaks the Responses API itself, the host passes the client's request on instead and uses the core
  for routing and for the charge.
- **Only the stateless form is supported.** `previous_response_id` and `store: true` need a store.
  The host has one and resolves such links before the core sees the request.
- **The seals travel in `encrypted_content`** of a reasoning item, the member the API has for this.
  In a stream that item comes last, because seals are known only when the answer is complete.

## Embeddings

- **They have commands of their own.** That a request asks for embeddings is said by the command and
  not guessed from its body. `embeddings` is a capability of a model, so that a chat route never
  sends an embeddings request to a chat model.
- **`explain` lists chat requests only.**

## Errors

- **Fourteen classes** because a client needs to know two things: who has to act, and whether a
  retry can help. The provider's own words are passed on unchanged beside them.
- **Refused as unknown rather than guessed.** Where a provider's documentation leaves a case open,
  the core refuses the request itself with a rule it can name.
- **Waiting times are rounded up**, so a client never comes back too early. A date is passed on as a
  date, because the core has no clock to subtract from.
- **A malformed answer is the provider's fault**: 502 and retryable, with the rule it broke.
- **What the model wrote is not malformed.** Tool-call arguments that are no JSON object, and an answer
  the output limit left empty, are the model's work, and the provider charges for them. Refusing them
  would lose the whole answer, and the count of failures would take a working deployment out of service.
  The arguments are kept under the key `INVALID_JSON`, so that whoever runs the tool sees what was
  written and can tell the model.

## Placement of instructions

Agents change their instructions in the middle of a conversation. Putting the new text into the
system prompt would change the beginning of every later request: the provider's cache would be lost,
and reasoning bound to the old beginning would be refused. So an instruction stays at its place, in
the form each protocol allows.

- **Only the sent copy is rearranged.** The conversation, its hashes and its call ids keep the
  original order. Otherwise a change of model would change the history.
- **Anthropic gets one message per group of instructions.** It accepts a system message after a user
  message only. Neighbouring instructions become blocks of one message and keep their order.
- **`clear_at` is a request to Anthropic**, which removes the text itself. A target that cannot do
  the same refuses the request, except Gemini: there the core leaves the text out of later requests.
- **The wrapped form for Gemini is a compromise.** `<system>` in a user turn is accepted, but some
  models follow it weakly.

## Prompt caching

Anthropic caches only on request. A client that knows nothing about this would pay the full price
for each turn of an agent, so the core adds one mark at the top level, which moves with the
conversation. As soon as a client sets a mark of its own, it has a plan, and the core adds nothing.

## The moving last instruction

Some clients add an instruction after the newest message of every request and move it to the end of
the next one. Each answer is then bound to a history that ended with the instruction, and in the
next request that history no longer appears at that place. `request_tail` recognises this one
pattern and nothing wider: the last instruction must be the same, and the seal must be from the same
issuer, account, model and end user. It is off by default, so that a changed history counts as
changed unless the operator says otherwise.

## Streams

- **A stream is a function applied many times.** State and bytes go in, the next state and the
  pieces to send come out. The core stays a function, and the laws about streams are laws about
  sequences of such steps.
- **Nothing is sent before the first content.** Until then an error can still be answered by trying
  another deployment, and the client never notices. After it, the only honest answer is an error in
  the stream.
- **The provider's end mark decides**, not the connection. A connection that closes in order may
  still have lost the end of the answer.
- **An answer that contradicts itself is an error.** The alternative would be to choose between what
  the client was shown and what the provider says at the end, and to seal one of them. That history
  would not be the one the provider signed.
- **The decision depends on the bytes only**, not on how they were cut into feeds.
- **Reasoning is shown twice**, as `reasoning_content` and `reasoning`, because clients read either.
  The complete answer has it in `provant` only.
- **A text is kept as a length.** The client has the characters, and `provant` names a text by its
  length. The Responses API repeats every text at the end, so there it is kept.
- **Closed blocks are forgotten.** No later event refers to them. A stream of many blocks would
  otherwise search a growing list at each event.
- **The report is asked for, not pushed**, so that a stream can be charged at any moment, also when
  the client has gone.

## Router

- **A route is one tree.** Fallback, load balancing, conditions and classifiers are the same few
  nodes combined, so they can be nested freely, and a law about the basic forms covers them all.
- **The random number is an argument.** One request uses the same number for all its attempts. Given
  the number, the decision can be repeated and explained.
- **Shares are kept after a failure.** When a deployment has failed, the same number is spread over
  the weights that remain. The others keep their proportions, and the failed one is not tried again
  in this request.
- **A chat keeps its deployment** because switching costs reasoning and the provider's cache. It
  leaves a deployment that is paused or lacks what the request needs: an answer without the earlier
  reasoning is better than none.
- **The state travels with the client**, signed, so that the host needs no table of chats and any
  replica can continue one.
- **A deployment rests by counting its failures in a time window.** That needs no timer in the core:
  health is a list of failure times the host passes in.
- **A deployment whose latency is unknown passes a latency condition**, so that a new one gets
  requests at all.
- **A path may be impossible.** `explain` treats what it cannot know (load, size, time) as open. Its
  answer "yes" is then always right; its counterexample may be one that cannot happen.

## Configuration and handles

- **Checked as a whole.** A configuration that is wrong in one route is refused before any request
  uses it, with the path of the problem.
- **A handle saves the check, not the lookup.** Checking a large tenant on every request would cost
  more than the decision. `load` does it once, and a theorem states that the answers are the same.
- **Handles are made by `load` only.** The core is called with the handle itself. Outside, only a
  number exists, so nobody can build one that was never checked.

## Limits and billing

- **Billing stands beside the configuration**, not in it: routes and prices of providers are the
  operator's, plans and users are the business. The host may give only the one user a request needs.
- **The order of the checks** is identity, permission, rate, money, route: the cheap ones first.
- **A limit is reached at its amount**, not above it: a limit of 0 admits nothing. `overdraft`
  widens it for requests in flight.
- **No reservation.** The price of an answer is unknown before it is there. Reserving a guess would
  refuse requests that fit. The price of this choice is the overshoot that
  [SPEC.md](SPEC.md#billing) describes. A lower `rpm` keeps it small.
- **Windows are computed, not stored.** A rolling window follows from its anchor and the time, so no
  job has to reset anything.
- **A cheaper model instead of a refusal** is written as a route. The core needs no second notion of
  a fallback plan, and `explain` shows it.

## Ledger

- **The slice has the type of the whole.** A step works on the rows an event touches exactly as it
  would on the whole ledger, so the host can load only those.
- **Values are stored, not increments.** The host holds the rows in its transaction, and the list of
  writes is the complete effect of the event.
- **An event counts once**, by the id of the request or of the operation. A repeated event answers
  the same headers and writes nothing.
- **A mark per window** makes a webhook be sent once. A low balance needs no mark: it is sent when
  the balance crosses the threshold, and a top-up arms it again.
- **Limit webhooks look at the amount without `overdraft`**, since that is what the user was sold.

## Usage

- **Whole numbers below 2⁵³ or nothing.** A count that is negative, fractional, a string or too
  large is not repaired. A count that is `null` is absent, because Anthropic documents its cache
  counts so.
- **The usage is judged as a whole.** A provider that sends one wrong count is not trusted for the
  others; both sides are then estimated.
- **Only token counts are checked this way.** Counts of images and server-side tool calls, and the
  usage shown to a client, are read without this check.

## Charges and estimates

- **An answer the client got is charged.** If the client goes away in the middle of a stream, the
  provider has done the work and bills it. Without an estimate such streams would be free.
- **A stream that showed nothing is not charged**, as an HTTP error is not: the router can still
  choose another target, and the client got nothing.
- **A stream that did not complete has no output count.** Counts sent before the end are not final;
  Anthropic's first event says 1. The input count is final once it is sent, so it is used.
- **The estimate counts bytes.** Bytes are exact and a ratio per model is something an operator can
  measure. The same text rule is used by the router's estimate.
- **The record names the estimated side**, so that estimates can be told from reports.

## Meter values

Payment services accept whole units only. Rounding each event would lose or invent a part of a unit
each time; carrying the remainder to the next event loses nothing. Only rounding down is offered, as
the remainder then stays between 0 and 1. The amount is given in dollars and converted. An amount
already in the unit is passed with the unit `usd`, whose conversion changes nothing.

## Reports

- **Merging is a command of its own**, so that the host never adds money. It adds any number of
  partial reports, in any order and also merged ones, which lets a long period be summed in
  parallel.
- **The parts are not checked against each other.** Reports of different groupings can be merged by
  mistake; a name of a user and a day are both text. A fraction with denominator 0 is refused with
  its path.

## Provider documentation

The rules for each protocol follow the provider's documentation. The specification can only be as
right as these pages; the header of each file in [../Spec/](../Spec/) lists all that were used.

| Protocol | File | Main sources |
|---|---|---|
| Anthropic Messages | Anthropic.lean | [extended thinking](https://platform.claude.com/docs/en/build-with-claude/extended-thinking), [preserved thinking](https://platform.claude.com/docs/en/build-with-claude/preserved-thinking.md), [system messages inside a conversation](https://platform.claude.com/docs/en/build-with-claude/mid-conversation-system-messages.md), [prompt caching](https://platform.claude.com/docs/en/build-with-claude/prompt-caching.md) |
| Gemini | Gemini.lean | [thought signatures](https://aistudio.google.com/docs/thought-signatures.md), [thinking](https://aistudio.google.com/docs/thinking.md), [errors](https://aistudio.google.com/docs/api-errors.md) |
| Gemini Interactions | Interactions.lean | [overview](https://aistudio.google.com/docs/interactions-overview.md), [create an interaction](https://aistudio.google.com/api-reference/interactions-api/create-interaction.md) |
| OpenAI Responses | Responses.lean | [reasoning](https://developers.openai.com/api/docs/guides/reasoning.md), [streaming events](https://developers.openai.com/api/reference/resources/responses/streaming-events.md) |
| Bedrock Converse | Converse.lean | [Converse](https://docs.aws.amazon.com/bedrock/latest/APIReference/API_runtime_Converse.html), [ConverseStream](https://docs.aws.amazon.com/bedrock/latest/APIReference/API_runtime_ConverseStream.html) |
| Chat completions | Chat.lean | [create a chat completion](https://developers.openai.com/api/reference/resources/chat/subresources/completions/methods/create.md), [DeepSeek thinking mode](https://api-docs.deepseek.com/guides/thinking_mode.md), [OpenRouter reasoning](https://openrouter.ai/docs/guides/best-practices/reasoning-tokens.md), [vLLM reasoning](https://docs.vllm.ai/en/latest/features/reasoning_outputs.html) |
| Mistral | Chat.lean | [reasoning](https://docs.mistral.ai/capabilities/reasoning/), [API description](https://docs.mistral.ai/openapi.yaml) |
| Cohere | Cohere.lean | [chat](https://docs.cohere.com/reference/chat.md), [reasoning](https://docs.cohere.com/docs/reasoning.md) |
| Ollama | Ollama.lean | [chat](https://docs.ollama.com/api/chat.md), [thinking](https://docs.ollama.com/capabilities/thinking.md) |
