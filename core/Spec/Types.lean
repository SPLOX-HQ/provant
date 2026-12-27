/-
What the outside gives the core (`Input`: one command) and what it sees of it (`Obs`: its result),
with the types they are made of.

The program is a pure translator: one command in, one result out. It talks to no network itself;
what a provider answered (a response body, the pieces of a stream as they arrived, an error, a
transport failure) is part of the command, and so is what the glue around it knows of the world
(the reply id and clock time it stamps on a client reply). Decisions and reasons: docs/DESIGN.md.

A seal's prefix binding is a fixed-size SHA-256 digest, so the size of a tag does not grow with the
conversation.
-/
namespace Spec

mutual
/-- A JSON value. Object members keep their order and may repeat a key: order is observable on
the wire (byte-identical replay, byte-prefix cache stability), so it is never normalised away.
A number is `mantissa * 10 ^ (-exponent)` (`num`), except a number literal written with an
exponent of 50 or more in absolute value, which is its text (`numLit`). Arrays and objects are
spelled as their own lists (`Json.Items`, `Json.Members`) because Lean derives decidable equality
for a mutual inductive and not for one nested in `List`. -/
inductive Json where
  | null
  | bool (b : Bool)
  | num (mantissa : Int) (exponent : Nat)
  | str (s : String)
  | arr (items : Json.Items)
  | obj (members : Json.Members)
  /-- A number literal `-`? int frac? (`e`|`E`) (`+`|`-`)? digits whose exponent (the value of those
  digits, leading zeros aside) is 50 or more, of either sign: `1e999`, `-2.5E-50`,
  `1e+050`. It is the literal's text exactly as written, so it is read and written in time linear
  in its length. Its value is never computed: wherever the specification needs a number's value it
  is not a number, and wherever a JSON value is passed on it goes as this text. A literal whose
  exponent is below 50 is a `num`. -/
  | numLit (literal : String)

/-- The elements of a JSON array, in order. -/
inductive Json.Items where
  | nil
  | cons (head : Json) (tail : Json.Items)

/-- The members of a JSON object, in order, keys possibly repeated. -/
inductive Json.Members where
  | nil
  | cons (key : String) (value : Json) (tail : Json.Members)
end

deriving instance DecidableEq for Json, Json.Items, Json.Members

/-- A decimal number `mantissa * 10 ^ (-exponent)`, as written by the client. -/
structure Decimal where
  mantissa : Int
  exponent : Nat
  deriving DecidableEq

/-! ## Provider modules and their profiles -/

/-- Where an Anthropic Messages body is sent. The first five are Anthropic's own model behind a
hosting envelope (URL, framing, `anthropic_version` / `anthropic_beta` in the body); the rest are
other vendors' Anthropic-compatible endpoints, same wire, their own signatures. -/
inductive AnthropicHost where
  | anthropic
  | vertex
  | bedrockInvoke
  | bedrockMantle
  | foundry
  | deepseek
  | kimi
  | doubao
  | zai
  | minimax
  | perplexity
  deriving DecidableEq

/-- Gemini generateContent: Google AI Studio or Vertex AI (one proto, two envelopes). -/
inductive GeminiHost where
  | aiStudio
  | vertex
  deriving DecidableEq

/-- OpenAI Responses: OpenAI, Azure OpenAI v1, xAI. -/
inductive ResponsesHost where
  | openai
  | azure
  | xai
  deriving DecidableEq

/-- Where a chat-completions dialect carries reasoning. -/
inductive ReasoningCarrier where
  /-- `message.reasoning_content` (DeepSeek, Kimi, GLM, Qwen, MiniMax, ERNIE, Hunyuan, ...). -/
  | reasoningContent
  /-- `message.reasoning` (vLLM, Groq parsed, Cerebras). -/
  | reasoning
  /-- `message.reasoning_details[]` (OpenRouter): the whole array, sealed, unmodified. -/
  | reasoningDetails
  /-- `<think>...</think>` at the start of `content`. -/
  | think
  /-- `message.encrypted_content` beside a summary in `reasoning_content` (Ark Doubao, Qwen4-max
  summarized). -/
  | encryptedOnMessage
  /-- Plain OpenAI Chat Completions: no reasoning on the wire. -/
  | none
  deriving DecidableEq

/-- When a chat-completions dialect needs earlier reasoning sent back. -/
inductive PassBack where
  | always
  /-- Once the request has tools, on every later assistant turn (DeepSeek: else 400). -/
  | inToolLoops
  | never
  deriving DecidableEq

/-- A provider module, with the profile parameters of its family: envelope, host, dialect. -/
inductive Module where
  | anthropic (host : AnthropicHost)
  | gemini (host : GeminiHost)
  | geminiInteractions
  | responses (host : ResponsesHost)
  | bedrockConverse
  | chat (carrier : ReasoningCarrier) (passBack : PassBack)
  | cohere
  | mistral
  | ollama
  deriving DecidableEq

/-- The neutral reasoning effort. -/
inductive Effort where
  | none
  | minimal
  | low
  | medium
  | high
  | xhigh
  | max
  deriving DecidableEq

/-- Which target models a sealed artifact of this profile's issuer is accepted by. -/
inductive ModelRule where
  /-- Any model of the issuer. -/
  | any
  /-- Only the model it was issued by. -/
  | exact
  /-- Any model of the same model family (OpenAI: a change of family drops it). -/
  | sameFamily
  /-- Its own model, or one issued by one of these models (the docs' list of readers). -/
  | among (models : List String)
  deriving DecidableEq

/-- What a target does with another issuer's visible reasoning text. -/
inductive ForeignReasoning where
  | drop
  /-- Sent as plain text of that assistant turn inside the spec's neutral wrapper; never on the
  Anthropic module, whatever the profile says. -/
  | asText
  /-- Unsigned (foreign or unsealed) reasoning text sent in the target's own reasoning field, on a
  chat target whose reasoning is plain text (`reasoning_content` or `reasoning`); elsewhere
  dropped. -/
  | asReasoning
  deriving DecidableEq

/-- A provider as the gateway is configured for it. -/
structure Profile where
  module : Module
  /-- The operator of the endpoint (`"anthropic"`, `"deepseek"`, ...): seals belong to it. -/
  issuer : String
  /-- Anthropic workspace, Google project, OpenAI org, xAI team, AWS account. -/
  account : String
  model : String
  modelFamily : String
  /-- A sealed artifact is accepted back only from the same account. -/
  accountBound : Bool
  modelRule : ModelRule
  /-- The native level name for each neutral effort this model supports. -/
  efforts : List (Effort × String)
  foreignReasoning : ForeignReasoning
  /-- Replace provider message, code, type and names in everything shown to the client. -/
  hideProvider : Bool
  /-- The largest native request body accepted, in UTF-8 bytes of its compact form. -/
  contextLimit : Nat
  /-- The model's configured max output tokens (`capabilities.max_output`), the output limit of a
  target that requires one when the client gives none. -/
  maxOutput : Option Nat := none
  /-- Operator opt-in for stateless request-tail projection only. -/
  requestTail : Bool := false
  deriving DecidableEq

/-! ## The neutral conversation -/

/-- Who issued a sealed artifact: the module and issuer, the account, the model, the end user it
was bound to, and the conversation prefix it was issued after. -/
structure Tag where
  module : Module
  issuer : String
  account : String
  model : String
  modelFamily : String
  /-- The end user (OpenAI `safety_identifier`) the request that issued it named, if any. -/
  endUser : Option String
  /-- SHA-256 binding of the conversation prefix the artifact was issued after: `v2:` and 64
  lowercase hex characters. Its size does not grow with the conversation or with the number of
  earlier seals. -/
  prefixHash : String
  deriving DecidableEq

/-- The sealed layer: opaque bytes (a signature, redacted or encrypted reasoning, a provider id,
an original native block) and the tag of their issuer. -/
structure Sealed where
  tag : Tag
  payload : String
  deriving DecidableEq

/-- Media, by its own bytes or a URL, with its media type. A provider file id is never here: it
is the sealed layer of the part. -/
inductive Media where
  | url (mediaType : String) (uri : String)
  | inline (mediaType : String) (base64 : String)
  deriving DecidableEq

/-- One item of a tool result's content. -/
inductive ResultItem where
  | text (s : String)
  | image (media : Media)
  /-- A structured result: any JSON value. -/
  | json (value : Json)
  deriving DecidableEq

/-- The common layer of a part: what every provider understands. `artifact` is a part that is
nothing but its sealed layer (redacted thinking, an empty part that only carries a signature).
A `toolResult` inside an assistant turn is the visible form of a server-side tool result. -/
inductive Common where
  | text (s : String)
  | image (media : Media)
  | file (media : Media) (name : Option String)
  | toolCall (id : String) (name : String) (args : Json.Members)
  | toolResult (callId : String) (content : List ResultItem) (isError : Bool)
  | reasoning (text : String)
  | artifact
  deriving DecidableEq

/-- A part: its common layer, its sealed layer if it has one, and whether a cache breakpoint is
set on it. -/
structure Part where
  common : Common
  sealed : Option Sealed
  cacheBreakpoint : Bool
  deriving DecidableEq

/-- When a mid-conversation system message stops applying. -/
inductive ClearAt where
  /-- Anthropic `"clear_at": "next_user_message"`: it applies up to the next user turn. -/
  | nextUserMessage
  deriving DecidableEq

/-- The role of a turn after the top system prompt; `system` is a mid-conversation insert,
with the moment it is cleared at, if any. -/
inductive Role where
  | user
  | assistant
  | system (clearAt : Option ClearAt)
  deriving DecidableEq

structure Turn where
  role : Role
  parts : List Part
  deriving DecidableEq

/-- A tool the model may call. -/
structure Tool where
  name : String
  description : String
  inputSchema : Json
  /-- Per-function schema enforcement. Absent: the target's own default. -/
  strict : Option Bool := none
  deriving DecidableEq

/-- A conversation: the top system prompt, the tools, the turns. All of it is the prefix a
signature is bound to. -/
structure Conversation where
  system : List Part
  tools : List Tool
  turns : List Turn
  deriving DecidableEq

inductive ToolChoice where
  | auto
  | none
  | required
  | named (name : String)
  deriving DecidableEq

/-- The neutral settings. Optional members arrive as `Option`, as an empty list, or as a flag
whose absence is `false` (`strictTools`, `textOnly`, `streamUsage`) or `true`
(`parallelToolCalls`). No member of a client request is dropped: each is carried to the target
(`seed` .. `logitBias` are passed through to a chat-dialect target, translated where the target's
dialect documents an equivalent) or the request is refused naming it. -/
structure Settings where
  effort : Effort
  toolChoice : ToolChoice
  /-- `none`: no limit is sent; a module that requires one rejects it. -/
  maxOutputTokens : Option Nat
  stream : Bool
  /-- `false`: the model may call at most one tool per turn. -/
  parallelToolCalls : Bool
  /-- Gemini: with tools and choice auto, function-calling mode VALIDATED instead of AUTO. -/
  strictTools : Bool
  /-- Gemini: `"responseModalities":["TEXT"]` in generationConfig. -/
  textOnly : Bool
  temperature : Option Decimal
  topP : Option Decimal
  stopSequences : List String
  /-- The client's end user (`user` / `safety_identifier`); OpenAI binds reasoning to it. -/
  endUser : Option String
  /-- Client `stream_options.include_usage`: a final usage chunk in the client stream. -/
  streamUsage : Bool
  /-- `seed`, a whole number. -/
  seed : Option Int
  /-- `n`, the number of choices. The gateway answers one choice, so only 1 is carried; any other
  number is refused naming `n`. -/
  n : Option Nat
  /-- `response_format`, the client's object as it came (`text`, `json_object`, `json_schema`). -/
  responseFormat : Option Json
  /-- `logprobs`. -/
  logprobs : Option Bool
  /-- `top_logprobs`. -/
  topLogprobs : Option Nat
  /-- `presence_penalty`. -/
  presencePenalty : Option Decimal
  /-- `frequency_penalty`. -/
  frequencyPenalty : Option Decimal
  /-- `logit_bias`, the client's object as it came. -/
  logitBias : Option Json
  deriving DecidableEq

/-! ## What a provider answers -/

/-- A native error as it arrived: HTTP status, response headers (names as sent), body (a body
that was not JSON comes as `Json.str` of its text). -/
structure NativeError where
  status : Nat
  headers : List (String × String)
  body : Json
  deriving DecidableEq

/-- One frame of an AWS binary event-stream (Bedrock), its binary framing and CRC removed: the
frame's headers (`:event-type`, `:message-type`, `:exception-type`, ...) and its JSON payload. -/
structure EventFrame where
  headers : List (String × String)
  payload : Json
  deriving DecidableEq

/-- A stream as it arrived. Text streams (SSE, NDJSON: the module says which) are pieces of text
split anywhere; an AWS event-stream is its frames in order. -/
inductive StreamInput where
  | text (chunks : List String)
  | events (frames : List EventFrame)
  deriving DecidableEq

/-- No HTTP answer came. -/
inductive TransportFailure where
  | timeout
  | connectionFailed
  deriving DecidableEq

/-- Whatever the provider answered to a native request. -/
inductive NativeResponse where
  | body (json : Json)
  | stream (s : StreamInput)
  | failed (e : NativeError)
  | transport (f : TransportFailure)
  deriving DecidableEq

/-- What the glue stamps on a client reply: the reply id and its creation time (Unix seconds).
The provider's own ids never reach the client. The glue gives the gateway's request id and the
request's time, so `id` is `chatcmpl-<request id>` for a chat client and `resp_<request id>` for a
Responses client, and `created` is the request's time (the `time` of its charge query); the reply
shows both verbatim. -/
structure ReplyMeta where
  id : String
  created : Nat
  deriving DecidableEq

/-! ## What is seen -/

/-- A native request: the path (with query) under the profile's base URL, the non-secret headers
it needs, and the body. Base URL and credentials are the glue's. -/
structure NativeRequest where
  path : String
  headers : List (String × String)
  body : Json
  deriving DecidableEq

/-- Why the model stopped, in neutral terms. -/
inductive StopReason where
  | endTurn
  | maxTokens
  | toolUse
  | stopSequence
  | other
  deriving DecidableEq

/-- Token counts the provider reported; `none` when it reported none. They have OpenAI's meaning,
whatever the module: `inputTokens` is every prompt token, cache reads and cache writes included,
`cachedInputTokens` the cache reads among them; `outputTokens` is every completion token, reasoning
included, `reasoningTokens` the reasoning among them. The client sees `prompt_tokens`,
`completion_tokens` and their sum as `total_tokens`. What is charged is `UsageRecord`, not this. -/
structure Usage where
  inputTokens : Option Nat
  outputTokens : Option Nat
  cachedInputTokens : Option Nat
  reasoningTokens : Option Nat
  deriving DecidableEq

/-- Why a provider refused, as our neutral class. -/
inductive RefusalReason where
  | policy
  | recitation
  | other
  deriving DecidableEq

/-- The neutral error classes. -/
inductive ErrorClass where
  | invalidRequest
  | authentication
  | permission
  | notFound
  | requestTooLarge
  | contextLengthExceeded
  /-- The target cannot express a neutral feature. -/
  | unsupportedFeature
  | rateLimited
  /-- Billing or credits. -/
  | quotaExceeded
  | overloaded
  | serverError
  | timeout
  | refused
  /-- The stream ended without its end marker. -/
  | streamInterrupted
  deriving DecidableEq

/-- When to retry: whole seconds, or an HTTP-date kept verbatim (there is no clock to convert it). -/
inductive RetryAfter where
  | seconds (n : Nat)
  | date (httpDate : String)
  deriving DecidableEq

/-- The provider's own error, verbatim: the status it sent, its error type and code (HTTP error
type, gRPC status, AWS exception name), its message. -/
structure ProviderDetail where
  status : Nat
  type : Option String
  code : Option String
  message : String
  deriving DecidableEq

/-- Who made an error: the gateway (the rule that rejected), or the provider (verbatim). -/
inductive Origin where
  | gateway (rule : String)
  | provider (detail : ProviderDetail)
  deriving DecidableEq

/-- A request size against a limit (context_length_exceeded). -/
structure SizeOver where
  limit : Nat
  size : Nat
  deriving DecidableEq

/-- The neutral error model. -/
structure NeutralError where
  cls : ErrorClass
  /-- The HTTP status shown to the client. -/
  status : Nat
  message : String
  origin : Origin
  retryable : Bool
  retryAfter : Option RetryAfter
  /-- The offending field path in the client request. -/
  param : Option String
  size : Option SizeOver
  deriving DecidableEq

/-- An HTTP reply to the client: status, headers, JSON body. -/
structure HttpReply where
  status : Nat
  headers : List (String × String)
  body : Json
  deriving DecidableEq

/-! ## Router, configuration, usage

The tenant configuration, what the gateway knows when it routes (the client request, this request's
failed attempts, the health table, the key's meter, the clock, a random number, the classifier's
answer), the decision, the usage record and its cost, and the enumeration of `explain`.
-/

/-- An exact non-negative rational `num / den`: a price per 1M tokens, a weight, a budget in USD, a
cost, a timeout in seconds. A `den` of 0 is refused by the configuration check. Two values are the
same number when `a.num * b.den = b.num * a.den`; every rational the program shows (a cost, a spent
amount) is in lowest terms with `den ≥ 1`. -/
structure Ratio where
  num : Nat
  den : Nat
  deriving DecidableEq

/-- A capability a model has and a request may need. A request with images needs `vision`; with
tools or tool messages `tools`; with a reasoning effort other than none `reasoning`. An embeddings
request needs `embeddings` and nothing else; a chat request never needs it. -/
inductive Capability where
  | tools
  | vision
  | reasoning
  | embeddings
  deriving DecidableEq

/-! ### Configuration (one document per tenant, `version: 1`) -/

/-- Where a provider is reached: a base URL, or a cloud project and region (Vertex, Bedrock). -/
inductive Endpoint where
  | url (base : String)
  | cloud (project : String) (region : String)
  deriving DecidableEq

/-- `providers.<name>`. `key` is a reference to a secret (an environment variable or a vault path),
never the secret itself; the glue resolves it. `dataCollection`: the provider may keep or train on
requests (absent in the document: true), so a request with `data_collection: deny` avoids it. -/
structure ProviderCfg where
  name : String
  module : Module
  endpoint : Endpoint
  key : String
  dataCollection : Bool
  deriving DecidableEq

/-- `models.<name>.capabilities`; `context` and `maxOutput` in tokens. `embeddings` (absent in the
document: false): the model answers embeddings requests; its price is then the input rate
`price.input` per 1M input tokens. -/
structure Capabilities where
  tools : Bool
  vision : Bool
  reasoning : Bool
  context : Nat
  maxOutput : Nat
  embeddings : Bool
  deriving DecidableEq

/-- A price tier: it applies to the whole request when its input (input + cache_read +
cache_write tokens) is above `aboveInputTokens`; the highest such tier wins. An absent field takes
the base price's value. USD per 1M tokens. -/
structure PriceTier where
  aboveInputTokens : Nat
  input : Ratio
  output : Ratio
  cacheRead : Option Ratio
  cacheWrite : Option Ratio
  reasoning : Option Ratio
  deriving DecidableEq

/-- `models.<name>.price`, USD per 1M tokens. `reasoning` absent: reasoning tokens cost `output`. -/
structure Price where
  input : Ratio
  output : Ratio
  cacheRead : Ratio
  cacheWrite : Ratio
  reasoning : Option Ratio
  tiers : List PriceTier
  deriving DecidableEq

/-- `models.<name>`: capabilities, the native name of each neutral effort, price, and
`bytes_per_token`: how many bytes of text make one token when a count the provider did not report
is estimated (`none`, absent in the document: 4; a value of 0 is refused by the configuration
check). -/
structure ModelCfg where
  name : String
  capabilities : Capabilities
  efforts : List (Effort × String)
  price : Price
  bytesPerToken : Option Ratio
  deriving DecidableEq

/-- One entry of `deployments`: a config model served by a provider under the provider's model id
`name`. Its id, used in route trees, the health table and the route state, is
`provider ++ "/" ++ name`, unique in the config. Limits per minute; timeouts in seconds. -/
structure DeploymentCfg where
  model : String
  provider : String
  name : String
  issuer : String
  accountBound : Bool
  rpm : Option Nat
  tpm : Option Nat
  timeout : Option Ratio
  ttftTimeout : Option Ratio
  accountScope : Option String := none
  modelRule : Option ModelRule := none
  foreignReasoning : ForeignReasoning := .drop
  requestTail : Bool := false
  deriving DecidableEq

/-- A leaf of a route tree: one deployment (by id), or a model (all its deployments, in config
order, as an ordered fallback). -/
inductive Leaf where
  | deployment (id : String)
  | model (name : String)
  deriving DecidableEq

/-- Whose limits, counters or balance: the end user's own, or the account it belongs to. -/
inductive Scope where
  | user
  | account
  deriving DecidableEq

/-- What a budget guard asks of one named limit, in the business's unit. With `spent` the amount the
glue gives for the limit's current window (no counter, or one for another window: 0) and `amount`
the limit:
- `remainingBelow x`: `amount - spent < x` (signed: an overdraft makes it negative);
- `usedAtLeast f`: `spent ≥ f * amount` (the fraction used; an amount of 0 is used up at once);
- `reached`: `spent ≥ amount`, the limit is used up (overdraft not counted). -/
inductive BudgetTest where
  | remainingBelow (amount : Ratio)
  | usedAtLeast (fraction : Ratio)
  | reached
  deriving DecidableEq

/-- A guard's predicate on what the gateway knows. `priceInAtMost`, `priceOutAtMost` and
`latencyAtMost` speak of the deployment a leaf below would pick (base price; a deployment with no
observed latency passes); `budget` of the end user's limit named `limit` (of the user, or of its
account), known only to `admit` (in `route`, which has no end user, it is false); the others of the
request, the key and the classifier answer. -/
inductive Cond where
  | always
  | needs (c : Capability)
  /-- The estimated input is at least this many tokens. -/
  | inputAtLeast (tokens : Nat)
  | priceInAtMost (usdPerM : Ratio)
  | priceOutAtMost (usdPerM : Ratio)
  | latencyAtMost (ms : Nat)
  | key (name : String)
  | keyTag (tag : String)
  | classifier (answer : String)
  | turnBoundary
  | toolLoop
  /-- A downgrade guard on the user's (or its account's) limit `limit`. -/
  | budget (scope : Scope) (limit : String) (test : BudgetTest)
  | not (c : Cond)
  | and (a : Cond) (b : Cond)
  | or (a : Cond) (b : Cond)
  deriving DecidableEq

mutual
/-- A route's strategy tree as the config writes it. The basis is `leaf`, `guard`, `first`
(ordered fallback) and `weighted` (weighted choice by the random number); `ref` names another
route, whose tree stands in its place (no cycles). `single`, `fallback`, `loadbalance`,
`conditional` and `decisionModel` are sugar, each equal to its expansion in the basis:
- `single l` = `leaf l`; `fallback os` = `first os`; `loadbalance ws` = `weighted ws`;
- `conditional bs os` = `first` of `guard c s` for each branch, then `os`;
- `decisionModel classifier cs os` = `first` of `guard (classifier name) s` for each choice, then
  `os`. `classifier` names the external classifier the glue asks. -/
inductive Strategy where
  | leaf (l : Leaf)
  | ref (route : String)
  | guard (cond : Cond) (s : Strategy)
  | first (options : Strategy.Options)
  | weighted (options : Strategy.Weights)
  | single (l : Leaf)
  | fallback (options : Strategy.Options)
  | loadbalance (options : Strategy.Weights)
  | conditional (branches : Strategy.Branches) (otherwise : Strategy.Options)
  | decisionModel (classifier : String) (choices : Strategy.Choices) (otherwise : Strategy.Options)

/-- Options in order. -/
inductive Strategy.Options where
  | nil
  | cons (s : Strategy) (tail : Strategy.Options)

/-- Weighted options in order; every weight a positive rational. -/
inductive Strategy.Weights where
  | nil
  | cons (weight : Ratio) (s : Strategy) (tail : Strategy.Weights)

/-- `conditional` branches in order. -/
inductive Strategy.Branches where
  | nil
  | cons (cond : Cond) (s : Strategy) (tail : Strategy.Branches)

/-- `decision_model` choices: the classifier's answer names one. -/
inductive Strategy.Choices where
  | nil
  | cons (name : String) (s : Strategy) (tail : Strategy.Choices)
end

deriving instance DecidableEq for Strategy, Strategy.Options, Strategy.Weights, Strategy.Branches,
  Strategy.Choices

/-- How long a chat keeps its deployment: the whole chat, one agent turn (default), one request. -/
inductive Stick where
  | chat
  | turn
  | request
  deriving DecidableEq

/-- `routes.<name>`. `on`: the error classes (their client names, `rate_limited`, `overloaded`, ...)
that allow leaving a target; the check refuses any other string. `retries`: how many times one
deployment is tried again in one request on a retryable error not in `on` (absent: 0). -/
structure RouteCfg where
  name : String
  strategy : Strategy
  stick : Stick
  on : List String
  retries : Nat
  deriving DecidableEq

/-- `health`: a deployment with more than `allowedFails` failures within the last
`cooldownSeconds` is not chosen. -/
structure HealthCfg where
  allowedFails : Nat
  cooldownSeconds : Nat
  deriving DecidableEq

inductive Period where
  | day
  | week
  | month
  | total
  deriving DecidableEq

structure Budget where
  usd : Ratio
  period : Period
  deriving DecidableEq

/-- `keys.<name>`: a client key as the glue authenticated it. `expires` in Unix seconds. -/
structure KeyCfg where
  name : String
  routes : List String
  budget : Option Budget
  rpm : Option Nat
  tpm : Option Nat
  expires : Option Nat
  tags : List String
  deriving DecidableEq

/-- `request_overrides`: which members of the client's `"provider"` object it may send. -/
structure OverridesCfg where
  order : Bool
  allowFallbacks : Bool
  sort : Bool
  maxPrice : Bool
  requireParameters : Bool
  dataCollection : Bool
  deriving DecidableEq

/-- One tenant's configuration document. The glue parses the JSON into this (a member of the wrong
JSON type is its error, with the path); everything else is checked by the program. -/
structure Config where
  version : Nat
  providers : List ProviderCfg
  models : List ModelCfg
  deployments : List DeploymentCfg
  routes : List RouteCfg
  health : HealthCfg
  keys : List KeyCfg
  overrides : OverridesCfg
  deriving DecidableEq

/-- What is wrong with a config. -/
inductive ConfigProblem where
  | unsupportedVersion (version : Nat)
  | duplicateName (name : String)
  | unknownProvider (name : String)
  | unknownModel (name : String)
  | unknownDeployment (id : String)
  | unknownRoute (name : String)
  | zeroDenominator
  | nonPositiveWeight
  | emptyOptions
  | unknownErrorClass (name : String)
  | routeCycle (route : String)
  /-- Tiers not strictly increasing in `aboveInputTokens`. -/
  | unorderedTiers
  /-- An effort whose native name is listed twice, or a model with reasoning and no effort. -/
  | badEfforts
  /-- A model's `bytes_per_token` of 0 (an estimate would divide by it). -/
  | nonPositiveBytesPerToken
  deriving DecidableEq

/-- An invalid config is rejected whole: the first problem in document order, and its path
(`routes.main.strategy.first[1].guard`, `deployments[3].provider`, ...). -/
structure ConfigError where
  path : String
  problem : ConfigProblem
  deriving DecidableEq

/-! ### What the gateway knows when it routes -/

/-- A failed attempt of this request, in order: the deployment id and the neutral error it gave. -/
structure Attempt where
  deployment : String
  error : NeutralError
  deriving DecidableEq

/-- The health table's row for a deployment (rows absent: healthy, never failed, no latency).
`pausedUntil`, `failures`: Unix seconds; `requests`, `tokens`: in the last 60 s. -/
structure HealthEntry where
  deployment : String
  pausedUntil : Option Nat
  failures : List Nat
  latencyMs : Option Nat
  requests : Nat
  tokens : Nat
  deriving DecidableEq

/-- The key's meter as the glue keeps it: USD spent in the budget's current period, requests and
tokens in the last 60 s. -/
structure KeyMeter where
  spent : Ratio
  requests : Nat
  tokens : Nat
  deriving DecidableEq

/-- One routing question. The route name is the client request's `"model"`; the overrides are its
`"provider"` member; the route state is the `"route"` string inside the `"provant"` member of its
last assistant message, signed with `secret` (HMAC-SHA-256). `random` is uniform in
`[0, 2^32)`; `classifier` is the external classifier's answer, if it was asked. -/
structure RouteQuery where
  config : Config
  secret : String
  key : String
  request : Json
  attempts : List Attempt
  health : List HealthEntry
  meter : KeyMeter
  now : Nat
  random : Nat
  classifier : Option String
  deriving DecidableEq

/-- A property `explain` checks over every path of a route. -/
inductive Property where
  /-- No path ends on a deployment whose base price.in exceeds this. -/
  | priceInAtMost (usdPerM : Ratio)
  | priceOutAtMost (usdPerM : Ratio)
  /-- Every path whose request needs `need` tries only models with capability `has`. -/
  | needsUses (need : Capability) (has : Capability)
  /-- Every path tries only these deployments. -/
  | onlyDeployments (ids : List String)
  /-- No path makes more than this many attempts. -/
  | attemptsAtMost (n : Nat)
  deriving DecidableEq

/-! ### What is seen of routing, usage and explain -/

/-- Where a decision sends: the deployment, and the core profile it is sent with (`profileOf`:
module of the provider; issuer, account binding, model rule and foreign reasoning of the deployment;
account = the deployment's account scope, else the provider name; model = the provider's model id;
model family = the config model; efforts and output limit of the model; provider shown; body limit
32 MiB), plus the endpoint, the secret reference and the timeouts for the glue. -/
structure Target where
  deployment : String
  provider : String
  model : String
  profile : Profile
  endpoint : Endpoint
  keyRef : String
  timeout : Option Ratio
  ttftTimeout : Option Ratio
  deriving DecidableEq

/-- Why a deployment of the tree was passed over. -/
inductive SkipReason where
  | missing (c : Capability)
  /-- Its context window is below the estimated input. -/
  | context (window : Nat) (estimated : Nat)
  /-- `require_parameters`: `max_tokens` above its max_output, or an effort it has no name for. -/
  | parameters
  | notInOrder
  | overMaxPrice
  | dataCollection
  | paused (pausedUntil : Nat)
  | failing (failures : Nat)
  | overRpm
  | overTpm
  deriving DecidableEq

structure Skip where
  deployment : String
  reason : SkipReason
  deriving DecidableEq

/-- Why a request is not sent. -/
inductive RouteError where
  /-- The client request cannot be read for routing (`model` missing, a bad `"provider"`). -/
  | invalidRequest (param : String) (message : String)
  | unknownKey (key : String)
  | keyExpired (expiredAt : Nat)
  | unknownRoute (route : String)
  | routeNotAllowed (route : String)
  | overrideNotAllowed (field : String)
  | budgetExceeded (spent : Ratio) (budget : Ratio)
  | keyRpmExceeded (limit : Nat)
  | keyTpmExceeded (limit : Nat)
  /-- No attempt was made and no deployment qualifies: every one considered, and why not. -/
  | noTarget (skipped : List Skip)
  /-- Attempts were made and no target is left (or the last error's class is not in `on` and has
  no retry left): the number of attempts and the last provider error in full. -/
  | exhausted (attempts : Nat) (last : NeutralError)
  deriving DecidableEq

/-- The router's decision. `state` is the signed route state for the `"route"` member of the
reply's `"provant"`. `next` names the deployment left. A failure carries the client's HTTP reply. -/
inductive Decision where
  | send (target : Target) (state : String)
  | retry (target : Target) (state : String)
  | next (left : String) (target : Target) (state : String)
  | fail (e : RouteError) (reply : HttpReply)
  deriving DecidableEq

/-- Neutral usage: disjoint token counts. `input` excludes cache reads and writes, `output`
excludes reasoning, so cost is the sum of each count times its own price. -/
structure UsageRecord where
  input : Nat
  cacheRead : Nat
  cacheWrite : Nat
  output : Nat
  reasoning : Nat
  deriving DecidableEq

inductive UsageError where
  | unknownDeployment (id : String)
  /-- The body or stream has none of the module's documented usage fields. -/
  | notReported
  /-- The documented fields contradict each other (cached above the prompt total, reasoning above
  the output total). -/
  | inconsistent (field : String)
  /-- The provider answered an error, or nothing. -/
  | noAnswer
  /-- `usage_invalid`: a token count the module documents is present and is not a whole number below
  2^53 -- negative, fractional, 2^53 or more, a `Json.numLit`, a string, a boolean, an array or an
  object. `field` is its path in the body (`usage.prompt_tokens`, `usageMetadata.promptTokenCount`);
  for a stream, in the body the stream adds up to. An absent member and a `null` one are never
  invalid. -/
  | invalid (field : String)
  deriving DecidableEq

/-- An estimated input size band `[atLeast, below)`, in tokens (`below` none: unbounded). -/
structure SizeBand where
  atLeast : Nat
  below : Option Nat
  deriving DecidableEq

/-- What a path starts from: the needs, the size band, the key, the classifier's answer, and the
stick state (the chat's current deployment, if any; at a turn boundary; inside a tool loop). -/
structure PathStart where
  needs : List Capability
  size : SizeBand
  key : String
  classifier : Option String
  current : Option String
  turnBoundary : Bool
  toolLoop : Bool
  deriving DecidableEq

inductive Step where
  | skipped (s : Skip)
  | failed (deployment : String) (cls : ErrorClass)
  deriving DecidableEq

inductive PathEnd where
  | sent (deployment : String)
  | exhausted (last : ErrorClass)
  | noTarget
  deriving DecidableEq

/-- One path: its start, the branch taken at each weighted choice met, the steps, the end. -/
structure Path where
  start : PathStart
  picks : List Nat
  steps : List Step
  finish : PathEnd
  deriving DecidableEq

structure Check where
  property : Property
  holds : Bool
  /-- The first path that breaks it. -/
  counterexample : Option Path
  deriving DecidableEq

/-! ## Real streaming

A reply to a native stream is translated piece by piece: `streamStart` once per request, then
`streamFeed` for every run of bytes the provider sent (cut anywhere), then `streamFinish` with how
the transport ended. Each step is one command: it is given the state the previous step showed and
shows the state it moves to and the client SSE pieces to send now. The state is plain data the glue
hands back unchanged; what it holds is decided here so that a step needs only it and the bytes that
arrived, never the bytes of an earlier step.
-/

/-- What a stream is for, fixed at its start: the profile it was sent with, the client request as
the core read it (its conversation and settings; `settings.streamUsage` asks for the usage chunk),
the model name shown in every chunk (the client's), the reply stamp, the signed route state of a
routed request (`none`: not routed), and the tag every seal of this reply is issued under (its
prefix hash is computed once, at the start). -/
structure StreamSetup where
  profile : Profile
  conversation : Conversation
  settings : Settings
  model : String
  stamp : ReplyMeta
  route : Option String
  tag : Tag
  deriving DecidableEq

/-- Where a `<think>` carrier is in the visible text: no tag met yet, inside the reasoning, past it
(the closing tag met, or text that is not a tag came first). -/
inductive ThinkPhase where
  | before
  | inside
  | after
  deriving DecidableEq

/-- A content block of the provider still open: the provider's key for it (an Anthropic or
Interactions index, a Responses output index or item id, a chat tool index, a Converse block
index; `""` where the module has none), the position of its part in `StreamState.parts`, the tool
arguments text so far (a call's arguments are JSON only once the block closes), the sealed payload
so far (signature or encrypted fragments, the native block), and the client `tool_calls` index
when it is a call. A block leaves `StreamState.blocks` when it closes, so the blocks searched at an
event are the open ones only. -/
structure OpenBlock where
  key : String
  position : Nat
  arguments : String
  sealed : String
  toolIndex : Option Nat
  deriving DecidableEq

/-- The wire a client stream is written in: chat.completions chunks, or OpenAI Responses events
(`response.created`, `response.output_item.added`, `response.output_text.delta`, ...,
`response.completed` with the usage). -/
inductive ClientWire where
  | chat
  | responses
  deriving DecidableEq

/-- What the client stream has shown so far in its wire. `chat`: nothing beyond what the rest of
`StreamState` says (every stream `streamStart` begins). `responses`: how many events were sent (the
next event's `sequence_number`; 0: not even `response.created`), and the position in
`StreamState.parts` of the part whose output item is open on the client (added, not yet done; none:
no item open). -/
inductive WireState where
  | chat
  | responses (sent : Nat) (openItem : Option Nat)
  deriving DecidableEq

/-- How a stream stands. `streaming`: more may come. Once its end is shown, every later step shows
nothing, and the phase says how it ended. `completed`: with its reply (the final pieces, the finish
chunk, `[DONE]`); `interrupted`: with an error after content was shown (`stream_interrupted`);
`failed`: with an error before any content was shown (the step gave the error back for the router to
fall back on, and the client was shown nothing of this stream). -/
inductive StreamPhase where
  | streaming
  | completed
  | interrupted
  | failed
  deriving DecidableEq

/-- What a stream keeps of one part of the assistant turn, so that the state does not grow with the
text shown. `text`: a text part the client stream shows as it arrives, kept as its length in
characters, its seal and its cache breakpoint: the client already has its characters, and the
reply's `"provant"` names a text part by its length only. `whole`: any other part, whole: a
reasoning text, a tool call once its arguments are complete JSON, an image; and a text whose
characters a later piece repeats (the Responses wire's `response.output_text.done` and
`response.completed`). -/
inductive StreamPart where
  | text (length : Nat) (sealed : Option Sealed) (cacheBreakpoint : Bool)
  | whole (part : Part)
  deriving DecidableEq

/-- What the client stream has shown of one tool call, kept at its client `tool_calls` index: the
position of its part in `StreamState.parts`, the provider's id and the name it was shown with, and
whether a fragment of its arguments has been shown. -/
structure ShownCall where
  position : Nat
  id : String
  name : String
  argsShown : Bool
  deriving DecidableEq

/-- The state of one stream between two steps.
- `carry`: the bytes received and not yet consumed: an unfinished line (SSE, NDJSON), an
  unfinished AWS event-stream frame, an incomplete UTF-8 sequence.
- `lines`: the complete lines of the SSE event not yet ended by its blank line.
- `parts`: the assistant turn so far, in turn order, as the stream keeps it (`StreamPart`; a text
  or reasoning part grows as its deltas arrive; a part's seal is set when its sealed payload is
  complete).
- `blocks`: the provider's blocks still open.
- `held`: visible text held back because it may still be the start of a `<think>` or `</think>` tag
  (at most 7 characters); `think`: where the carrier is.
- `toolCalls`: the client `tool_calls` indices given so far.
- `started`: a piece with content (text, reasoning, a tool call) has been sent; an error before it
  leaves the router free to fall back, an error after it is `stream_interrupted`.
- `usage`, `stop`, `refusal`, `finished`: what the provider reported so far: usage counts, the stop
  reason, a refusal (class and native code), whether its end marker came.
- `phase`: streaming, or how it ended.
- `wire`: the client's wire and what it has shown of it.
- `calls`: what the client stream has shown of each tool call, by client index.
  There is no record of the deltas shown: what was shown is told by `parts`, `held` and `calls`.
- `reported`: the members of the body the stream adds up to that metering reads, as read so far: the
  provider's usage members, and what `charge` counts as images and server-side tool calls without
  their content, merged as the module's assembler merges them into that body (none while nothing of
  it came).
- `forwarded`: the content bytes the client stream has shown: the UTF-8 bytes of every text,
  reasoning, tool name and argument fragment shown, without the JSON around them.

Nothing here grows with the number of events or deltas. What grows with the stream is what its
final pieces show: one entry per part (a text part by its length), and in full the reasoning text,
tool-call arguments, seals and the text on the Responses wire; and the event being read (`carry`,
`lines`). -/
structure StreamState where
  setup : StreamSetup
  carry : ByteArray
  lines : List String
  parts : Array StreamPart
  blocks : List OpenBlock
  held : String
  think : ThinkPhase
  toolCalls : Nat
  started : Bool
  usage : Usage
  stop : Option StopReason
  refusal : Option (RefusalReason × Option String)
  finished : Bool
  phase : StreamPhase
  wire : WireState
  calls : Array ShownCall
  reported : Json.Members
  forwarded : Nat
  deriving DecidableEq

/-- How the transport ended: closed normally (whether the provider's stream was complete is told by
its own end marker, not by this), cut, or the provider answered an HTTP error instead of a stream
(status, headers, body as for `mapError`). -/
inductive StreamEnd where
  | clean
  | cut
  | providerError (e : NativeError)
  deriving DecidableEq

/-! ## Billing

Per-user billing and limits. A business runs the gateway for its end users; the glue tells them
apart (the OpenAI `user` field, a header, or a per-user virtual key), reads from its own database
the user's record and counters, and gives them to the core with the query. The core decides and
computes; it stores nothing. Amounts are exact rationals in the business's unit.
-/

/-- An exact signed rational `num / den`: a prepaid balance, which an overdraft makes negative. A
`den` of 0 is read as no balance (0). -/
structure Amount where
  num : Int
  den : Nat
  deriving DecidableEq

/-- The business's unit, in which limits, balances and client charges are counted.
- `usd`: dollars;
- `credits r`: credits, one credit worth `r` USD (`credits (1/1000)`: 1 credit = 0.001 USD);
- `tokens`: tokens (all five counts of the usage summed);
- `requests`: requests (each answered request counts 1). -/
inductive BillingUnit where
  | usd
  | credits (usdPerCredit : Ratio)
  | tokens
  | requests
  deriving DecidableEq

/-- A limit's window. Calendar windows are UTC: a day starts at 00:00:00, a month at 00:00:00 of
its first day. A rolling window of N hours (N days) is one of the consecutive windows of that length
laid end to end from the owner's anchor time, so the window a moment is in, its start and its reset
time are functions of the moment alone. -/
inductive WindowKind where
  | calendarDay
  | calendarMonth
  | rollingHours (n : Nat)
  | rollingDays (n : Nat)
  deriving DecidableEq

/-- One limit: its name (unique within its plan, account or user), its window and the amount
allowed in one window, in the unit. -/
structure LimitCfg where
  name : String
  window : WindowKind
  amount : Ratio
  deriving DecidableEq

/-- `billing.plans.<name>`.
- `limits`: the plan's limits per user;
- `rpm`, `tpm`: the user's requests and tokens in the last 60 s must stay below these;
- `routes`: the routes (virtual models, the client's `"model"`) a user of the plan may request;
  `none`: every route of the config;
- `overdraft`: a soft margin, in the unit: a limit admits while `spent < amount + overdraft`, a
  prepaid balance while `balance + overdraft > 0`;
- `prepaid`: admission also needs the balance (the account's when the user has one, else the
  user's). -/
structure PlanCfg where
  name : String
  limits : List LimitCfg
  rpm : Option Nat
  tpm : Option Nat
  routes : Option (List String)
  overdraft : Ratio
  prepaid : Bool
  deriving DecidableEq

/-- `billing.accounts.<id>`: a group of users with a shared budget (its own limits, counted over all
its users) and its own overdraft margin; a frozen account refuses all its users. `anchor`: Unix
seconds its rolling windows are laid from. -/
structure AccountCfg where
  id : String
  limits : List LimitCfg
  overdraft : Ratio
  frozen : Bool
  anchor : Nat
  deriving DecidableEq

/-- `billing.users.<id>`: the user's plan, account, per-user limits (a limit with the name of one of
the plan's replaces it; any other is added), rpm/tpm overriding the plan's, the frozen flag, and the
anchor of its rolling windows (Unix seconds, e.g. its sign-up time). -/
structure UserCfg where
  id : String
  plan : String
  account : Option String
  limits : List LimitCfg
  rpm : Option Nat
  tpm : Option Nat
  frozen : Bool
  anchor : Nat
  deriving DecidableEq

/-- `billing.keys.<key>`: a per-user virtual key, as the glue authenticated it, mapped to its user;
`routes` narrows the plan's routes further (`none`: the plan's). -/
structure UserKeyCfg where
  key : String
  user : String
  routes : Option (List String)
  deriving DecidableEq

/-- The price of one server-side tool call, by the tool's neutral name (`web_search`, `web_fetch`,
`code_execution`, `file_search`, `google_search`). -/
structure ToolPrice where
  tool : String
  price : Ratio
  deriving DecidableEq

/-- Prices beyond tokens: per generated image, per second of audio, per server-side tool call (a
tool not listed costs 0), and a fixed fee per request. -/
structure ExtraPrice where
  perImage : Ratio
  perAudioSecond : Ratio
  perToolCall : List ToolPrice
  perRequest : Ratio
  deriving DecidableEq

/-- `billing.costs.<model>`: the provider's prices beyond tokens for a config model, in USD. The
token price stays `models.<name>.price`. A model with no entry costs only its tokens. -/
structure ModelCost where
  model : String
  extras : ExtraPrice
  deriving DecidableEq

/-- A client price in the unit: per 1M tokens (with tiers, read as for `Price`) and beyond tokens. -/
structure ClientPrice where
  tokens : Price
  extras : ExtraPrice
  deriving DecidableEq

/-- A client price for a config model or a route, by its name. -/
structure NamedPrice where
  name : String
  price : ClientPrice
  deriving DecidableEq

/-- `billing.prices`: what the client is charged. The most specific entry wins: the request's route,
else the served config model, else `markupPercent` over the provider cost converted to the unit
(`usd`, `credits`), else the count itself (`tokens`, `requests`). -/
structure PriceBook where
  markupPercent : Ratio
  models : List NamedPrice
  routes : List NamedPrice
  deriving DecidableEq

/-- The `billing` section of the tenant's config document. The glue may give only the records this
request needs (the user, its plan, its account, its key). `defaultPlan`: the plan of a user id with
no record (none: such a user is refused). -/
structure Billing where
  unit : BillingUnit
  plans : List PlanCfg
  accounts : List AccountCfg
  users : List UserCfg
  keys : List UserKeyCfg
  defaultPlan : Option String
  prices : PriceBook
  costs : List ModelCost
  deriving DecidableEq

/-- What is wrong with a billing section. -/
inductive BillingProblem where
  | duplicateName (name : String)
  | unknownPlan (name : String)
  | unknownAccount (id : String)
  | unknownUser (id : String)
  | unknownRoute (name : String)
  | unknownModel (name : String)
  /-- A budget guard in a route names a limit no plan, user or account defines. -/
  | unknownLimit (name : String)
  | zeroDenominator
  /-- A rolling window of 0 hours or 0 days. -/
  | zeroWindow
  /-- `credits` worth 0 USD. -/
  | zeroRate
  deriving DecidableEq

/-- An invalid billing section is rejected whole: the first problem in document order and its path
(`billing.plans.free.limits[0].window`, ...). -/
structure BillingError where
  path : String
  problem : BillingProblem
  deriving DecidableEq

/-- Who the end user is: a user id (the OpenAI `user` field or a header), or a per-user virtual
key. -/
inductive UserRef where
  | id (user : String)
  | key (key : String)
  deriving DecidableEq

/-- A counter the glue keeps: the amount spent (in the unit) in the window starting at `start` of
the limit `limit` of the user or of its account. A counter of another window than the current one is
not counted (the window has reset). -/
structure WindowSpend where
  scope : Scope
  limit : String
  start : Nat
  spent : Ratio
  deriving DecidableEq

/-- The billing side of one admission: the billing section, the end user, its counters, the prepaid
balance (of the account when the user has one, else of the user; none: 0), and the user's requests
and tokens in the last 60 s. The time is the route query's `now`. -/
structure BillingQuery where
  billing : Billing
  user : UserRef
  counters : List WindowSpend
  balance : Option Amount
  requests : Nat
  tokens : Nat
  deriving DecidableEq

/-- One limit as admission saw it: whose (scope and owner id), its name and window, the current
window's start and reset (Unix seconds), the amount spent, the limit and the overdraft margin. -/
structure WindowStatus where
  scope : Scope
  owner : String
  limit : String
  window : WindowKind
  start : Nat
  resetsAt : Nat
  spent : Ratio
  amount : Ratio
  overdraft : Ratio
  deriving DecidableEq

/-- Why a request is refused before it is sent, with its status:
- `unknownKey` 401; `unknownUser`, `frozen`, `routeNotInPlan`, `routeNotInKey` 403;
- `rpmReached`, `tpmReached` 429, with the limit and when it frees (now + 60);
- `limitReached` 402: whose limit, its name and window, spent, amount, overdraft, and when its
  window resets;
- `balanceExhausted` 402: whose balance, its value and the overdraft; a balance has no reset. -/
inductive BillingRefusal where
  | unknownKey (key : String)
  | unknownUser (user : String)
  | frozen (scope : Scope) (owner : String)
  | routeNotInPlan (route : String) (plan : String)
  | routeNotInKey (route : String)
  | rpmReached (limit : Nat) (resetsAt : Nat)
  | tpmReached (limit : Nat) (resetsAt : Nat)
  | limitReached (w : WindowStatus)
  | balanceExhausted (scope : Scope) (owner : String) (balance : Amount) (overdraft : Ratio)
  deriving DecidableEq

/-- Server-side tool calls of one tool. -/
structure ToolCount where
  tool : String
  calls : Nat
  deriving DecidableEq

/-- What is metered of one answer: the token counts as `usage` decodes them, the images generated,
the seconds of audio, the server-side tool calls by tool (each tool once, in order of first
appearance; tools with no call absent). A quantity the module's response does not report is 0. -/
structure Metered where
  tokens : UsageRecord
  images : Nat
  audioSeconds : Ratio
  toolCalls : List ToolCount
  deriving DecidableEq

/-- Where the client price came from: the route's entry, the model's entry, the markup over cost,
or the count (unit tokens or requests with no entry). -/
inductive PriceSource where
  | route (name : String)
  | model (name : String)
  | markup (percent : Ratio)
  | count
  deriving DecidableEq

/-- A window a charge counts in: whose, which limit, its start and reset (Unix seconds). -/
structure WindowRef where
  scope : Scope
  owner : String
  limit : String
  start : Nat
  resetsAt : Nat
  deriving DecidableEq

/-- Which side of a charge's token counts was estimated because the provider reported no valid count
for it: `input` (input tokens from the request's text; cache reads and writes 0), `output` (output
tokens from the content bytes forwarded, capped by the request's output limit; reasoning 0). Both
false: every count is the provider's. -/
structure Estimated where
  input : Bool
  output : Bool
  deriving DecidableEq

/-- One charge to record: the request id, the user, its plan and account, the route asked for, the
deployment and config model that answered, what was metered, the provider cost in USD (lowest terms;
its token tier), the client charge in the unit (lowest terms; the unit; where its price came from;
the client price's token tier), the windows it counts in (current windows of every limit of the user
and of its account, at the request's time), whose prepaid balance it decreases (none: not prepaid),
the glue's labels unchanged, and which counts were estimated. -/
structure ChargeRecord where
  requestId : String
  user : String
  plan : String
  account : Option String
  route : String
  deployment : String
  model : String
  metered : Metered
  cost : Ratio
  costTier : Option Nat
  charge : Ratio
  unit : BillingUnit
  source : PriceSource
  chargeTier : Option Nat
  windows : List WindowRef
  balance : Option (Scope × String)
  labels : List (String × String)
  estimated : Estimated
  deriving DecidableEq

/-- What a charge is asked of: the user, the route the client asked for, the deployment that
answered, what it answered (a body, or the whole stream the glue fed), the request's id and time
(Unix seconds, the admission's), and the glue's labels (team, project, feature, ...). -/
structure ChargeQuery where
  user : UserRef
  route : String
  deployment : String
  response : NativeResponse
  requestId : String
  time : Nat
  labels : List (String × String)
  deriving DecidableEq

/-- Why no charge is known. -/
inductive ChargeError where
  | usage (e : UsageError)
  | unknownUser (user : String)
  | unknownKey (key : String)
  deriving DecidableEq

/-- Which way a conversion goes: an amount in USD to the unit, or in the unit to USD. -/
inductive Direction where
  | toUnit
  | toUsd
  deriving DecidableEq

/-! ## Ledger state

The billing state rules as pure steps "state + event -> new state + actions". The ledger state is
five sets of rows, each keyed as its database table is: ledger records by request id, counters by
(scope, owner, limit, window start), balances by owner, applied balance operations by op id, webhook
marks by (kind, scope, owner, limit, window start). The glue loads the rows an event touches (the
slice) inside one database transaction, gives them to `ledgerStep` with the event, writes the rows
the core lists and performs the actions it lists.
-/

/-- One ledger row: the charge record as `charge` returned it and the request's time (Unix seconds,
the charge query's `time`). Keyed by `record.requestId`. -/
structure LedgerRecord where
  record : ChargeRecord
  time : Nat
  deriving DecidableEq

/-- One counter row: the window (its key is scope, owner, limit and start; `resetsAt` is stored
with it) and the amount spent in it, in the unit. A window with no row has spent 0. -/
structure Counter where
  window : WindowRef
  spent : Ratio
  deriving DecidableEq

/-- One balance row: whose prepaid balance (scope and owner id, as `ChargeRecord.balance` names
it) and its value, in the unit; an overdraft makes it negative. An owner with no row has 0. -/
structure BalanceRow where
  owner : Scope × String
  amount : Amount
  deriving DecidableEq

/-- One balance operation, a top-up (positive) or an adjustment (either sign), in the unit: its
id (unique, the idempotency key), whose balance, and the amount added. -/
structure BalanceOp where
  opId : String
  owner : Scope × String
  amount : Amount
  deriving DecidableEq

/-- Which limit webhook a mark stands for: `limit.warning` (80% of the limit) or `limit.reached`. -/
inductive MarkKind where
  | warning
  | reached
  deriving DecidableEq

/-- One webhook mark: the limit webhook of this kind was sent for this window. -/
structure Mark where
  kind : MarkKind
  scope : Scope
  owner : String
  limit : String
  start : Nat
  deriving DecidableEq

/-- The ledger state, or a slice of it: the rows of each table (in a slice, those the event
touches). Rows of one table have distinct keys in any state the steps reach. -/
structure Ledger where
  records : List LedgerRecord
  counters : List Counter
  balances : List BalanceRow
  ops : List BalanceOp
  marks : List Mark
  deriving DecidableEq

/-- What happens to the ledger.
- `charged`: a charge record as `charge` returned it, and the request's time;
- `balanceOp`: a top-up or an adjustment of a prepaid balance;
- `refused`: admission refused a request: the request id, the user as the glue knows it (its id, or
  the key or id as given when no user was found), the route asked for, and the refusal. -/
inductive LedgerEvent where
  | charged (record : ChargeRecord) (time : Nat)
  | balanceOp (op : BalanceOp)
  | refused (requestId : String) (user : String) (route : String) (refusal : BillingRefusal)
  deriving DecidableEq

/-- The `webhooks` settings the ledger rules read: the balance threshold under which `balance.low`
is sent (none: never), and whether `usage.recorded` is sent for each new charge. -/
structure LedgerCfg where
  balanceLow : Option Ratio
  usageRecorded : Bool
  deriving DecidableEq

/-- A row to write, as an explicit statement: an insert of a new keyed row, or an upsert that sets
a row to the value given (the value after the event, not an increment). -/
inductive LedgerWrite where
  | insertRecord (r : LedgerRecord)
  | upsertCounter (c : Counter)
  | upsertBalance (b : BalanceRow)
  | insertOp (op : BalanceOp)
  | insertMark (m : Mark)
  deriving DecidableEq

/-- A window as the client and the usage endpoint see it: its status (whose, which limit, its kind,
start and reset, the amount spent, the limit's amount and overdraft margin) and what remains of it,
`amount + overdraft - spent` (negative once overdrawn). -/
structure WindowUse where
  status : WindowStatus
  remaining : Amount
  deriving DecidableEq

/-- A webhook to send, its event type and data (the glue adds the delivery id, the time and the
signature, and renders the data as JSON, docs/SPEC.md).
- `limitWarning`, `limitReached`: the charge's request id and user, the window, spent after the
  charge, the limit's amount, the unit;
- `balanceLow`: the charge's or operation's id, whose balance, its value after the event, the
  threshold, the unit;
- `requestRefused`: the request id, user and route, the HTTP status of the refusal, the refusal
  (which names the limit and its reset when there is one);
- `usageRecorded`: the new ledger row. -/
inductive Webhook where
  | limitWarning (requestId : String) (user : String) (window : WindowRef) (spent : Ratio)
      (amount : Ratio) (unit : BillingUnit)
  | limitReached (requestId : String) (user : String) (window : WindowRef) (spent : Ratio)
      (amount : Ratio) (unit : BillingUnit)
  | balanceLow (id : String) (owner : Scope × String) (balance : Amount) (threshold : Ratio)
      (unit : BillingUnit)
  | requestRefused (requestId : String) (user : String) (route : String) (status : Nat)
      (refusal : BillingRefusal)
  | usageRecorded (r : LedgerRecord)
  deriving DecidableEq

/-- The response headers of a charged request, as exact values (the glue renders them as
`X-Provant-Cost`, `-Charge`, `-Charge-Unit`, `-Charged: false` when the request id was already in
the ledger, `-Limit-Remaining` / `-Limit-Reset` / `-Limit-Name` (`scope:limit`) of the tightest
window, `-Balance-Remaining` for a prepaid record, `-Deployment`, `-User`). `tightest`: a window of
the record with the least remaining after the event (none: the record has no window). -/
structure ChargeHeaders where
  cost : Ratio
  charge : Ratio
  unit : BillingUnit
  charged : Bool
  tightest : Option WindowUse
  balance : Option Amount
  deployment : String
  user : String
  deriving DecidableEq

/-- Why an event is not stepped: an empty request id or op id (`field` names it), or a ratio or
amount with denominator 0 (`path` names it: `event.record.charge`, `slice.counters[2].spent`). -/
inductive LedgerError where
  | emptyId (field : String)
  | zeroDenominator (path : String)
  deriving DecidableEq

/-! ## Checked handle and report

(A) The config and the billing section are checked once, by `load`, into a handle: the checked
documents and what every call would otherwise recompute from them (the desugared route basis, and
each table of the config and of the billing section sorted by its key). The glue keeps the handle
(a registry in the library: `load` answers an id, `unload` forgets it) and gives it back with each
call; a command through a handle reads the config and the billing section from it and checks
nothing again. (B) `report` sums ledger rows by a grouping over a period, exactly.
-/

/-- A table of a checked document indexed by its key: each row with its key, in ascending order of
the key (`String`'s `<`), every key once (the check refuses a duplicate name). -/
structure Table (α : Type) where
  rows : Array (String × α)
  deriving DecidableEq

/-- What `load` answers for a config and a billing section that pass their checks: both as given,
the config with every route strategy desugared into the basis (`leaf`, `ref`, `guard`, `first`,
`weighted`), and the tables:
- `providers`, `models`, `routes` (of the basis), `keys` (client keys): by name;
- `deployments`: by deployment id (`provider/name`); `modelDeployments`: by config model, its
  deployments in config order;
- of the billing section (empty with no billing): `plans` by name, `accounts`, `users` by id,
  `userKeys` by key, `costs` by model, `modelPrices` and `routePrices` by name.
A handle is only ever made by `load`; the glue never builds one. -/
structure Handle where
  config : Config
  billing : Option Billing
  basis : Config
  providers : Table ProviderCfg
  models : Table ModelCfg
  deployments : Table DeploymentCfg
  modelDeployments : Table (List DeploymentCfg)
  routes : Table RouteCfg
  keys : Table KeyCfg
  plans : Table PlanCfg
  accounts : Table AccountCfg
  users : Table UserCfg
  userKeys : Table UserKeyCfg
  costs : Table ModelCost
  modelPrices : Table ClientPrice
  routePrices : Table ClientPrice
  deriving DecidableEq

/-- A routing question asked through a handle: `RouteQuery` without its config, which is the
handle's. -/
structure RouteAsk where
  secret : String
  key : String
  request : Json
  attempts : List Attempt
  health : List HealthEntry
  meter : KeyMeter
  now : Nat
  random : Nat
  classifier : Option String
  deriving DecidableEq

/-- The billing side of an admission asked through a handle: `BillingQuery` without its billing
section, which is the handle's. -/
structure BillingAsk where
  user : UserRef
  counters : List WindowSpend
  balance : Option Amount
  requests : Nat
  tokens : Nat
  deriving DecidableEq

/-- What rows a report groups by. Each is read from the ledger row alone:
- `user`, `plan`, `route`, `deployment`, `model`: the record's field;
- `account`: the record's account (none: the user has no account);
- `day`: the UTC calendar day of the row's time, written `YYYY-MM-DD`;
- `label k`: the value of the first label named `k` (none: the row has no such label). -/
inductive Grouping where
  | user
  | account
  | plan
  | model
  | route
  | deployment
  | day
  | label (key : String)
  deriving DecidableEq

/-- The charges of a set of rows in one unit: the unit (a credits rate in lowest terms) and the
exact sum of the charges of the rows in that unit, in lowest terms. -/
structure UnitCharge where
  unit : BillingUnit
  charge : Ratio
  deriving DecidableEq

/-- The sums of a set of rows: how many rows (requests), the token counts summed field by field,
the provider cost in USD summed exactly (lowest terms), and the client charge summed per unit (one
entry per unit present: `usd`, then `credits` by ascending rate, then `tokens`, then `requests`;
no entry for a unit no row has). -/
structure ReportSums where
  requests : Nat
  tokens : UsageRecord
  cost : Ratio
  charges : List UnitCharge
  deriving DecidableEq

/-- One group of a report: its key (none: the rows lacking the grouped field, an account or a
label) and its sums. -/
structure ReportGroup where
  key : Option String
  sums : ReportSums
  deriving DecidableEq

/-- A report answer given back as data: the `groups` and the `total` of a `reported` answer, exactly
as `report` (or `reportMerge`) printed them. -/
structure ReportPart where
  groups : List ReportGroup
  total : ReportSums
  deriving DecidableEq

/-! ## Embeddings, Responses, meter values

(1) An embeddings request (an OpenAI embeddings body) is routed and admitted with the same route
query as a chat request, translated for a deployment whose model has the capability `embeddings`,
and charged from the provider's answer (input tokens only). (2) A client's Responses request is
read into the core's chat request, a chat answer is written as a Responses answer, and a stream may
be written as Responses events. (3) An exact amount becomes a whole meter value and a carried
remainder.
-/

/-- The wire family a deployment's provider module speaks, as `dialectOf` answers it:
chat.completions (every `Module.chat` dialect, and Mistral), OpenAI Responses, Anthropic Messages
(every host), Gemini generateContent, Gemini Interactions, Bedrock Converse, Cohere, Ollama. -/
inductive Dialect where
  | chat
  | responses
  | anthropic
  | gemini
  | interactions
  | converse
  | cohere
  | ollama
  deriving DecidableEq

/-- How a meter value is made whole: `floor` (the value is the largest whole number not above the
amount plus the carry; the carry left is in `[0, 1)`). -/
inductive Rounding where
  | floor
  deriving DecidableEq

/-! ## Stream reports and estimated charges

A stream session reports, whenever it is asked, the usage it has read and the content bytes it has
forwarded (`streamReport`). `chargeAnswer` charges such a report, or an answer the glue got whole,
so the raw stream is never kept for the charge. A side of the token counts the provider did not
report validly is estimated from the request's text or from the content forwarded, priced as a
reported count is, and the charge names the side it estimated. `charge`, which reads a raw answer,
estimates nothing.
-/

/-- The input side of a usage the provider reported, in `UsageRecord`'s disjoint meaning: the input
tokens beyond the cache, the cache reads, the cache writes. -/
structure InputTokens where
  input : Nat
  cacheRead : Nat
  cacheWrite : Nat
  deriving DecidableEq

/-- The output side of a usage the provider reported, in `UsageRecord`'s disjoint meaning: the
output tokens beyond reasoning, the reasoning tokens. -/
structure OutputTokens where
  output : Nat
  reasoning : Nat
  deriving DecidableEq

/-- The usage a stream has read, each side as the provider reported it and `usage` reads it (none:
not reported, or not as valid counts). Complete: both sides; partial: one side (the input only,
for example from the start event of a stream cut before its end); none: neither. -/
structure UsageRead where
  input : Option InputTokens
  output : Option OutputTokens
  deriving DecidableEq

/-- What a stream session reports: the usage it has read; the images generated and the
server-side tool calls by tool, as `charge` counts them in the body the stream adds up to; the
content bytes the client stream has shown (`StreamState.forwarded`); how the stream stands. -/
structure StreamReport where
  usage : UsageRead
  images : Nat
  toolCalls : List ToolCount
  forwarded : Nat
  phase : StreamPhase
  deriving DecidableEq

/-- What a deployment answered, for `chargeAnswer`: a stream session's report, or the provider's
answer as the glue got it whole (a body; a whole stream, read as a session that is fed all of it
and ends clean; an HTTP error; no answer). -/
inductive Answered where
  | stream (report : StreamReport)
  | whole (response : NativeResponse)
  deriving DecidableEq

/-- What `chargeAnswer` is asked of: what `ChargeQuery` holds, with the client's request as the core
read it (a chat request; for a Responses client the one `responsesRead` gave; an embeddings request)
for the request's text and output limit, and the answer as `Answered` in place of the raw response. -/
structure AnswerQuery where
  user : UserRef
  route : String
  deployment : String
  request : Json
  answer : Answered
  requestId : String
  time : Nat
  labels : List (String × String)
  deriving DecidableEq

/-- What the outside gives: one command.
- `encode`, `decode`, `decodeStream`, `mapError`: the neutral operations. `decode` and
  `decodeStream` carry the conversation the request was encoded from, since a seal is tagged with
  the prefix it was issued after.
- `chat`: a client chat.completions request (JSON) for a profile.
- `reply`: the same client request, the reply stamp, and what the provider answered.
- `chatRouted`, `replyRouted`: `chat` and `reply` of a routed request: the request read without its
  `"provider"` member (the overrides, the router's) and without `"route"` inside `"provant"`;
  `replyRouted` puts `state` as `"route"` into the `"provant"` member of the assistant message (in a
  stream, of the final piece). Nothing else differs from `chat` / `reply`.
- `route`: one routing decision.
- `usage`: the usage and cost of what a deployment answered.
- `explain`: every path of a route, and the properties checked over them.
- `streamStart`: a client request answered by a stream (`route`: the signed route state of a routed
  request, read as `chatRouted` reads it); `streamFeed`: the state and the bytes that arrived,
  exactly as sent and cut anywhere; `streamFinish`: the state and how the transport ended.
- Billing. `admit`: one routing decision for an end user: the route query and the billing query (the
  time is the route query's `now`). `charge`: the charge record of what a deployment answered to an
  end user's request. `convert`: an amount from USD to the unit or back. `windowOf`: the window of a
  kind, laid from an anchor (Unix seconds), that a moment is in.
- Ledger. `ledgerStep`: one ledger event applied to the slice of the ledger state it touches (the
  rows the glue loaded: the record of the request id or the op of the op id if present, the counters
  of the record's windows, the owner's balance, the marks of those windows), with the config, the
  billing section and the webhook settings. `usageView`: the windows of an end user and of its
  account at `now`, from the counters and the prepaid balance the glue loaded.
- Handle and report. `load`: the config and the billing section (none: the tenant has none) checked
  once into a handle. `routeH`, `admitH`, `chargeH`, `ledgerStepH`, `usageViewH`, `chatRoutedH`,
  `replyRoutedH`, `usageH`, `explainH`: `route`, `admit`, `charge`, `ledgerStep`, `usageView`,
  `chatRouted`, `replyRouted`, `usage`, `explain` with the config and the billing section read from
  a handle `load` gave. `report`: the ledger rows the glue read, the period `[start, stop)` (Unix
  seconds, of the rows' `time`) and the grouping.
- Merge. `reportMerge`: report answers (of one grouping, as the glue got them from `report` or
  `reportMerge` over disjoint chunks of rows), in any order, to add into one.
- Embeddings, Responses, meter values:
  - `embeddingsRouted`: a client's OpenAI embeddings request (`model`, `input` as a string, strings,
    a token array or token arrays, `dimensions`, `encoding_format`, `user`) translated for a
    deployment of the config (`embeddingsRoutedH`: of a handle's config);
  - `routeEmbeddings`, `admitEmbeddings` (and `routeEmbeddingsH`, `admitEmbeddingsH`): `route`,
    `admit` (and `routeH`, `admitH`) of a route query whose `request` is an embeddings request;
  - `responsesRead`: a client's Responses request, to read into the core's chat request;
  - `responsesReply`: the client reply `replyRouted` (or `reply`) answered, to write as a Responses
    answer;
  - `streamStartAs`: `streamStart` with the client's wire; `streamStartAs .chat` is `streamStart`;
  - `dialectOf` (`dialectOfH`): the wire family of a deployment of the config (of a handle's);
  - `meterValue`: an amount in USD, the meter's unit, the carry of the same customer and meter so
    far, and the rounding.
- Stream reports and estimated charges:
  - `streamReport`: the state a stream step showed, at any point of the stream, to report what it
    has read and forwarded;
  - `chargeAnswer` (`chargeAnswerH`: with a handle's config and billing section): `charge` of an
    answer given as a stream report or as the provider's whole answer, with the client's request;
    a token count not validly reported is estimated. -/
inductive Input where
  | encode (profile : Profile) (conversation : Conversation) (settings : Settings)
  | decode (profile : Profile) (conversation : Conversation) (response : Json)
  | decodeStream (profile : Profile) (conversation : Conversation) (stream : StreamInput)
  | mapError (profile : Profile) (error : NativeError)
  | chat (profile : Profile) (request : Json)
  | reply (profile : Profile) (request : Json) (stamp : ReplyMeta) (response : NativeResponse)
  | chatRouted (profile : Profile) (request : Json)
  | replyRouted (profile : Profile) (request : Json) (stamp : ReplyMeta) (response : NativeResponse)
      (state : String)
  | route (q : RouteQuery)
  | usage (config : Config) (deployment : String) (response : NativeResponse)
  | explain (config : Config) (route : String) (properties : List Property)
  | streamStart (profile : Profile) (request : Json) (stamp : ReplyMeta) (route : Option String)
  | streamFeed (state : StreamState) (bytes : ByteArray)
  | streamFinish (state : StreamState) (outcome : StreamEnd)
  | admit (q : RouteQuery) (b : BillingQuery)
  | charge (config : Config) (billing : Billing) (q : ChargeQuery)
  | convert (unit : BillingUnit) (amount : Ratio) (direction : Direction)
  | windowOf (kind : WindowKind) (anchor : Nat) (now : Nat)
  | ledgerStep (config : Config) (billing : Billing) (settings : LedgerCfg) (slice : Ledger)
      (event : LedgerEvent)
  | usageView (config : Config) (billing : Billing) (user : UserRef) (counters : List Counter)
      (balance : Option Amount) (now : Nat)
  | load (config : Config) (billing : Option Billing)
  | routeH (h : Handle) (q : RouteAsk)
  | admitH (h : Handle) (q : RouteAsk) (b : BillingAsk)
  | chargeH (h : Handle) (q : ChargeQuery)
  | ledgerStepH (h : Handle) (settings : LedgerCfg) (slice : Ledger) (event : LedgerEvent)
  | usageViewH (h : Handle) (user : UserRef) (counters : List Counter) (balance : Option Amount)
      (now : Nat)
  | chatRoutedH (h : Handle) (profile : Profile) (request : Json)
  | replyRoutedH (h : Handle) (profile : Profile) (request : Json) (stamp : ReplyMeta)
      (response : NativeResponse) (state : String)
  | usageH (h : Handle) (deployment : String) (response : NativeResponse)
  | explainH (h : Handle) (route : String) (properties : List Property)
  | report (rows : List LedgerRecord) (start : Nat) (stop : Nat) (grouping : Grouping)
  | reportMerge (parts : List ReportPart)
  | embeddingsRouted (config : Config) (deployment : String) (request : Json)
  | embeddingsRoutedH (h : Handle) (deployment : String) (request : Json)
  | routeEmbeddings (q : RouteQuery)
  | admitEmbeddings (q : RouteQuery) (b : BillingQuery)
  | routeEmbeddingsH (h : Handle) (q : RouteAsk)
  | admitEmbeddingsH (h : Handle) (q : RouteAsk) (b : BillingAsk)
  | responsesRead (request : Json)
  | responsesReply (answer : HttpReply)
  | streamStartAs (wire : ClientWire) (profile : Profile) (request : Json) (stamp : ReplyMeta)
      (route : Option String)
  | dialectOf (config : Config) (deployment : String)
  | dialectOfH (h : Handle) (deployment : String)
  | meterValue (amount : Ratio) (unit : BillingUnit) (carry : Ratio) (rounding : Rounding)
  | streamReport (state : StreamState)
  | chargeAnswer (config : Config) (billing : Billing) (q : AnswerQuery)
  | chargeAnswerH (h : Handle) (q : AnswerQuery)
  deriving DecidableEq

/-- What the outside sees.
- `request`: the native request to send (encode, chat).
- `turn`: the assistant turn to append, why the model stopped, the usage (decode, decodeStream).
- `refused`: the provider refused; nothing is appended. Our class and, unless hidden, the
  provider's own reason code verbatim.
- `error`: a neutral error (encode, decode, decodeStream, mapError).
- `client`: the whole HTTP reply to the client (chat when it fails, reply).
- `clientStream`: the client's SSE stream, one piece per arrived chunk or frame, then one final
  piece (reply to a native stream).
- `invalidConfig`: the config of `route`, `usage` or `explain` fails its check: the first error.
- `routed`: the router's decision.
- `usage`: the neutral usage record, its cost in USD (lowest terms) and the price tier applied
  (an index into the model's tiers; none: the base price).
- `usageError`: why no usage is known.
- `noSuchRoute`: `explain` of a route the config does not have.
- `explained`: every path of the route, in enumeration order, and each property's verdict.
- `streamed`: a stream step: the state it moves to, the client SSE pieces to send now in order
  (each forwarded verbatim), and `fallback`: the mapped provider error when the stream failed before
  any piece was sent, so the router may try another deployment instead of forwarding the pieces
  (which then hold that error's event and `[DONE]`). A request that cannot be streamed (malformed,
  or a module whose docs define no streaming: `unsupported_feature`) is `client` with its error
  reply at `streamStart`.
- Billing:
  - `invalidBilling`: the billing section of `admit` or `charge` fails its check: the first error
    (the config itself is checked first and fails as `invalidConfig`);
  - `admitted`: the end user (its id), the router's decision (as `routed` shows it: a send, a
    retry, a next, or the router's own failure) and every limit of the user and of its account as
    admission saw it;
  - `billingRefused`: the request is not sent: why, and the client's HTTP reply (its status as the
    refusal says, an OpenAI-shaped error body naming the limit and its reset);
  - `charged`: the charge record; `chargeError`: why no charge is known;
  - `converted`: the amount converted, exact; `notConvertible`: the unit has no USD value (tokens,
    requests) or a credit worth 0 USD;
  - `window`: the start of the window the moment is in and the moment it resets (the next window's
    start), Unix seconds; `noWindow`: a rolling window of length 0.
- Ledger (the config and the billing section are checked first, as for `charge`):
  - `ledgerStepped`: the slice after the event (every row of the slice, changed or not), the rows to
    write in order, the webhooks to send in order, and for a `charged` event the response headers;
  - `ledgerError`: the event or the slice is malformed;
  - `usageViewed`: the end user (its id), each window of its limits and of its account's at `now`
    (as `admitted` lists them, with what remains), the tightest one (least remaining, then earliest
    reset, then first listed; none: no window), and the prepaid balance (none: the plan is not
    prepaid);
  - `unknownBillingUser`: `usageView` of a user or key the billing section does not know.
- Handle and report:
  - `loaded`: the handle of a config and billing section that pass their checks (otherwise `load`
    answers the check's error: `invalidConfig`, then `invalidBilling`);
  - through a handle `load` gave, every command answers exactly what its plain command answers with
    the handle's config and billing section; `noBilling`: a billing command (`admitH`, `chargeH`,
    `ledgerStepH`, `usageViewH`) through a handle loaded with no billing section;
  - `reported`: one group per key present among the rows with `start ≤ time < stop`, in ascending
    order of the key (none first), each with the sums of its rows, and the sums of all those rows;
    or `ledgerError (.zeroDenominator path)` for a row with a cost, a charge or a credits rate of
    denominator 0 (`rows[3].record.cost`), the first in row order.
- Merge: `reportMerge parts` answers `reported groups total`: one group per key present in any group
  of any part, in ascending order of the key (none first); each group's requests, five token counts,
  cost (USD, exact, lowest terms) and charges (exact, lowest terms, per unit, units ordered and
  never mixed as `report` orders them) the sums of that key's groups over all parts; the total the
  sum of the parts' totals. No part: no group and the zero total. Or
  `ledgerError (.zeroDenominator path)` for the first cost, charge or credits rate of denominator 0,
  parts in order, in each its groups in order then its total, in each sums the cost then each charge
  entry's charge then its rate (`parts[1].groups[0].sums.charges[2].unit`, `parts[0].total.cost`).
- Embeddings, Responses, meter values (a config or handle is checked first, as for `chatRouted`; a
  config that fails is `invalidConfig`):
  - `embeddingsRouted`: `request` with the native embeddings request (path, headers, body; the
    client's `input`, `dimensions` and `encoding_format` kept byte for byte, `model` the
    deployment's name), or `error` with status 400: the request is not an embeddings request
    (`invalid_request_error`, its param), the deployment's model lacks `embeddings`, or the target
    refuses a field (`unsupported_feature`, its param); `unknownDeployment` for an id the config
    does not have;
  - `routeEmbeddings`, `admitEmbeddings`: as `route` and `admit` answer (`routed`, `admitted`,
    `billingRefused`, ...); the only needed capability is `embeddings`;
  - `responsesRead`: `chatRequest` with the client chat.completions request read from it, or `error`
    with status 400 naming the field chat cannot carry (`previous_response_id`, a built-in tool, an
    input item of another type, ...) or the malformed one (`invalid_request_error`), as its param;
  - `responsesReply`: `client` with the Responses answer (status 200, the reply's output text,
    tool calls and usage), or the client error reply unchanged (an error reply of chat.completions
    is already the OpenAI error shape the Responses API uses);
  - `streamStartAs`, then `streamFeed` / `streamFinish` of its state: as `streamStart`, its pieces
    the events of the state's wire;
  - `dialectOf`: `dialect`, or `unknownDeployment`;
  - `meterValue`: `meterValue value carry` with `value + carry = convert amount unit + carry_in`
    exactly (carry in lowest terms, `0 ≤ carry < 1`); `notConvertible` when the unit has no USD
    value (tokens, requests, credits worth 0 USD); `ledgerError (.zeroDenominator path)` for an
    amount or carry of denominator 0 (`amount`, then `carry`).
- Values that are not valid:
  - `usage`, `usageH`: `usageError (.invalid path)`, and `charge`, `chargeH`:
    `chargeError (.usage (.invalid path))`, when a documented token count of the answer is present
    and not a whole number below 2^53 (`usage_invalid`);
  - `convert` of an amount of denominator 0: `ledgerError (.zeroDenominator "amount")`, as
    `meterValue` answers it;
  - a `Json.numLit` is passed on as its text wherever the JSON it is in is passed on, and is not a
    number wherever a number's value is read: that place answers as it answers any value that is
    not a number of the kind it needs (a client request's member that must be one: a 400 `error`
    naming it; a usage count: `invalid`).
- Stream reports, estimated charges, the members of a client request:
  - `streamReport`: `streamReported` with the stream's report;
  - `chargeAnswer`, `chargeAnswerH`: as `charge` and `chargeH` answer (`charged`, `chargeError`,
    `invalidConfig`, `invalidBilling`, ...), the record naming the estimated sides; a stream that
    failed before it showed anything, an HTTP error and no answer are `chargeError (.usage
    .noAnswer)`, and a token count that is missing, invalid or inconsistent is estimated instead
    of refused;
  - every `charged` record carries `estimated` (both sides false where nothing is estimated, which
    is every record `charge` and `chargeH` give);
  - a client request's member is carried to the target or refused: `error` (or `client` with it)
    of class `unsupported_feature`, status 400, rule `unsupported_for_target`, the member as its
    param;
  - client usage has OpenAI's meaning (`Usage`); the reply's id and time are the stamp the glue
    gives (`ReplyMeta`). -/
inductive Obs where
  | request (req : NativeRequest)
  | turn (turn : Turn) (stop : StopReason) (usage : Usage)
  | refused (reason : RefusalReason) (providerCode : Option String)
  | error (e : NeutralError)
  | client (reply : HttpReply)
  | clientStream (pieces : List String)
  | invalidConfig (e : ConfigError)
  | routed (d : Decision)
  | usage (u : UsageRecord) (cost : Ratio) (tier : Option Nat)
  | usageError (e : UsageError)
  | noSuchRoute (route : String)
  | explained (paths : List Path) (checks : List Check)
  | streamed (state : StreamState) (pieces : List String) (fallback : Option NeutralError)
  | invalidBilling (e : BillingError)
  | admitted (user : String) (d : Decision) (windows : List WindowStatus)
  | billingRefused (r : BillingRefusal) (reply : HttpReply)
  | charged (r : ChargeRecord)
  | chargeError (e : ChargeError)
  | converted (amount : Ratio)
  | notConvertible (unit : BillingUnit)
  | window (start : Nat) (resetsAt : Nat)
  | noWindow
  | ledgerStepped (slice : Ledger) (writes : List LedgerWrite) (webhooks : List Webhook)
      (headers : Option ChargeHeaders)
  | ledgerError (e : LedgerError)
  | usageViewed (user : String) (windows : List WindowUse) (tightest : Option WindowUse)
      (balance : Option Amount)
  | unknownBillingUser (user : UserRef)
  | loaded (h : Handle)
  | noBilling
  | reported (groups : List ReportGroup) (total : ReportSums)
  | chatRequest (chat : Json)
  | dialect (d : Dialect)
  | unknownDeployment (id : String)
  | meterValue (value : Nat) (carry : Ratio)
  | streamReported (report : StreamReport)
  deriving DecidableEq

end Spec
