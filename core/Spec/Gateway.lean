import Spec.Anthropic
import Spec.Gemini
import Spec.Responses
import Spec.Converse
import Spec.Interactions
import Spec.Chat
import Spec.Cohere
import Spec.Ollama
/-
The neutral operations, the same for every module: encode, decode, decodeStream, mapError.
Everything a module does is reached through its `Wire`; the checks before it, the seal rule, the id
rewriting, the context limit and the shape of every error are here, once.
-/
namespace Spec

/-- The module of each profile. Adding a module is one line here. -/
def wire : Module → Wire
  | .anthropic _ => Anthropic.wire
  | .gemini _ => Gemini.wire
  | .geminiInteractions => Interactions.wire
  | .responses _ => Responses.wire
  | .bedrockConverse => Converse.wire
  | .chat _ _ => Chat.wire
  | .cohere => Cohere.wire
  | .mistral => Chat.mistralWire
  | .ollama => Ollama.wire

/-- The tool choice can be honoured: `required` needs a tool, `named` a tool of that name. -/
def choiceOk (tools : List Tool) : ToolChoice → Bool
  | .auto | .none => true
  | .required => !tools.isEmpty
  | .named n => tools.any (·.name == n)

/-- The profile's native name for an effort; none if the model has no such level. A model without
levels takes effort `none` under the empty name. For an empty name nothing about reasoning is
sent, and the provider's own default applies. -/
def level (p : Profile) (e : Effort) : Option String :=
  if p.efforts.isEmpty && e == .none then some "" else (p.efforts.find? (·.1 == e)).map (·.2)

def Effort.name : Effort → String
  | .none => "none" | .minimal => "minimal" | .low => "low" | .medium => "medium"
  | .high => "high" | .xhigh => "xhigh" | .max => "max"

/-- Where a rejection points, as a path into the neutral command. -/
def Loc.path : Loc → String
  | .setting n => n
  | .system j => "system[" ++ toString j ++ "]"
  | .tool j => "tools[" ++ toString j ++ "]"
  | .turn k => "turns[" ++ toString k ++ "]"
  | .part k j => "turns[" ++ toString k ++ "].parts[" ++ toString j ++ "]"

/-- A rejection as the gateway's error: its class's status, the rule, where. -/
def rejectError (p : Profile) (path : Loc → String) (r : Reject) : NeutralError :=
  gatewayError p r.cls r.cls.status r.rule (r.loc.map path) none

/-- The size a request is measured by against the context limit: the UTF-8 bytes of its body,
written compactly. -/
def requestSize (req : NativeRequest) : Nat := ((Json.text req.body).flatMap String.utf8EncodeChar).length

theorem utf8ByteSize_ofList (l : List Char) :
    (String.ofList l).utf8ByteSize = (l.flatMap String.utf8EncodeChar).length := by
  rw [← String.size_toByteArray, String.toByteArray_ofList]
  unfold List.utf8Encode
  have h := @List.toList_data_toByteArray (l.flatMap String.utf8EncodeChar)
  generalize (l.flatMap String.utf8EncodeChar).toByteArray = b at h
  rcases b with ⟨d⟩
  simp only [ByteArray.size] at h ⊢
  rw [← h, Array.length_toList]

/-- `requestSize` is the number of UTF-8 bytes of the body written compactly, counted without
building the text. -/
theorem requestSize_eq (req : NativeRequest) : requestSize req = req.body.compact.utf8ByteSize := by
  rw [requestSize, Json.compact, strOf_eq, utf8ByteSize_ofList]

/-- The members of a client request a module's dialect has no documented equivalent for; the gateway
refuses each of them, when its value asks for something, before the module writes the request. Chat
dialects take every standard member as it is. Every other member is written by the module
(Spec/<Module>.lean, `encode`), or done by the gateway itself (the model, the messages, the tools
and tool choice, the effort, the stream, the end user). Converse, Cohere, Ollama and Interactions
refuse `parallel_tool_calls` false themselves, when the request has tools. -/
def uncarried : Module → List String
  | .chat _ _ => []
  | .mistral => ["logprobs", "top_logprobs", "logit_bias"]
  | .anthropic _ => ["seed", "response_format", "logprobs", "top_logprobs", "presence_penalty",
      "frequency_penalty", "logit_bias"]
  | .gemini _ => ["logprobs", "top_logprobs", "logit_bias", "parallel_tool_calls"]
  | .responses _ => ["seed", "logprobs", "top_logprobs", "presence_penalty", "frequency_penalty",
      "logit_bias"]
  | .geminiInteractions => ["response_format", "logprobs", "top_logprobs", "presence_penalty",
      "frequency_penalty", "logit_bias"]
  | .bedrockConverse => ["seed", "response_format", "logprobs", "top_logprobs", "presence_penalty",
      "frequency_penalty", "logit_bias"]
  | .cohere => ["logprobs", "top_logprobs", "logit_bias"]
  | .ollama => ["logprobs", "top_logprobs", "logit_bias"]

/-- The first member, in the order of `uncarried`, that the module cannot carry and whose value
asks for something. -/
def uncarriedMember (m : Module) (s : Settings) : Option String := (uncarried m).find? s.asks

/-- Over the profile's limit, context_length_exceeded with the limit and the size; the request is
never cut. -/
def overLimit (p : Profile) (n : Nat) : NeutralError :=
  gatewayError p .contextLengthExceeded 400
    ("the request is " ++ toString n ++ " bytes, over the context limit of "
      ++ toString p.contextLimit ++ " bytes") none (some ⟨p.contextLimit, n⟩)

/-! Stateless projection only. Never change the conversation used by the adapter or by issuance. -/
namespace RequestTail

def enabled (p : Profile) : Bool :=
  p.requestTail && match p.module with
    | .anthropic .anthropic | .gemini _ | .responses _ => true
    | .chat .reasoningDetails b | .chat .reasoning b | .chat .reasoningContent b => b != .never
    | _ => false

def plain (t : Turn) : Bool :=
  t.role == .system none && !t.parts.isEmpty && t.parts.all fun
    | ⟨.text s, none, false⟩ => !s.isEmpty
    | _ => false

/-- At a tool boundary, one distinct permanent instruction may precede the moving one.
Never search for a different movable instruction or skip a turn in the digest. -/
def anchored (ts : Array Turn) (k : Nat) (tail : Turn) : Bool := Id.run do
  if k == 0 then return false
  let some prev := ts[k-1]? | return false
  if prev.role == .user then return true
  if k < 2 || !plain prev || decide (prev = tail) then return false
  let some result := ts[k-2]? | return false
  return result.role == .user && !result.parts.isEmpty &&
    result.parts.all (fun x => x.common.isToolResult)

def last? (ts : Array Turn) : Option Turn := do
  guard (ts.size ≥ 2)
  let t ← ts[ts.size - 1]?
  guard (plain t && anchored ts (ts.size - 1) t)
  return t

/-- The sole alternative: the complete original input up to (not including) k,
followed by that same final turn. Only its digest is used. -/
def prior (c : Conversation) (k : Nat) (tail : Turn) : Conversation :=
  { c with turns := c.turns.take k ++ [tail] }

def candidate (ts : Array Turn) (k : Nat) : Bool :=
  k > 0 && k + 2 < ts.size && (ts[k]?.map Turn.role == some .assistant) &&
    (match ts[ts.size - 1]? with
     | some tail => anchored ts k tail
     | none => false)

/-- Stronger than compatibility on the exact path, even for an unbound account
or a model rule allowing the whole family. -/
def same (p : Profile) (u : Option String) (tag : Tag) : Bool :=
  tag.module == p.module && tag.issuer == p.issuer && tag.account == p.account &&
    tag.model == p.model && tag.modelFamily == p.modelFamily && tag.endUser == u

def recover (p : Profile) (u : Option String) (alt : Thunk (Option String))
    (x : Part) (strict : Option Part) : Option Part :=
  if (strict.bind Part.sealed).isSome then strict else
  match x.sealed with
  | none => strict
  | some s =>
    if same p u s.tag && alt.get == some s.tag.prefixHash then some x else strict

/-- A lookup prepared once for this tail, before enumerating the turns. -/
structure TailHashes where
  lookup : Nat → String

/-- The only alternative hash. -/
def alternative (c : Conversation) (tail : Turn) : TailHashes :=
  ⟨fun k => prefixHash (prior c k tail) (k + 1)⟩

/-- With projection off, the turns are as `normal` prepares them. Share the tail across turns and
one lazy alternative digest within a turn; none is computed for unsealed, foreign or already
accepted parts. -/
def project (p : Profile) (u : Option String) (c : Conversation) (ids : String → String)
    (hash : Turn → TailHashes) (enumerate : List Turn → List (Nat × Turn))
    (part : Nat → Turn → Part → Option Part) (normal : (String → String) → List (Nat × Turn)) :
    List (Nat × Turn) :=
  if !enabled p then normal ids else
  let ts := c.turns.toArray
  match last? ts with
  | none => normal ids
  | some tail =>
    let atTail := hash tail
    (enumerate c.turns).filterMap fun (k, t) =>
      let alt := Thunk.mk fun _ => if candidate ts k then some (atTail.lookup k) else none
      let ps := t.parts.filterMap fun x =>
        (recover p u alt x (part k t x)).map (renamePart ids)
      if ps.isEmpty then none else some (k, { t with parts := ps })

end RequestTail

/-- Encode: rejected when there is no turn, the output limit is 0, the tool choice cannot be
honoured or the profile has no native level for the effort. System placement belongs to the
adapter. The turns are prepared for the target (`prepare`:
the seal rule, foreign reasoning, server tool results, ids the target cannot take rewritten) and
the module writes the request, or says why it cannot. A request over the context limit is not
sent. A rejection names where it points by `path`: a path into the neutral command, or (`chat`)
into the client request. -/
def encode (p : Profile) (c : Conversation) (s : Settings) (path : Loc → String := Loc.path) :
    Except NeutralError NativeRequest :=
  let w := wire p.module
  let no := fun (cls : ErrorClass) (rule : String) (param : Option String) =>
    Except.error (gatewayError p cls cls.status rule param none)
  if c.turns = [] then no .invalidRequest "a conversation with no turn" (some "turns") else
  if s.maxOutputTokens = some 0 then no .invalidRequest "an output limit of 0" (some "max_tokens") else
  if !choiceOk c.tools s.toolChoice then
    no .invalidRequest "a tool choice naming no tool of the request" (some "tool_choice") else
  match level p s.effort with
  | none => no .unsupportedFeature ("reasoning effort " ++ s.effort.name) (some "reasoning_effort")
  | some l =>
      match uncarriedMember p.module s with
      | some k => .error (rejectError p path ⟨true, unsupportedForTarget, some (.setting k)⟩)
      | none =>
      match w.encode ⟨p, s, l, prepareSystem c, c.tools,
          RequestTail.project p s.endUser c (rename (idMap c w.idOk)) (RequestTail.alternative c) indexed
            (preparePart p s.endUser c) (prepare p s.endUser c)⟩ with
      | .error r => .error (rejectError p path r)
      | .ok req => if requestSize req ≤ p.contextLimit then .ok req else .error (overLimit p (requestSize req))

/-- The members of a response that name the provider's response and model (Anthropic and chat
`id` and `model`, Gemini `responseId` and `modelVersion`, Ollama `created_at`, ...). No module reads
them, and they are left out before a module reads a body, so nothing of them reaches a decoded
turn. -/
def envelopeKeys : List String :=
  ["id", "model", "modelVersion", "responseId", "created", "created_at", "object", "system_fingerprint"]

def stripEnvelope : Json → Json
  | .obj ms => .obj (Json.Members.ofList (ms.toList.filter fun kv => !envelopeKeys.contains kv.1))
  | j => j

/-- A new tool call has an id the conversation does not have. One that came without an id, or with
one already `taken` (Kimi counts from 0 again in every answer, and Meta refuses a request with two
calls of one id), is given `call_{k}_{j}`: turn `k`, part `j`, or the first free one after it.
`m` is the conversation's `idMap`. -/
def fillId (m : List (String × String)) (k j : Nat) : Common → Common
  | .toolCall id n a =>
    .toolCall (if id = "" || taken m id then freshCallId (taken m) j (2 * m.length) k else id) n a
  | x => x

/-- Part `j` of a decoded turn as the gateway gives it: its id a new one (`fillId`), its seal tagged
with the issuer's tag `T` (module, issuer, account, model, model family, end user, prefix hash), no
cache marker; an artifact without a seal carries nothing and is not kept. -/
def finishPart (T : Tag) (k : Nat) (m : List (String × String)) (jx : Nat × Part) : Option Part :=
  if jx.2.common = .artifact ∧ jx.2.sealed = none then none
  else some ⟨fillId m k jx.1 jx.2.common, jx.2.sealed.map fun s => { s with tag := T }, false⟩

/-- A reply as the module read it, made neutral for conversation `c` and end user `u`: a turn is
the assistant's, its parts finished (`finishPart`). A turn left with no part is an answer when the
provider says why it ended (the model had nothing to say, or the output limit came first), and
malformed when it does not, or says a tool is called; a refusal's provider code is left out when the
provider is hidden. -/
def finish (p : Profile) (c : Conversation) (u : Option String) : Reply → Except NeutralError Reply
  | .turn t r us =>
    let ps := (indexed t.parts).filterMap
      (finishPart (issuer p c u) c.turns.length (idMap c (wire p.module).idOk))
    if ps = [] ∧ (r = .other ∨ r = .toolUse) then .error (malformed p "a turn with no part")
    else .ok (.turn ⟨.assistant, ps⟩ r us)
  | .refused why code => .ok (.refused why (if p.hideProvider then none else code))

/-- A count of usage member `k`. -/
def usageCount (u : Json) (k : String) : Option Nat := (u.field? k).bind Json.nat?

/-- The sum of the counts given, absent when none of them is given. -/
def usageSum (xs : List (Option Nat)) : Option Nat :=
  if xs.any Option.isSome then some (xs.map (·.getD 0)).sum else none

/-- The usage a client is shown, with OpenAI's meaning (every prompt token, cache reads and cache
writes included, and the cache reads among them; every completion token, reasoning included, and the
reasoning among them). The modules whose own counts exclude cache or reasoning tokens are read from
the usage members of the body `b` they answered (a stream's: the members it read,
`StreamState.reported`):
- Anthropic (every host): prompt `usage.input_tokens + cache_read_input_tokens +
  cache_creation_input_tokens`, cached `cache_read_input_tokens`, completion `output_tokens`
  (thinking is part of it; no reasoning count);
- Bedrock Converse: prompt `usage.inputTokens + cacheReadInputTokens + cacheWriteInputTokens`,
  cached `cacheReadInputTokens`, completion `outputTokens`;
- Gemini: prompt `usageMetadata.promptTokenCount + toolUsePromptTokenCount` (the prompt count holds
  the cached tokens), cached `cachedContentTokenCount`, completion `candidatesTokenCount +
  thoughtsTokenCount`, reasoning `thoughtsTokenCount`;
- Gemini Interactions: prompt `usage.total_input_tokens + total_tool_use_tokens`, cached
  `total_cached_tokens`, completion `total_output_tokens + total_thought_tokens`, reasoning
  `total_thought_tokens`.
A sum is absent when none of its counts is given. Every other module's counts have OpenAI's
meaning already: its usage `u` as the module read it. -/
def clientUsage (m : Module) (b : Json) (u : Usage) : Usage :=
  let mem := fun (k : String) => (b.field? k).getD (Json.objOf [])
  match m with
  | .anthropic _ =>
    let x := mem "usage"
    ⟨usageSum [usageCount x "input_tokens", usageCount x "cache_read_input_tokens", usageCount x "cache_creation_input_tokens"],
     usageCount x "output_tokens", usageCount x "cache_read_input_tokens", none⟩
  | .bedrockConverse =>
    let x := mem "usage"
    ⟨usageSum [usageCount x "inputTokens", usageCount x "cacheReadInputTokens", usageCount x "cacheWriteInputTokens"],
     usageCount x "outputTokens", usageCount x "cacheReadInputTokens", none⟩
  | .gemini _ =>
    let x := mem "usageMetadata"
    ⟨usageSum [usageCount x "promptTokenCount", usageCount x "toolUsePromptTokenCount"],
     usageSum [usageCount x "candidatesTokenCount", usageCount x "thoughtsTokenCount"],
     usageCount x "cachedContentTokenCount", usageCount x "thoughtsTokenCount"⟩
  | .geminiInteractions =>
    let x := mem "usage"
    ⟨usageSum [usageCount x "total_input_tokens", usageCount x "total_tool_use_tokens"],
     usageSum [usageCount x "total_output_tokens", usageCount x "total_thought_tokens"],
     usageCount x "total_cached_tokens", usageCount x "total_thought_tokens"⟩
  | _ => u

/-- A reply with its usage changed by `f` (a refusal carries none). -/
def _root_.Spec.Reply.withUsage (f : Usage → Usage) : Reply → Reply
  | .turn t r u => .turn t r (f u)
  | r => r

/-- The logprobs of a chat-dialect provider's answer `r`: its choice's `logprobs`, when not null,
passed back in the client reply's choice. -/
def bodyLogprobs (p : Profile) (r : Json) : Option Json :=
  match p.module with
  | .chat _ _ => ((((stripEnvelope r).getArr "choices").bind List.head?).bind (·.field? "logprobs")).filter (· != .null)
  | _ => none

/-- Decode a native response body sent after `c` for end user `u`; the usage the client is shown
(`clientUsage`). -/
def decode (p : Profile) (c : Conversation) (u : Option String) (r : Json) : Except NeutralError Reply :=
  match (wire p.module).decode p.module (stripEnvelope r) with
  | .error f => .error (f.error p)
  | .ok x => (finish p c u x).map (·.withUsage (clientUsage p.module (stripEnvelope r)))

/-- A text stream as one chunk: how it was cut is not looked at. -/
def joined : StreamInput → StreamInput
  | .text cs => .text [String.join cs]
  | s => s

/-- Decode a stream: its events read from its framing (its text chunks joined first, so the
chunking never matters), assembled into the body they add up to, and that body decoded. -/
def decodeStream (p : Profile) (c : Conversation) (u : Option String) (st : StreamInput) :
    Except NeutralError Reply :=
  match (wire p.module).events p.module (joined st) with
  | .error f => .error (f.error p)
  | .ok evs =>
    match (wire p.module).assemble p.module evs with
    | .error f => .error (f.error p)
    | .ok body => decode p c u body

/-- A provider error: exactly one class, by the module's table, and all of its information. -/
def mapError (p : Profile) (e : NativeError) : NeutralError :=
  providerError p ((wire p.module).classify e) e

def ofReply : Except NeutralError Reply → Obs
  | .ok (.turn t r u) => .turn t r u
  | .ok (.refused why code) => .refused why code
  | .error e => .error e

end Spec
