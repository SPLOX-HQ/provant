import Spec.Errors
/-
The general provider contract: what a provider module gives (`Wire`), and what the gateway does the
same way for every module before a module sees a conversation (`prepare`): which parts travel by
their seal, which by their common layer, which as text, which not at all, and which tool call ids
are rewritten. A new module is one `Wire` and one line in `Spec.wire`; nothing of the gateway
changes.
-/
namespace Spec
open Json

/-- What a provider's answer is, read: the assistant turn to append, why the model stopped and the
usage; or a refusal, which is not a turn (nothing is appended), with the provider's reason code. -/
inductive Reply where
  | turn (t : Turn) (stop : StopReason) (usage : Usage)
  | refused (reason : RefusalReason) (code : Option String)
  deriving DecidableEq

/-- Where in the conversation or the settings a rejection points. -/
inductive Loc where
  | setting (name : String)
  | system (j : Nat)
  | tool (j : Nat)
  | turn (k : Nat)
  | part (k j : Nat)
  deriving DecidableEq

/-- Why the gateway will not send a request: invalid_request (the request breaks a rule) or
unsupported_feature (the target cannot express it); the rule, and where. -/
structure Reject where
  /-- unsupported_feature when true, invalid_request when false. -/
  unsupported : Bool
  rule : String
  loc : Option Loc
  deriving DecidableEq

def Reject.cls (r : Reject) : ErrorClass := if r.unsupported then .unsupportedFeature else .invalidRequest

def invalid {α : Type} (rule : String) (loc : Option Loc) : Except Reject α := .error ⟨false, rule, loc⟩
def unsupported {α : Type} (rule : String) (loc : Option Loc) : Except Reject α := .error ⟨true, rule, loc⟩

/-- The rule of the refusal of a request member the target does not carry (or that no target
carries): unsupported_feature, status 400, the member as its param. -/
def unsupportedForTarget : String := "unsupported_for_target"

/-- The refusal of member `k` (`unsupportedForTarget`). -/
def refuse {α : Type} (k : String) : Except Reject α := unsupported unsupportedForTarget (some (.setting k))

/-- Per-function wire member. Keep explicit false distinct from omission. -/
def strictMember (strict : Option Bool) : List (String × Json) :=
  (strict.map fun b => ("strict", Json.bool b)).toList

/-- A request-wide switch may enforce every tool or none, not a subset. Never upgrade
an unmarked tool to strict, or weaken a strict tool. A target with no such switch can
still take ordinary tools (including `strict: false`). -/
def globalStrict (tools : List Tool) (supported : Bool) : Except Reject (Option Bool) :=
  let asks := fun t : Tool => t.strict == some true
  if tools.any asks then
    if supported && tools.all asks then pure (some true)
    else refuse ("tools[" ++ toString (tools.findIdx asks) ++ "].function.strict")
  else pure (tools.findSome? (·.strict))

/-- Whether the member of a client request named `k` asks for something, by its value in the
settings. A value that asks for nothing is absent (or null), `n` 1, `logprobs` false, a
`response_format` of type `text`, `parallel_tool_calls` true, an empty `stop` or `logit_bias`, a
penalty of 0; such a member is never refused. -/
def _root_.Spec.Settings.asks (s : Settings) : String → Bool
  | "temperature" => s.temperature.isSome
  | "top_p" => s.topP.isSome
  | "stop" => !s.stopSequences.isEmpty
  | "seed" => s.seed.isSome
  | "n" => s.n.any (· != 1)
  | "response_format" => s.responseFormat.any fun f => f.getStr "type" != some "text"
  | "logprobs" => s.logprobs == some true
  | "top_logprobs" => s.topLogprobs.isSome
  | "presence_penalty" => s.presencePenalty.any (·.mantissa != 0)
  | "frequency_penalty" => s.frequencyPenalty.any (·.mantissa != 0)
  | "logit_bias" => s.logitBias.any (· != .obj .nil)
  | "parallel_tool_calls" => !s.parallelToolCalls
  | _ => false

/-- The type of a `response_format` that asks for JSON: `json_object` or `json_schema`. -/
def jsonFormat (s : Settings) : Option String :=
  match (s.responseFormat.bind (·.getStr "type")) with
  | some "json_object" => some "json_object"
  | some "json_schema" => some "json_schema"
  | _ => none

/-- The JSON schema of a `response_format` of type `json_schema` (its `json_schema.schema`). -/
def formatSchema (s : Settings) : Option Json :=
  s.responseFormat.bind (·.path ["json_schema", "schema"])

/-- What a module is given to encode: the profile, the conversation as it is (seals are checked
against it), the settings, the native name of the effort, the id rewriting, and the turns as
`prepare` left them, each with its index in the conversation. -/
structure Ctx where
  p : Profile
  s : Settings
  level : String
  system : List Part
  tools : List Tool
  turns : List (Nat × Turn)

/-- The payload of a prepared part's seal: `prepare` keeps a seal only where it may go back to
this target, so a part with a seal is sent back by it. -/
def own (part : Part) : Option String := part.sealed.map (·.payload)

/-- Why a module cannot read a response: it is malformed, a stream ended without its end marker,
or it is the provider's error (classified by the module's table). The gateway makes each the
neutral error for the profile (`Fail.error`). -/
inductive Fail where
  | malformed (rule : String)
  | interrupted
  | native (cls : ErrorClass) (e : NativeError)
  deriving DecidableEq

/-- An error read inside a body or a stream. Use the same status for classification and the
provider detail as for an HTTP error. The module's named codes and types still take priority. -/
def Fail.inBand (classify : NativeError → ErrorClass) (body : Json) : Fail :=
  let e : NativeError := ⟨inBandStatus body, [], body⟩
  .native (classify e) e

/-- The seal a module puts on what it decodes; the gateway replaces it with the issuer's tag. -/
def sealTag (m : Module) : Tag := ⟨m, "", "", "", "", none, ""⟩

/-- A provider module. -/
structure Wire where
  /-- The native request (its valid-request predicate is checked inside), or why not. -/
  encode : Ctx → Except Reject NativeRequest
  /-- What a native response body is (its envelope members already left out). A tool call that
  came without an id has the id "". -/
  decode : Module → Json → Except Fail Reply
  /-- The stream event reader: a stream's events, in order, from its framing. -/
  events : Module → StreamInput → Except Fail (List Json)
  /-- The non-stream response body a stream's events add up to; or the error the stream is. -/
  assemble : Module → List Json → Except Fail Json
  /-- The error classifier. -/
  classify : NativeError → ErrorClass
  /-- The module's tool-call id format. -/
  idOk : String → Bool

/-! ## Shared helpers -/

/-- Each element with its position. -/
def indexed {α : Type} (l : List α) (k : Nat := 0) : List (Nat × α) :=
  match l with
  | [] => []
  | a :: t => (k, a) :: indexed t (k + 1)

/-- A string, or nothing when it is empty. -/
def nonempty (s : String) : Option String := if s = "" then none else some s

def Common.isToolResult : Common → Bool
  | .toolResult .. => true
  | _ => false

def Common.isText : Common → Bool
  | .text _ => true
  | _ => false

def Common.isToolCall : Common → Bool
  | .toolCall .. => true
  | _ => false

def Role.isSystem : Role → Bool
  | .system _ => true
  | _ => false

/-- Protocol capability: accepts tagged reasoning in assistant prose. -/
def Module.reasoningProse : Module → Bool
  | .anthropic _ => false
  | _ => true

/-- Stable wire-only movement: delay `hold` entries across `pass` entries, flushing at
all other entries. The accumulator is reversed. No edits to indexed turns or sealed data. -/
def slide {α : Type} (hold : α → Bool) (pass : α → List α → Bool) : List α → List α → List α
  | pending, [] => pending.reverse
  | pending, a :: tail =>
    if hold a then slide hold pass (a :: pending) tail
    else if pass a tail then a :: slide hold pass pending tail
    else pending.reverse ++ a :: slide hold pass [] tail

/-- Native system roles keep their original position except that pending instructions
cannot interrupt tool replies. Names and seals still use the original indices. -/
def nativeTurns (ts : List (Nat × Turn)) : List (Nat × Turn) :=
  slide (fun e => e.2.role.isSystem)
    (fun e _ => e.2.role == .user && e.2.parts.any (·.common.isToolResult)) [] ts

/-- The text of a tool result item where items are joined as text: a JSON item by its compact
text; an image has none. -/
def itemText : ResultItem → Option String
  | .text s => some s
  | .json v => some v.compact
  | .image _ => none

/-- Whether `id` is answered by a tool result in the same turn: a server-side tool call. -/
def Turn.answers (t : Turn) (id : String) : Bool :=
  t.parts.any fun x => match x.common with
    | .toolResult i _ _ => i == id
    | _ => false

/-! ## The wrappers of the common forms sent as text -/

/-- Another issuer's reasoning, on an `asText` target, as text of its assistant turn: plain, with an
empty line after it. Models repeat a tag or a label in their own answers, and Claude refuses every
request whose assistant texts have reasoning marked in such a way. -/
def reasoningText (s : String) : String := s ++ "\n\n"

/-- A server-side tool call, sent to another target. -/
def callText (name : String) (args : Json.Members) : String :=
  "<tool_call name=" ++ (Json.str name).compact ++ ">" ++ (Json.obj args).compact ++ "</tool_call>"

/-- Its visible result. -/
def resultText (items : List ResultItem) : String :=
  "<tool_result>" ++ "\n".intercalate (items.filterMap itemText) ++ "</tool_result>"

/-- The visible reasoning of a profile that takes foreign reasoning as text: never on the
Anthropic module, never a blank text. -/
def asText (p : Profile) (s : String) : Option String :=
  if p.foreignReasoning = .asText && p.module.reasoningProse && !s.all Char.isWhitespace then
    some (reasoningText s)
  else none

/-- A chat module whose reasoning is plain text in a field of its own. -/
def Module.plainReasoning : Module → Bool
  | .chat .reasoningContent _ | .chat .reasoning _ => true
  | _ => false

/-- A reasoning part the target may not take back (another issuer's, or one without a seal), as
the target receives it: as text on an `asText` profile (`asText`); on an `asReasoning` profile of
a chat module whose reasoning is plain text, the same text as an unsealed reasoning part, which the
module sends in its own reasoning field; else nothing. -/
def foreignPart (p : Profile) (s : String) (cb : Bool) : Option Part :=
  match asText p s with
  | some w => some ⟨.text w, none, cb⟩
  | none =>
    if p.foreignReasoning = .asReasoning && p.module.plainReasoning && s ≠ "" then
      some ⟨.reasoning s, none, cb⟩
    else none

/-! ## Tool-call ids

A call id the target cannot take is rewritten in the request, the same way for the call and its
result: the j-th distinct such id of the conversation becomes the j-th of `c00000000`, `c00000001`,
... that is not an id of the conversation. Distinct ids get distinct rewritings, none equal to an id
kept; the neutral conversation is never changed. Valid ids, so every id the target issued itself,
are sent as they are. -/

def pad8 (n : Nat) : String :=
  let d := Nat.toDigits 10 n
  strOf (List.replicate (8 - d.length) '0' ++ d)

def candidate (n : Nat) : String := "c" ++ pad8 n

def Common.ids : Common → List String
  | .toolCall id _ _ => [id]
  | .toolResult id _ _ => [id]
  | _ => []

/-- Every tool-call id of the conversation, each once, in order of first appearance. -/
def allIds (c : Conversation) : List String :=
  (c.turns.flatMap fun t => t.parts.flatMap (·.common.ids)).eraseDups

/-- The first candidate from `n` on that is not used, and the next index; `fuel` bounds the tries. -/
def nextFree (used : List String) : (fuel n : Nat) → String × Nat
  | 0, n => (candidate n, n + 1)
  | f + 1, n => if used.contains (candidate n) then nextFree used f (n + 1) else (candidate n, n + 1)

/-- The target's name of each id, in order of first appearance: an id the target can take and
that no earlier id was given keeps its name; any other is given the first candidate not given
yet. The names of the ids of a conversation depend only on the ids before them, so appending turns
never renames an earlier id (append-only cache prefix). -/
def assignIds (idOk : String → Bool) : (names : List String) → (n : Nat) → List String → List (String × String)
  | _, _, [] => []
  | names, n, b :: bs =>
    if idOk b && !names.contains b then (b, b) :: assignIds idOk (b :: names) n bs
    else
      let (x, n') := nextFree names names.length n
      (b, x) :: assignIds idOk (x :: names) n' bs

/-- A text that says nothing: empty, or white space only. -/
def blank (s : String) : Bool := (chars s).all Char.isWhitespace

/-- The rewriting of the ids for the target. -/
def idMap (c : Conversation) (idOk : String → Bool) : List (String × String) :=
  assignIds idOk [] 0 (allIds c)

def rename (m : List (String × String)) (id : String) : String := (m.lookup id).getD id

def renamePart (ids : String → String) (x : Part) : Part :=
  match x.common with
  | .toolCall id n a => { x with common := .toolCall (ids id) n a }
  | .toolResult id cs e => { x with common := .toolResult (ids id) cs e }
  | _ => x

/-- `id` is one of the conversation's ids, or the target's name for one; `m` is their `idMap`. -/
def taken (m : List (String × String)) (id : String) : Bool := m.any fun e => e.1 == id || e.2 == id

/-- The id the gateway gives a tool call: `call_{k}_{j}`. -/
def callId (k j : Nat) : String := "call_" ++ toString k ++ "_" ++ toString j

/-- The first of `call_{k}_{j}`, `call_{k+1}_{j}`, ... that is not used; `fuel` bounds the tries. -/
def freshCallId (used : String → Bool) (j : Nat) : (fuel k : Nat) → String
  | 0, k => callId k j
  | f + 1, k => if used (callId k j) then freshCallId used j f (k + 1) else callId k j

/-! ## What every module is given -/

/-- A part of turn `k` (turn `t`) as the target receives it. With a seal it may take back, as it
is, its seal on it. Otherwise its common form, never a seal: reasoning as `foreignPart` makes it
(text on an `asText` profile, its own field on an `asReasoning` one, else nothing); an artifact
nothing; a server-side tool call and result (an assistant turn's call answered in that turn, and
that result) as text (`callText`, `resultText`); every other part as it is. -/
def preparePart (p : Profile) (u : Option String) (c : Conversation) (k : Nat) (t : Turn) (x : Part) :
    Option Part :=
  match owned p u c k x with
  | some _ => some x
  | none =>
    match x.common with
    | .reasoning s => foreignPart p s x.cacheBreakpoint
    | .artifact => none
    | .toolCall id n a =>
      if t.role == .assistant && t.answers id then some ⟨.text (callText n a), none, x.cacheBreakpoint⟩
      else some { x with sealed := none }
    | .toolResult _ items _ =>
      if t.role == .assistant then some ⟨.text (resultText items), none, x.cacheBreakpoint⟩
      else some { x with sealed := none }
    | _ => some { x with sealed := none }

/-- The turns as the target receives them, with their indices: each part prepared and its ids
rewritten; a turn left with no part is not sent. -/
def prepare (p : Profile) (u : Option String) (c : Conversation) (ids : String → String) :
    List (Nat × Turn) :=
  (indexed c.turns).filterMap fun (k, t) =>
    let ps := t.parts.filterMap fun x => (preparePart p u c k t x).map (renamePart ids)
    if ps.isEmpty then none else some (k, { t with parts := ps })

/-- The top system prompt as the target receives it: a seal there is never sent. -/
def prepareSystem (c : Conversation) : List Part := c.system.map fun x => { x with sealed := none }

/-- The name of the call that `id` answers: the latest call of that id in the turns before `k`. -/
def callName (turns : List (Nat × Turn)) (k : Nat) (id : String) : Option String :=
  (turns.filter (·.1 < k)).reverse.findSome? fun (_, t) =>
    t.parts.reverse.findSome? fun x => match x.common with
      | .toolCall i n _ => if i = id then some n else none
      | _ => none

/-- The media type of an attachment. -/
def Media.mediaType : Media → String
  | .url m _ => m
  | .inline m _ => m

/-- An attachment as a data URL when inline. -/
def Media.uri : Media → String
  | .url _ u => u
  | .inline m d => "data:" ++ m ++ ";base64," ++ d

/-- A usage nobody reported. -/
def Usage.none : Usage := ⟨Option.none, Option.none, Option.none, Option.none⟩

/-- A stream of text: its SSE events' data, each read as JSON (a datum that is not JSON is
malformed); `[DONE]` is read as the string `"[DONE]"`. -/
def sseJson : StreamInput → Except Fail (List Json)
  | .text chunks => (sseData (chars (String.join chunks))).mapM fun d =>
      if d = "[DONE]".toList then .ok (.str "[DONE]")
      else match readChars d with
        | some j => .ok j
        | none => .error (.malformed "stream event that is not JSON")
  | .events _ => .error (.malformed "AWS event-stream where a text stream was expected")

/-- An AWS event-stream frame that is an exception (`:message-type` `exception`), as the native
error it is: its `:exception-type` as the error type, its payload as the body. -/
def frameError (f : EventFrame) : Option NativeError :=
  if header f.headers ":message-type" = some "exception" then
    some ⟨0, [("x-amzn-ErrorType", (header f.headers ":exception-type").getD "")], f.payload⟩
  else none

/-- A module's failure as the neutral error for profile `p`. -/
def Fail.error (p : Profile) : Fail → NeutralError
  | .malformed rule => Spec.malformed p rule
  | .interrupted => Spec.interrupted p
  | .native cls e => providerError p cls e

/-- Replace the value of member `k` (append it when absent). -/
def setMember (k : String) (v : Json) : Json → Json
  | .obj ms =>
    if (ms.get? k).isSome then .obj (Json.Members.ofList (ms.toList.map fun (k', w) => (k', if k' = k then v else w)))
    else .obj (Json.Members.ofList (ms.toList ++ [(k, v)]))
  | j => j

end Spec
