import Spec
import Impl.Prim.Types
import Impl.Prim.Json
import Impl.Mirror.JsonB
import Impl.Prim.Sha256
import Impl.Mirror.Sha256B
import Impl.Prim.Seal
import Impl.Mirror.SealB
import Impl.Mirror.Errors
import Impl.Prim.Errors
import Impl.Mirror.ErrorsB
import Impl.Mirror.Wire
import Impl.Prim.Wire
import Impl.Mirror.WireB
import Impl.Mirror.Anthropic
import Impl.Prim.Anthropic
import Impl.Mirror.AnthropicB
import Impl.Mirror.Gemini
import Impl.Prim.Gemini
import Impl.Mirror.GeminiB
import Impl.Mirror.Responses
import Impl.Prim.Responses
import Impl.Mirror.ResponsesB
import Impl.Mirror.Converse
import Impl.Mirror.Interactions
import Impl.Prim.Interactions
import Impl.Mirror.InteractionsB
import Impl.Mirror.Chat
import Impl.Prim.Chat
import Impl.Mirror.ChatB
import Impl.Mirror.Cohere
import Impl.Prim.Cohere
import Impl.Mirror.CohereB
import Impl.Mirror.Ollama
import Impl.Prim.Ollama
import Impl.Mirror.OllamaB

/-
Impl.Mirror.Gateway: the definitions of Spec.Gateway that reach a recursion whose depth grows with
the input, written again on loops. Each `f` is here as `fR`, which calls the R versions (the loops
themselves are in Impl/Prim and Impl/PrimI), and `fR_eq : @fR = @f` proves the two equal. Maintained
by hand: a change of `f` needs the same change here, and the proof fails until it is made.
-/

namespace Spec

def wireR : Module → Wire
  | .anthropic _ => Anthropic.wireR
  | .gemini _ => Gemini.wireR
  | .geminiInteractions => Interactions.wireR
  | .responses _ => Responses.wireR
  | .bedrockConverse => Converse.wireR
  | .chat _ _ => Chat.wireR
  | .cohere => Cohere.wireR
  | .mistral => Chat.mistralWireR
  | .ollama => Ollama.wireR

theorem wireR_eq : @_root_.Spec.wireR = @_root_.Spec.wire := by
  first
  | (delta _root_.Spec.wireR; (try simp only [Spec.Anthropic.wireR_eq, Spec.Chat.mistralWireR_eq, Spec.Chat.wireR_eq, Spec.Cohere.wireR_eq, Spec.Converse.wireR_eq, Spec.Gemini.wireR_eq, Spec.Interactions.wireR_eq, Spec.Ollama.wireR_eq, Spec.Responses.wireR_eq]); (try rfl); done)
  | (delta _root_.Spec.wireR _root_.Spec.wire; (try simp only [Spec.Anthropic.wireR_eq, Spec.Chat.mistralWireR_eq, Spec.Chat.wireR_eq, Spec.Cohere.wireR_eq, Spec.Converse.wireR_eq, Spec.Gemini.wireR_eq, Spec.Interactions.wireR_eq, Spec.Ollama.wireR_eq, Spec.Responses.wireR_eq]); (try rfl); done)
  | (delta _root_.Spec.wireR _root_.Spec.wireR._f _root_.Spec.wire _root_.Spec.wire._f; (try simp only [Spec.Anthropic.wireR_eq, Spec.Chat.mistralWireR_eq, Spec.Chat.wireR_eq, Spec.Cohere.wireR_eq, Spec.Converse.wireR_eq, Spec.Gemini.wireR_eq, Spec.Interactions.wireR_eq, Spec.Ollama.wireR_eq, Spec.Responses.wireR_eq]); (try rfl); done)
  | (delta _root_.Spec.wireR _root_.Spec.wireR._unary _root_.Spec.wire _root_.Spec.wire._unary; (try simp only [Spec.Anthropic.wireR_eq, Spec.Chat.mistralWireR_eq, Spec.Chat.wireR_eq, Spec.Cohere.wireR_eq, Spec.Converse.wireR_eq, Spec.Gemini.wireR_eq, Spec.Interactions.wireR_eq, Spec.Ollama.wireR_eq, Spec.Responses.wireR_eq]); (try rfl); done)

def requestSizeR (req : NativeRequest) : Nat := ((Json.textR req.body).flatMap String.utf8EncodeChar).length

theorem requestSizeR_eq : @_root_.Spec.requestSizeR = @_root_.Spec.requestSize := by
  first
  | (delta _root_.Spec.requestSizeR; (try simp only [Spec.Json.textR_eq]); (try rfl); done)
  | (delta _root_.Spec.requestSizeR _root_.Spec.requestSize; (try simp only [Spec.Json.textR_eq]); (try rfl); done)
  | (delta _root_.Spec.requestSizeR _root_.Spec.requestSizeR._f _root_.Spec.requestSize _root_.Spec.requestSize._f; (try simp only [Spec.Json.textR_eq]); (try rfl); done)
  | (delta _root_.Spec.requestSizeR _root_.Spec.requestSizeR._unary _root_.Spec.requestSize _root_.Spec.requestSize._unary; (try simp only [Spec.Json.textR_eq]); (try rfl); done)

def encodeR (p : Profile) (c : Conversation) (s : Settings) (path : Loc → String := Loc.path) :
    Except NeutralError NativeRequest :=
  let w := wireR p.module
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
          RequestTail.project p s.endUser c (rename (idMapR c w.idOk)) (RequestTail.alternative c) indexedR
            (preparePartR p s.endUser c) (prepareR p s.endUser c)⟩ with
      | .error r => .error (rejectError p path r)
      | .ok req => if requestSizeR req ≤ p.contextLimit then .ok req else .error (overLimit p (requestSizeR req))

theorem encodeR_eq : @_root_.Spec.encodeR = @_root_.Spec.encode := by
  first
  | (delta _root_.Spec.encodeR; (try simp only [Spec.idMapR_eq, Spec.prepareR_eq, Spec.indexedR_eq, Spec.preparePartR_eq, Spec.requestSizeR_eq, Spec.wireR_eq]); (try rfl); done)
  | (delta _root_.Spec.encodeR _root_.Spec.encode; (try simp only [Spec.idMapR_eq, Spec.prepareR_eq, Spec.indexedR_eq, Spec.preparePartR_eq, Spec.requestSizeR_eq, Spec.wireR_eq]); (try rfl); done)
  | (delta _root_.Spec.encodeR _root_.Spec.encodeR._f _root_.Spec.encode _root_.Spec.encode._f; (try simp only [Spec.idMapR_eq, Spec.prepareR_eq, Spec.indexedR_eq, Spec.preparePartR_eq, Spec.requestSizeR_eq, Spec.wireR_eq]); (try rfl); done)
  | (delta _root_.Spec.encodeR _root_.Spec.encodeR._unary _root_.Spec.encode _root_.Spec.encode._unary; (try simp only [Spec.idMapR_eq, Spec.prepareR_eq, Spec.indexedR_eq, Spec.preparePartR_eq, Spec.requestSizeR_eq, Spec.wireR_eq]); (try rfl); done)

def stripEnvelopeR : Json → Json
  | .obj ms => .obj (Json.Members.ofListR (ms.toListR.filter fun kv => !envelopeKeys.contains kv.1))
  | j => j

theorem stripEnvelopeR_eq : @_root_.Spec.stripEnvelopeR = @_root_.Spec.stripEnvelope := by
  first
  | (delta _root_.Spec.stripEnvelopeR; (try simp only [Spec.Json.Members.ofListR_eq, Spec.Json.Members.toListR_eq]); (try rfl); done)
  | (delta _root_.Spec.stripEnvelopeR _root_.Spec.stripEnvelope; (try simp only [Spec.Json.Members.ofListR_eq, Spec.Json.Members.toListR_eq]); (try rfl); done)
  | (delta _root_.Spec.stripEnvelopeR _root_.Spec.stripEnvelopeR._f _root_.Spec.stripEnvelope _root_.Spec.stripEnvelope._f; (try simp only [Spec.Json.Members.ofListR_eq, Spec.Json.Members.toListR_eq]); (try rfl); done)
  | (delta _root_.Spec.stripEnvelopeR _root_.Spec.stripEnvelopeR._unary _root_.Spec.stripEnvelope _root_.Spec.stripEnvelope._unary; (try simp only [Spec.Json.Members.ofListR_eq, Spec.Json.Members.toListR_eq]); (try rfl); done)

def finishR (p : Profile) (c : Conversation) (u : Option String) : Reply → Except NeutralError Reply
  | .turn t r us =>
    let ps := (indexedR t.parts).filterMap
      (finishPart (issuerR p c u) c.turns.length (idMapR c (wireR p.module).idOk))
    if ps = [] ∧ (r = .other ∨ r = .toolUse) then .error (malformed p "a turn with no part")
    else .ok (.turn ⟨.assistant, ps⟩ r us)
  | .refused why code => .ok (.refused why (if p.hideProvider then none else code))

theorem finishR_eq : @_root_.Spec.finishR = @_root_.Spec.finish := by
  first
  | (delta _root_.Spec.finishR; (try simp only [Spec.idMapR_eq, Spec.indexedR_eq, Spec.issuerR_eq, Spec.wireR_eq]); (try rfl); done)
  | (delta _root_.Spec.finishR _root_.Spec.finish; (try simp only [Spec.idMapR_eq, Spec.indexedR_eq, Spec.issuerR_eq, Spec.wireR_eq]); (try rfl); done)
  | (delta _root_.Spec.finishR _root_.Spec.finishR._f _root_.Spec.finish _root_.Spec.finish._f; (try simp only [Spec.idMapR_eq, Spec.indexedR_eq, Spec.issuerR_eq, Spec.wireR_eq]); (try rfl); done)
  | (delta _root_.Spec.finishR _root_.Spec.finishR._unary _root_.Spec.finish _root_.Spec.finish._unary; (try simp only [Spec.idMapR_eq, Spec.indexedR_eq, Spec.issuerR_eq, Spec.wireR_eq]); (try rfl); done)

def usageSumR (xs : List (Option Nat)) : Option Nat :=
  if xs.any Option.isSome then some (xs.map (·.getD 0)).sumR else none

theorem usageSumR_eq : @_root_.Spec.usageSumR = @_root_.Spec.usageSum := by
  first
  | (delta _root_.Spec.usageSumR; (try simp only [List.sumR_eq]); (try rfl); done)
  | (delta _root_.Spec.usageSumR _root_.Spec.usageSum; (try simp only [List.sumR_eq]); (try rfl); done)
  | (delta _root_.Spec.usageSumR _root_.Spec.usageSumR._f _root_.Spec.usageSum _root_.Spec.usageSum._f; (try simp only [List.sumR_eq]); (try rfl); done)
  | (delta _root_.Spec.usageSumR _root_.Spec.usageSumR._unary _root_.Spec.usageSum _root_.Spec.usageSum._unary; (try simp only [List.sumR_eq]); (try rfl); done)

def clientUsageR (m : Module) (b : Json) (u : Usage) : Usage :=
  let mem := fun (k : String) => (b.field? k).getD (Json.objOfR [])
  match m with
  | .anthropic _ =>
    let x := mem "usage"
    ⟨usageSumR [usageCount x "input_tokens", usageCount x "cache_read_input_tokens", usageCount x "cache_creation_input_tokens"],
     usageCount x "output_tokens", usageCount x "cache_read_input_tokens", none⟩
  | .bedrockConverse =>
    let x := mem "usage"
    ⟨usageSumR [usageCount x "inputTokens", usageCount x "cacheReadInputTokens", usageCount x "cacheWriteInputTokens"],
     usageCount x "outputTokens", usageCount x "cacheReadInputTokens", none⟩
  | .gemini _ =>
    let x := mem "usageMetadata"
    ⟨usageSumR [usageCount x "promptTokenCount", usageCount x "toolUsePromptTokenCount"],
     usageSumR [usageCount x "candidatesTokenCount", usageCount x "thoughtsTokenCount"],
     usageCount x "cachedContentTokenCount", usageCount x "thoughtsTokenCount"⟩
  | .geminiInteractions =>
    let x := mem "usage"
    ⟨usageSumR [usageCount x "total_input_tokens", usageCount x "total_tool_use_tokens"],
     usageSumR [usageCount x "total_output_tokens", usageCount x "total_thought_tokens"],
     usageCount x "total_cached_tokens", usageCount x "total_thought_tokens"⟩
  | _ => u

theorem clientUsageR_eq : @_root_.Spec.clientUsageR = @_root_.Spec.clientUsage := by
  first
  | (delta _root_.Spec.clientUsageR; (try simp only [Spec.Json.objOfR_eq, Spec.usageSumR_eq]); (try rfl); done)
  | (delta _root_.Spec.clientUsageR _root_.Spec.clientUsage; (try simp only [Spec.Json.objOfR_eq, Spec.usageSumR_eq]); (try rfl); done)
  | (delta _root_.Spec.clientUsageR _root_.Spec.clientUsageR._f _root_.Spec.clientUsage _root_.Spec.clientUsage._f; (try simp only [Spec.Json.objOfR_eq, Spec.usageSumR_eq]); (try rfl); done)
  | (delta _root_.Spec.clientUsageR _root_.Spec.clientUsageR._unary _root_.Spec.clientUsage _root_.Spec.clientUsage._unary; (try simp only [Spec.Json.objOfR_eq, Spec.usageSumR_eq]); (try rfl); done)

def bodyLogprobsR (p : Profile) (r : Json) : Option Json :=
  match p.module with
  | .chat _ _ => ((((stripEnvelopeR r).getArrR "choices").bind List.head?).bind (·.field? "logprobs")).filter (· != .null)
  | _ => none

theorem bodyLogprobsR_eq : @_root_.Spec.bodyLogprobsR = @_root_.Spec.bodyLogprobs := by
  first
  | (delta _root_.Spec.bodyLogprobsR; (try simp only [Spec.Json.getArrR_eq, Spec.stripEnvelopeR_eq]); (try rfl); done)
  | (delta _root_.Spec.bodyLogprobsR _root_.Spec.bodyLogprobs; (try simp only [Spec.Json.getArrR_eq, Spec.stripEnvelopeR_eq]); (try rfl); done)
  | (delta _root_.Spec.bodyLogprobsR _root_.Spec.bodyLogprobsR._f _root_.Spec.bodyLogprobs _root_.Spec.bodyLogprobs._f; (try simp only [Spec.Json.getArrR_eq, Spec.stripEnvelopeR_eq]); (try rfl); done)
  | (delta _root_.Spec.bodyLogprobsR _root_.Spec.bodyLogprobsR._unary _root_.Spec.bodyLogprobs _root_.Spec.bodyLogprobs._unary; (try simp only [Spec.Json.getArrR_eq, Spec.stripEnvelopeR_eq]); (try rfl); done)

def decodeR (p : Profile) (c : Conversation) (u : Option String) (r : Json) : Except NeutralError Reply :=
  match (wireR p.module).decode p.module (stripEnvelopeR r) with
  | .error f => .error (f.errorR p)
  | .ok x => (finishR p c u x).map (·.withUsage (clientUsageR p.module (stripEnvelopeR r)))

theorem decodeR_eq : @_root_.Spec.decodeR = @_root_.Spec.decode := by
  first
  | (delta _root_.Spec.decodeR; (try simp only [Spec.Fail.errorR_eq, Spec.clientUsageR_eq, Spec.finishR_eq, Spec.stripEnvelopeR_eq, Spec.wireR_eq]); (try rfl); done)
  | (delta _root_.Spec.decodeR _root_.Spec.decode; (try simp only [Spec.Fail.errorR_eq, Spec.clientUsageR_eq, Spec.finishR_eq, Spec.stripEnvelopeR_eq, Spec.wireR_eq]); (try rfl); done)
  | (delta _root_.Spec.decodeR _root_.Spec.decodeR._f _root_.Spec.decode _root_.Spec.decode._f; (try simp only [Spec.Fail.errorR_eq, Spec.clientUsageR_eq, Spec.finishR_eq, Spec.stripEnvelopeR_eq, Spec.wireR_eq]); (try rfl); done)
  | (delta _root_.Spec.decodeR _root_.Spec.decodeR._unary _root_.Spec.decode _root_.Spec.decode._unary; (try simp only [Spec.Fail.errorR_eq, Spec.clientUsageR_eq, Spec.finishR_eq, Spec.stripEnvelopeR_eq, Spec.wireR_eq]); (try rfl); done)

def decodeStreamR (p : Profile) (c : Conversation) (u : Option String) (st : StreamInput) :
    Except NeutralError Reply :=
  match (wireR p.module).events p.module (joined st) with
  | .error f => .error (f.errorR p)
  | .ok evs =>
    match (wireR p.module).assemble p.module evs with
    | .error f => .error (f.errorR p)
    | .ok body => decodeR p c u body

theorem decodeStreamR_eq : @_root_.Spec.decodeStreamR = @_root_.Spec.decodeStream := by
  first
  | (delta _root_.Spec.decodeStreamR; (try simp only [Spec.Fail.errorR_eq, Spec.decodeR_eq, Spec.wireR_eq]); (try rfl); done)
  | (delta _root_.Spec.decodeStreamR _root_.Spec.decodeStream; (try simp only [Spec.Fail.errorR_eq, Spec.decodeR_eq, Spec.wireR_eq]); (try rfl); done)
  | (delta _root_.Spec.decodeStreamR _root_.Spec.decodeStreamR._f _root_.Spec.decodeStream _root_.Spec.decodeStream._f; (try simp only [Spec.Fail.errorR_eq, Spec.decodeR_eq, Spec.wireR_eq]); (try rfl); done)
  | (delta _root_.Spec.decodeStreamR _root_.Spec.decodeStreamR._unary _root_.Spec.decodeStream _root_.Spec.decodeStream._unary; (try simp only [Spec.Fail.errorR_eq, Spec.decodeR_eq, Spec.wireR_eq]); (try rfl); done)

def mapErrorR (p : Profile) (e : NativeError) : NeutralError :=
  providerErrorR p ((wireR p.module).classify e) e

theorem mapErrorR_eq : @_root_.Spec.mapErrorR = @_root_.Spec.mapError := by
  first
  | (delta _root_.Spec.mapErrorR; (try simp only [Spec.providerErrorR_eq, Spec.wireR_eq]); (try rfl); done)
  | (delta _root_.Spec.mapErrorR _root_.Spec.mapError; (try simp only [Spec.providerErrorR_eq, Spec.wireR_eq]); (try rfl); done)
  | (delta _root_.Spec.mapErrorR _root_.Spec.mapErrorR._f _root_.Spec.mapError _root_.Spec.mapError._f; (try simp only [Spec.providerErrorR_eq, Spec.wireR_eq]); (try rfl); done)
  | (delta _root_.Spec.mapErrorR _root_.Spec.mapErrorR._unary _root_.Spec.mapError _root_.Spec.mapError._unary; (try simp only [Spec.providerErrorR_eq, Spec.wireR_eq]); (try rfl); done)

end Spec
