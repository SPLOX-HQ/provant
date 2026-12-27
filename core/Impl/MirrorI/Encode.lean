import Impl.Core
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
import Impl.Mirror.Gateway
import Impl.Mirror.Client
import Impl.Prim.Client
import Impl.Mirror.ClientB
import Impl.Prim.Routed
import Impl.Mirror.RoutedB
import Impl.Mirror.Config
import Impl.Prim.Config
import Impl.Mirror.ConfigB
import Impl.Mirror.Router
import Impl.Mirror.Usage
import Impl.Mirror.Explain
import Impl.Mirror.StreamCore
import Impl.Prim.StreamCore
import Impl.Mirror.StreamCoreB
import Impl.Mirror.StreamEvents
import Impl.Prim.StreamEvents
import Impl.Mirror.StreamEventsB
import Impl.Mirror.Stream
import Impl.Prim.Stream
import Impl.Mirror.StreamB
import Impl.Mirror.Billing
import Impl.Prim.Billing
import Impl.Mirror.BillingB
import Impl.Prim.Ledger
import Impl.Mirror.LedgerB
import Impl.Prim.Handle
import Impl.Mirror.HandleB
import Impl.Prim.Report
import Impl.Mirror.ReportB
import Impl.Mirror.ReportMerge
import Impl.Mirror.Embeddings
import Impl.Mirror.ResponsesApi
import Impl.Mirror.ResponsesStream
import Impl.Prim.ResponsesStream
import Impl.Mirror.ResponsesStreamB
import Impl.Mirror.Answer
import Impl.Mirror.Top
import Impl.Prim.Lenient
import Impl.MirrorI.Sha256
import Impl.MirrorI.Seal
import Impl.MirrorI.Json
import Impl.PrimI.Json

/-
Impl.MirrorI.Encode: the definitions of Impl.Encode that reach a recursion whose depth grows with
the input, written again on loops. Each `f` is here as `fR`, which calls the R versions (the loops
themselves are in Impl/Prim and Impl/PrimI), and `fR_eq : @fR = @f` proves the two equal. Maintained
by hand: a change of `f` needs the same change here, and the proof fails until it is made.
-/

namespace Impl.Ids

open Std

end Impl.Ids

namespace Impl.Gem

open Spec Spec.Gemini Std

def partR (co : Co) (k j : Nat) (first : Bool) (y : Part) : Except Reject (List GPart) :=
  let own := own y
  match y.common, own with
  | .text s, _ => pure [⟨.text s, false, own.bind nonempty⟩]
  | .image i, _ => pure [⟨media i, false, own.bind nonempty⟩]
  | .file f _, _ => pure [⟨media f, false, own.bind nonempty⟩]
  | .reasoning s, some g => pure [⟨.text s, true, nonempty g⟩]
  | .reasoning _, none => pure []
  | .artifact, some g => pure [⟨.text "", false, nonempty g⟩]
  | .artifact, none => pure []
  | .toolCall id n a, some g =>
    pure [⟨.call n a (if hadId g then some id else none), false,
      (callSignature g).or (if first then some dummySignature else none)⟩]
  | .toolCall _ n a, none =>
    pure [⟨.call n a none, false, if first then some dummySignature else none⟩]
  | .toolResult id items err, _ =>
    match co k id with
    | none => invalid "a tool result that answers no earlier tool call" (some (.part k j))
    | some (name, nid) =>
      match responseOfR err items with
      | some r => pure [⟨.response name r nid, false, none⟩]
      | none => unsupported "an image in a tool result" (some (.part k j))

theorem partR_eq : @_root_.Impl.Gem.partR = @_root_.Impl.Gem.part := by
  first
  | (delta _root_.Impl.Gem.partR; (try simp only [Spec.Gemini.responseOfR_eq]); (try rfl); done)
  | (delta _root_.Impl.Gem.partR _root_.Impl.Gem.part; (try simp only [Spec.Gemini.responseOfR_eq]); (try rfl); done)
  | (delta _root_.Impl.Gem.partR _root_.Impl.Gem.partR._f _root_.Impl.Gem.part _root_.Impl.Gem.part._f; (try simp only [Spec.Gemini.responseOfR_eq]); (try rfl); done)
  | (delta _root_.Impl.Gem.partR _root_.Impl.Gem.partR._unary _root_.Impl.Gem.part _root_.Impl.Gem.part._unary; (try simp only [Spec.Gemini.responseOfR_eq]); (try rfl); done)

end Impl.Gem

namespace Impl.ChatF

open Spec Spec.Chat Spec.Json

end Impl.ChatF

namespace Impl.SealF

open Impl.Seal

end Impl.SealF

namespace Impl

open Spec in
/-- `Spec.owned`, the prefix hashed by `H`. -/
def ownedWithR (H : PrefixFn) (p : Profile) (u : Option String) (c : Conversation) (k : Nat)
    (x : Part) : Option String :=
  match x.sealed with
  | some s => if accepts p u (H c k) s.tag then some s.payload else none
  | none => none

theorem ownedWithR_eq : @_root_.Impl.ownedWithR = @_root_.Impl.ownedWith := rfl

open Spec in
/-- `Spec.preparePart` on `ownedWith H`. -/
def preparePartWithR (H : PrefixFn) (p : Profile) (u : Option String) (c : Conversation)
    (k : Nat) (t : Turn) (x : Part) : Option Part :=
  match ownedWithR H p u c k x with
  | some _ => some x
  | none =>
    match x.common with
    | .reasoning s => foreignPart p s x.cacheBreakpoint
    | .artifact => none
    | .toolCall id n a =>
      if t.role == .assistant && t.answers id then some ⟨.text (callTextR n a), none, x.cacheBreakpoint⟩
      else some { x with sealed := none }
    | .toolResult _ items _ =>
      if t.role == .assistant then some ⟨.text (resultTextR items), none, x.cacheBreakpoint⟩
      else some { x with sealed := none }
    | _ => some { x with sealed := none }

theorem preparePartWithR_eq : @_root_.Impl.preparePartWithR = @_root_.Impl.preparePartWith := by
  first
  | (delta _root_.Impl.preparePartWithR; (try simp only [Impl.ownedWithR_eq, Spec.callTextR_eq, Spec.resultTextR_eq]); (try rfl); done)
  | (delta _root_.Impl.preparePartWithR _root_.Impl.preparePartWith; (try simp only [Impl.ownedWithR_eq, Spec.callTextR_eq, Spec.resultTextR_eq]); (try rfl); done)
  | (delta _root_.Impl.preparePartWithR _root_.Impl.preparePartWithR._f _root_.Impl.preparePartWith _root_.Impl.preparePartWith._f; (try simp only [Impl.ownedWithR_eq, Spec.callTextR_eq, Spec.resultTextR_eq]); (try rfl); done)
  | (delta _root_.Impl.preparePartWithR _root_.Impl.preparePartWithR._unary _root_.Impl.preparePartWith _root_.Impl.preparePartWith._unary; (try simp only [Impl.ownedWithR_eq, Spec.callTextR_eq, Spec.resultTextR_eq]); (try rfl); done)

open Spec in
/-- `Spec.prepare` on `preparePartWith H`. -/
def prepareWithR (H : PrefixFn) (p : Profile) (u : Option String) (c : Conversation)
    (ids : String → String) : List (Nat × Turn) :=
  (indexedR c.turns).filterMap fun (k, t) =>
    let ps := t.parts.filterMap fun x => (preparePartWithR H p u c k t x).map (renamePart ids)
    if ps.isEmpty then none else some (k, { t with parts := ps })

theorem prepareWithR_eq : @_root_.Impl.prepareWithR = @_root_.Impl.prepareWith := by
  first
  | (delta _root_.Impl.prepareWithR; (try simp only [Impl.preparePartWithR_eq, Spec.indexedR_eq]); (try rfl); done)
  | (delta _root_.Impl.prepareWithR _root_.Impl.prepareWith; (try simp only [Impl.preparePartWithR_eq, Spec.indexedR_eq]); (try rfl); done)
  | (delta _root_.Impl.prepareWithR _root_.Impl.prepareWithR._f _root_.Impl.prepareWith _root_.Impl.prepareWith._f; (try simp only [Impl.preparePartWithR_eq, Spec.indexedR_eq]); (try rfl); done)
  | (delta _root_.Impl.prepareWithR _root_.Impl.prepareWithR._unary _root_.Impl.prepareWith _root_.Impl.prepareWith._unary; (try simp only [Impl.preparePartWithR_eq, Spec.indexedR_eq]); (try rfl); done)

open Spec in
/-- `Spec.encode` on `prepareWith H`. -/
def encodeWithR (H : PrefixFn) (p : Profile) (c : Conversation) (s : Settings)
    (path : Loc → String) : Except NeutralError NativeRequest :=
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
          RequestTail.project p s.endUser c (rename (idMapR c w.idOk))
            (fun tail => ⟨fun k => H (RequestTail.prior c k tail) (k + 1)⟩) indexedR
            (preparePartWithR H p s.endUser c) (prepareWithR H p s.endUser c)⟩ with
      | .error r => .error (rejectError p path r)
      | .ok req => if requestSizeR req ≤ p.contextLimit then .ok req else .error (overLimit p (requestSizeR req))

theorem encodeWithR_eq : @_root_.Impl.encodeWithR = @_root_.Impl.encodeWith := by
  first
  | (delta _root_.Impl.encodeWithR; (try simp only [Impl.prepareWithR_eq, Spec.indexedR_eq, Impl.preparePartWithR_eq, Spec.idMapR_eq, Spec.requestSizeR_eq, Spec.wireR_eq]); (try rfl); done)
  | (delta _root_.Impl.encodeWithR _root_.Impl.encodeWith; (try simp only [Impl.prepareWithR_eq, Spec.indexedR_eq, Impl.preparePartWithR_eq, Spec.idMapR_eq, Spec.requestSizeR_eq, Spec.wireR_eq]); (try rfl); done)
  | (delta _root_.Impl.encodeWithR _root_.Impl.encodeWithR._f _root_.Impl.encodeWith _root_.Impl.encodeWith._f; (try simp only [Impl.prepareWithR_eq, Spec.indexedR_eq, Impl.preparePartWithR_eq, Spec.idMapR_eq, Spec.requestSizeR_eq, Spec.wireR_eq]); (try rfl); done)
  | (delta _root_.Impl.encodeWithR _root_.Impl.encodeWithR._unary _root_.Impl.encodeWith _root_.Impl.encodeWith._unary; (try simp only [Impl.prepareWithR_eq, Spec.indexedR_eq, Impl.preparePartWithR_eq, Spec.idMapR_eq, Spec.requestSizeR_eq, Spec.wireR_eq]); (try rfl); done)

open Spec in
def preparePartKR (hk : Nat → String) (p : Profile) (u : Option String) (k : Nat) (t : Turn)
    (x : Part) : Option Part :=
  match ownedK hk p u k x with
  | some _ => some x
  | none =>
    match x.common with
    | .reasoning s => foreignPart p s x.cacheBreakpoint
    | .artifact => none
    | .toolCall id n a =>
      if t.role == .assistant && t.answers id then some ⟨.text (callTextR n a), none, x.cacheBreakpoint⟩
      else some { x with sealed := none }
    | .toolResult _ items _ =>
      if t.role == .assistant then some ⟨.text (resultTextR items), none, x.cacheBreakpoint⟩
      else some { x with sealed := none }
    | _ => some { x with sealed := none }

theorem preparePartKR_eq : @_root_.Impl.preparePartKR = @_root_.Impl.preparePartK := by
  first
  | (delta _root_.Impl.preparePartKR; (try simp only [Spec.callTextR_eq, Spec.resultTextR_eq]); (try rfl); done)
  | (delta _root_.Impl.preparePartKR _root_.Impl.preparePartK; (try simp only [Spec.callTextR_eq, Spec.resultTextR_eq]); (try rfl); done)
  | (delta _root_.Impl.preparePartKR _root_.Impl.preparePartKR._f _root_.Impl.preparePartK _root_.Impl.preparePartK._f; (try simp only [Spec.callTextR_eq, Spec.resultTextR_eq]); (try rfl); done)
  | (delta _root_.Impl.preparePartKR _root_.Impl.preparePartKR._unary _root_.Impl.preparePartK _root_.Impl.preparePartK._unary; (try simp only [Spec.callTextR_eq, Spec.resultTextR_eq]); (try rfl); done)

open Spec in
def prepareKR (hk : Nat → String) (p : Profile) (u : Option String) (c : Conversation)
    (ids : String → String) : List (Nat × Turn) :=
  (indexedR c.turns).filterMap fun (k, t) =>
    let ps := t.parts.filterMap fun x => (preparePartKR hk p u k t x).map (renamePart ids)
    if ps.isEmpty then none else some (k, { t with parts := ps })

theorem prepareKR_eq : @_root_.Impl.prepareKR = @_root_.Impl.prepareK := by
  first
  | (delta _root_.Impl.prepareKR; (try simp only [Impl.preparePartKR_eq, Spec.indexedR_eq]); (try rfl); done)
  | (delta _root_.Impl.prepareKR _root_.Impl.prepareK; (try simp only [Impl.preparePartKR_eq, Spec.indexedR_eq]); (try rfl); done)
  | (delta _root_.Impl.prepareKR _root_.Impl.prepareKR._f _root_.Impl.prepareK _root_.Impl.prepareK._f; (try simp only [Impl.preparePartKR_eq, Spec.indexedR_eq]); (try rfl); done)
  | (delta _root_.Impl.prepareKR _root_.Impl.prepareKR._unary _root_.Impl.prepareK _root_.Impl.prepareK._unary; (try simp only [Impl.preparePartKR_eq, Spec.indexedR_eq]); (try rfl); done)

def requestSizeBR (req : Spec.NativeRequest) : Nat := (Impl.Json.compactBR req.body).utf8ByteSize

theorem requestSizeBR_eq : @_root_.Impl.requestSizeBR = @_root_.Impl.requestSizeB := by
  first
  | (delta _root_.Impl.requestSizeBR; (try simp only [Impl.Json.compactBR_eq]); (try rfl); done)
  | (delta _root_.Impl.requestSizeBR _root_.Impl.requestSizeB; (try simp only [Impl.Json.compactBR_eq]); (try rfl); done)
  | (delta _root_.Impl.requestSizeBR _root_.Impl.requestSizeBR._f _root_.Impl.requestSizeB _root_.Impl.requestSizeB._f; (try simp only [Impl.Json.compactBR_eq]); (try rfl); done)
  | (delta _root_.Impl.requestSizeBR _root_.Impl.requestSizeBR._unary _root_.Impl.requestSizeB _root_.Impl.requestSizeB._unary; (try simp only [Impl.Json.compactBR_eq]); (try rfl); done)

end Impl
