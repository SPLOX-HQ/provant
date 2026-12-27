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

/-
Impl.MirrorI.Decode: the definitions of Impl.Decode that reach a recursion whose depth grows with
the input, written again on loops. Each `f` is here as `fR`, which calls the R versions (the loops
themselves are in Impl/Prim and Impl/PrimI), and `fR_eq : @fR = @f` proves the two equal. Maintained
by hand: a change of `f` needs the same change here, and the proof fails until it is made.
-/

namespace Impl

open Spec in
/-- `Spec.finish` on `issuerWith P`. -/
def finishWithR (P : Spec.Conversation → Nat → String) (p : Profile) (c : Conversation) (u : Option String) :
    Reply → Except NeutralError Reply
  | .turn t r us =>
    let ps := (indexedR t.parts).filterMap
      (finishPart (issuerWith P p c u) c.turns.length (idMapR c (wireR p.module).idOk))
    if ps = [] ∧ (r = .other ∨ r = .toolUse) then .error (malformed p "a turn with no part")
    else .ok (.turn ⟨.assistant, ps⟩ r us)
  | .refused why code => .ok (.refused why (if p.hideProvider then none else code))

theorem finishWithR_eq : @_root_.Impl.finishWithR = @_root_.Impl.finishWith := by
  first
  | (delta _root_.Impl.finishWithR; (try simp only [Spec.idMapR_eq, Spec.indexedR_eq, Spec.wireR_eq]); (try rfl); done)
  | (delta _root_.Impl.finishWithR _root_.Impl.finishWith; (try simp only [Spec.idMapR_eq, Spec.indexedR_eq, Spec.wireR_eq]); (try rfl); done)
  | (delta _root_.Impl.finishWithR _root_.Impl.finishWithR._f _root_.Impl.finishWith _root_.Impl.finishWith._f; (try simp only [Spec.idMapR_eq, Spec.indexedR_eq, Spec.wireR_eq]); (try rfl); done)
  | (delta _root_.Impl.finishWithR _root_.Impl.finishWithR._unary _root_.Impl.finishWith _root_.Impl.finishWith._unary; (try simp only [Spec.idMapR_eq, Spec.indexedR_eq, Spec.wireR_eq]); (try rfl); done)

open Spec in
/-- `Spec.decode` on `finishWith P`; the usage the client is shown (`clientUsage`). -/
def decodeWithR (P : Spec.Conversation → Nat → String) (p : Profile) (c : Conversation) (u : Option String)
    (r : Json) : Except NeutralError Reply :=
  match (wireR p.module).decode p.module (stripEnvelopeR r) with
  | .error f => .error (f.errorR p)
  | .ok x => (finishWithR P p c u x).map (·.withUsage (clientUsageR p.module (stripEnvelopeR r)))

theorem decodeWithR_eq : @_root_.Impl.decodeWithR = @_root_.Impl.decodeWith := by
  first
  | (delta _root_.Impl.decodeWithR; (try simp only [Impl.finishWithR_eq, Spec.Fail.errorR_eq, Spec.clientUsageR_eq, Spec.stripEnvelopeR_eq, Spec.wireR_eq]); (try rfl); done)
  | (delta _root_.Impl.decodeWithR _root_.Impl.decodeWith; (try simp only [Impl.finishWithR_eq, Spec.Fail.errorR_eq, Spec.clientUsageR_eq, Spec.stripEnvelopeR_eq, Spec.wireR_eq]); (try rfl); done)
  | (delta _root_.Impl.decodeWithR _root_.Impl.decodeWithR._f _root_.Impl.decodeWith _root_.Impl.decodeWith._f; (try simp only [Impl.finishWithR_eq, Spec.Fail.errorR_eq, Spec.clientUsageR_eq, Spec.stripEnvelopeR_eq, Spec.wireR_eq]); (try rfl); done)
  | (delta _root_.Impl.decodeWithR _root_.Impl.decodeWithR._unary _root_.Impl.decodeWith _root_.Impl.decodeWith._unary; (try simp only [Impl.finishWithR_eq, Spec.Fail.errorR_eq, Spec.clientUsageR_eq, Spec.stripEnvelopeR_eq, Spec.wireR_eq]); (try rfl); done)

open Spec in
/-- `Spec.decodeStream` on `decodeWith P`. -/
def decodeStreamWithR (P : Spec.Conversation → Nat → String) (p : Profile) (c : Conversation) (u : Option String)
    (st : StreamInput) : Except NeutralError Reply :=
  match (wireR p.module).events p.module (joined st) with
  | .error f => .error (f.errorR p)
  | .ok evs =>
    match (wireR p.module).assemble p.module evs with
    | .error f => .error (f.errorR p)
    | .ok body => decodeWithR P p c u body

theorem decodeStreamWithR_eq : @_root_.Impl.decodeStreamWithR = @_root_.Impl.decodeStreamWith := by
  first
  | (delta _root_.Impl.decodeStreamWithR; (try simp only [Impl.decodeWithR_eq, Spec.Fail.errorR_eq, Spec.wireR_eq]); (try rfl); done)
  | (delta _root_.Impl.decodeStreamWithR _root_.Impl.decodeStreamWith; (try simp only [Impl.decodeWithR_eq, Spec.Fail.errorR_eq, Spec.wireR_eq]); (try rfl); done)
  | (delta _root_.Impl.decodeStreamWithR _root_.Impl.decodeStreamWithR._f _root_.Impl.decodeStreamWith _root_.Impl.decodeStreamWith._f; (try simp only [Impl.decodeWithR_eq, Spec.Fail.errorR_eq, Spec.wireR_eq]); (try rfl); done)
  | (delta _root_.Impl.decodeStreamWithR _root_.Impl.decodeStreamWithR._unary _root_.Impl.decodeStreamWith _root_.Impl.decodeStreamWith._unary; (try simp only [Impl.decodeWithR_eq, Spec.Fail.errorR_eq, Spec.wireR_eq]); (try rfl); done)

def decodeR (p : Spec.Profile) (c : Spec.Conversation) (u : Option String) (r : Spec.Json) :
    Except Spec.NeutralError Spec.Reply :=
  decodeWithR Impl.Seal.hashDigest p c u r

theorem decodeR_eq : @_root_.Impl.decodeR = @_root_.Impl.decode := by
  first
  | (delta _root_.Impl.decodeR; (try simp only [Impl.decodeWithR_eq]); (try rfl); done)
  | (delta _root_.Impl.decodeR _root_.Impl.decode; (try simp only [Impl.decodeWithR_eq]); (try rfl); done)
  | (delta _root_.Impl.decodeR _root_.Impl.decodeR._f _root_.Impl.decode _root_.Impl.decode._f; (try simp only [Impl.decodeWithR_eq]); (try rfl); done)
  | (delta _root_.Impl.decodeR _root_.Impl.decodeR._unary _root_.Impl.decode _root_.Impl.decode._unary; (try simp only [Impl.decodeWithR_eq]); (try rfl); done)

def decodeStreamR (p : Spec.Profile) (c : Spec.Conversation) (u : Option String)
    (st : Spec.StreamInput) : Except Spec.NeutralError Spec.Reply :=
  decodeStreamWithR Impl.Seal.hashDigest p c u st

theorem decodeStreamR_eq : @_root_.Impl.decodeStreamR = @_root_.Impl.decodeStream := by
  first
  | (delta _root_.Impl.decodeStreamR; (try simp only [Impl.decodeStreamWithR_eq]); (try rfl); done)
  | (delta _root_.Impl.decodeStreamR _root_.Impl.decodeStream; (try simp only [Impl.decodeStreamWithR_eq]); (try rfl); done)
  | (delta _root_.Impl.decodeStreamR _root_.Impl.decodeStreamR._f _root_.Impl.decodeStream _root_.Impl.decodeStream._f; (try simp only [Impl.decodeStreamWithR_eq]); (try rfl); done)
  | (delta _root_.Impl.decodeStreamR _root_.Impl.decodeStreamR._unary _root_.Impl.decodeStream _root_.Impl.decodeStream._unary; (try simp only [Impl.decodeStreamWithR_eq]); (try rfl); done)

def mapErrorR (p : Spec.Profile) (e : Spec.NativeError) : Spec.NeutralError :=
  Spec.mapErrorR p e

theorem mapErrorR_eq : @_root_.Impl.mapErrorR = @_root_.Impl.mapError := by
  first
  | (delta _root_.Impl.mapErrorR; (try simp only [Spec.mapErrorR_eq]); (try rfl); done)
  | (delta _root_.Impl.mapErrorR _root_.Impl.mapError; (try simp only [Spec.mapErrorR_eq]); (try rfl); done)
  | (delta _root_.Impl.mapErrorR _root_.Impl.mapErrorR._f _root_.Impl.mapError _root_.Impl.mapError._f; (try simp only [Spec.mapErrorR_eq]); (try rfl); done)
  | (delta _root_.Impl.mapErrorR _root_.Impl.mapErrorR._unary _root_.Impl.mapError _root_.Impl.mapError._unary; (try simp only [Spec.mapErrorR_eq]); (try rfl); done)

end Impl
