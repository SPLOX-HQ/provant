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
import Impl.MirrorI.Router

/-
Impl.MirrorI.Answer: the definitions of Impl.Answer that reach a recursion whose depth grows with
the input, written again on loops. Each `f` is here as `fR`, which calls the R versions (the loops
themselves are in Impl/Prim and Impl/PrimI), and `fR_eq : @fR = @f` proves the two equal. Maintained
by hand: a change of `f` needs the same change here, and the proof fails until it is made.
-/

namespace Impl

open Spec

def streamReportR (st : StreamState) : StreamReport := Answer.reportR st

theorem streamReportR_eq : @_root_.Impl.streamReportR = @_root_.Impl.streamReport := by
  first
  | (delta _root_.Impl.streamReportR; (try simp only [Spec.Answer.reportR_eq]); (try rfl); done)
  | (delta _root_.Impl.streamReportR _root_.Impl.streamReport; (try simp only [Spec.Answer.reportR_eq]); (try rfl); done)
  | (delta _root_.Impl.streamReportR _root_.Impl.streamReportR._f _root_.Impl.streamReport _root_.Impl.streamReport._f; (try simp only [Spec.Answer.reportR_eq]); (try rfl); done)
  | (delta _root_.Impl.streamReportR _root_.Impl.streamReportR._unary _root_.Impl.streamReport _root_.Impl.streamReport._unary; (try simp only [Spec.Answer.reportR_eq]); (try rfl); done)

def chargeAnswerR (c : Config) (b : Billing) (q : AnswerQuery) : Obs :=
  let c := c.basis
  match checkFastR c with
  | some e => .invalidConfig e
  | none =>
    match BillingCheck.checkFastB c b with
    | some e => .invalidBilling e
    | none => Billing.recordOf c b q.user q.route q.deployment q.requestId q.time q.labels (Answer.meteredAnswerR q)

theorem chargeAnswerR_eq : @_root_.Impl.chargeAnswerR = @_root_.Impl.chargeAnswer := by
  first
  | (delta _root_.Impl.chargeAnswerR; (try simp only [Impl.checkFastR_eq, Spec.Answer.meteredAnswerR_eq]); (try rfl); done)
  | (delta _root_.Impl.chargeAnswerR _root_.Impl.chargeAnswer; (try simp only [Impl.checkFastR_eq, Spec.Answer.meteredAnswerR_eq]); (try rfl); done)
  | (delta _root_.Impl.chargeAnswerR _root_.Impl.chargeAnswerR._f _root_.Impl.chargeAnswer _root_.Impl.chargeAnswer._f; (try simp only [Impl.checkFastR_eq, Spec.Answer.meteredAnswerR_eq]); (try rfl); done)
  | (delta _root_.Impl.chargeAnswerR _root_.Impl.chargeAnswerR._unary _root_.Impl.chargeAnswer _root_.Impl.chargeAnswer._unary; (try simp only [Impl.checkFastR_eq, Spec.Answer.meteredAnswerR_eq]); (try rfl); done)

def chargeAnswerHR (h : Handle) (q : AnswerQuery) : Obs :=
  match h.billing with
  | some bl => Billing.recordOf h.basis bl q.user q.route q.deployment q.requestId q.time q.labels
      (Answer.meteredAnswerR q)
  | none => .noBilling

theorem chargeAnswerHR_eq : @_root_.Impl.chargeAnswerHR = @_root_.Impl.chargeAnswerH := by
  first
  | (delta _root_.Impl.chargeAnswerHR; (try simp only [Spec.Answer.meteredAnswerR_eq]); (try rfl); done)
  | (delta _root_.Impl.chargeAnswerHR _root_.Impl.chargeAnswerH; (try simp only [Spec.Answer.meteredAnswerR_eq]); (try rfl); done)
  | (delta _root_.Impl.chargeAnswerHR _root_.Impl.chargeAnswerHR._f _root_.Impl.chargeAnswerH _root_.Impl.chargeAnswerH._f; (try simp only [Spec.Answer.meteredAnswerR_eq]); (try rfl); done)
  | (delta _root_.Impl.chargeAnswerHR _root_.Impl.chargeAnswerHR._unary _root_.Impl.chargeAnswerH _root_.Impl.chargeAnswerH._unary; (try simp only [Spec.Answer.meteredAnswerR_eq]); (try rfl); done)

end Impl
