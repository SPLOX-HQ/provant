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
import Impl.Mirror.Gateway
import Impl.Prim.Lenient
import Impl.Mirror.Client
import Impl.Prim.Client
import Impl.Mirror.ClientB
import Impl.Prim.Routed
import Impl.Mirror.RoutedB
import Impl.Mirror.StreamCore
import Impl.Prim.StreamCore
import Impl.Mirror.StreamCoreB
import Impl.Mirror.StreamEvents
import Impl.Prim.StreamEvents
import Impl.Mirror.StreamEventsB
import Impl.Mirror.Stream
import Impl.Prim.Stream
import Impl.Mirror.StreamB
import Impl.Mirror.Config
import Impl.Prim.Config
import Impl.Mirror.ConfigB
import Impl.Mirror.Usage
import Impl.Mirror.Router
import Impl.Mirror.Billing
import Impl.Prim.Billing
import Impl.Mirror.BillingB
import Impl.Mirror.Embeddings

/-
Impl.Mirror.Answer: the definitions of Spec.Answer that reach a recursion whose depth grows with the
input, written again on loops. Each `f` is here as `fR`, which calls the R versions (the loops
themselves are in Impl/Prim and Impl/PrimI), and `fR_eq : @fR = @f` proves the two equal. Maintained
by hand: a change of `f` needs the same change here, and the proof fails until it is made.

`meteredAnswerR` is more than a copy: it reads a whole answer once (`Billing.answerBodyR`), and
meters it and tells an embeddings answer from that one reading (`Billing.meteredA`,
`Billing.isEmbA`, Impl/Prim/Billing.lean, as `charge` does), where the specification reads a
streamed answer three times (`Usage.ofResponse` and `answerBody` in `metered`, `answerBody` again in
`isEmbeddings`). `meteredAnswerR_eq` follows from `meteredA_eq` and `isEmbA_eq`.
-/

namespace Spec

namespace Answer

open Json _root_.Spec.Stream

def meterBodyR (st : StreamState) : Json :=
  match st.setup.profile.module with
  | .anthropic _ => if st.refusal.isSome then objOfR [] else .obj st.reported
  | .gemini _ =>
    match st.reported.get? "promptFeedback" with
    | some f => objOfR [("promptFeedback", f)]
    | none => .obj st.reported
  | _ => .obj st.reported

theorem meterBodyR_eq : @_root_.Spec.Answer.meterBodyR = @_root_.Spec.Answer.meterBody := by
  first
  | (delta _root_.Spec.Answer.meterBodyR; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Answer.meterBodyR _root_.Spec.Answer.meterBody; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Answer.meterBodyR _root_.Spec.Answer.meterBodyR._f _root_.Spec.Answer.meterBody _root_.Spec.Answer.meterBody._f; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Answer.meterBodyR _root_.Spec.Answer.meterBodyR._unary _root_.Spec.Answer.meterBody _root_.Spec.Answer.meterBody._unary; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)

def usageReadR (st : StreamState) : UsageRead :=
  match Usage.ofBodyR st.setup.profile.module (meterBodyR st) with
  | .ok u => ⟨some (inputOf u), if st.phase = .completed then some (outputOf u) else none⟩
  | .error _ => ⟨none, none⟩

theorem usageReadR_eq : @_root_.Spec.Answer.usageReadR = @_root_.Spec.Answer.usageRead := by
  first
  | (delta _root_.Spec.Answer.usageReadR; (try simp only [Spec.Answer.meterBodyR_eq, Spec.Usage.ofBodyR_eq]); (try rfl); done)
  | (delta _root_.Spec.Answer.usageReadR _root_.Spec.Answer.usageRead; (try simp only [Spec.Answer.meterBodyR_eq, Spec.Usage.ofBodyR_eq]); (try rfl); done)
  | (delta _root_.Spec.Answer.usageReadR _root_.Spec.Answer.usageReadR._f _root_.Spec.Answer.usageRead _root_.Spec.Answer.usageRead._f; (try simp only [Spec.Answer.meterBodyR_eq, Spec.Usage.ofBodyR_eq]); (try rfl); done)
  | (delta _root_.Spec.Answer.usageReadR _root_.Spec.Answer.usageReadR._unary _root_.Spec.Answer.usageRead _root_.Spec.Answer.usageRead._unary; (try simp only [Spec.Answer.meterBodyR_eq, Spec.Usage.ofBodyR_eq]); (try rfl); done)

def reportR (st : StreamState) : StreamReport :=
  let m := st.setup.profile.module
  ⟨usageReadR st, Billing.imagesR m (meterBodyR st), Billing.toolCallsR m (meterBodyR st), st.forwarded, st.phase⟩

theorem reportR_eq : @_root_.Spec.Answer.reportR = @_root_.Spec.Answer.report := by
  first
  | (delta _root_.Spec.Answer.reportR; (try simp only [Spec.Answer.meterBodyR_eq, Spec.Answer.usageReadR_eq, Spec.Billing.imagesR_eq, Spec.Billing.toolCallsR_eq]); (try rfl); done)
  | (delta _root_.Spec.Answer.reportR _root_.Spec.Answer.report; (try simp only [Spec.Answer.meterBodyR_eq, Spec.Answer.usageReadR_eq, Spec.Billing.imagesR_eq, Spec.Billing.toolCallsR_eq]); (try rfl); done)
  | (delta _root_.Spec.Answer.reportR _root_.Spec.Answer.reportR._f _root_.Spec.Answer.report _root_.Spec.Answer.report._f; (try simp only [Spec.Answer.meterBodyR_eq, Spec.Answer.usageReadR_eq, Spec.Billing.imagesR_eq, Spec.Billing.toolCallsR_eq]); (try rfl); done)
  | (delta _root_.Spec.Answer.reportR _root_.Spec.Answer.reportR._unary _root_.Spec.Answer.report _root_.Spec.Answer.report._unary; (try simp only [Spec.Answer.meterBodyR_eq, Spec.Answer.usageReadR_eq, Spec.Billing.imagesR_eq, Spec.Billing.toolCallsR_eq]); (try rfl); done)

def wholeEndR (m : Module) (s : StreamInput) : StreamState :=
  let (st, _, f) := coreRunR m s
  if f.isSome then broke st else
  let su := coreSetup m
  match rawR st with
  | .error _ => broke st
  | .ok r =>
    match finishR su.profile su.conversation none r with
    | .error _ => broke st
    | .ok r =>
      match restR su.profile su.conversation st r with
      | none => broke st
      | some ds => { st with phase := .completed, forwarded := st.forwarded + (ds.map Delta.bytes).sumR }

theorem wholeEndR_eq : @_root_.Spec.Answer.wholeEndR = @_root_.Spec.Answer.wholeEnd := by
  first
  | (delta _root_.Spec.Answer.wholeEndR; (try simp only [List.sumR_eq, Spec.Stream.coreRunR_eq, Spec.Stream.rawR_eq, Spec.Stream.restR_eq, Spec.finishR_eq]); (try rfl); done)
  | (delta _root_.Spec.Answer.wholeEndR _root_.Spec.Answer.wholeEnd; (try simp only [List.sumR_eq, Spec.Stream.coreRunR_eq, Spec.Stream.rawR_eq, Spec.Stream.restR_eq, Spec.finishR_eq]); (try rfl); done)
  | (delta _root_.Spec.Answer.wholeEndR _root_.Spec.Answer.wholeEndR._f _root_.Spec.Answer.wholeEnd _root_.Spec.Answer.wholeEnd._f; (try simp only [List.sumR_eq, Spec.Stream.coreRunR_eq, Spec.Stream.rawR_eq, Spec.Stream.restR_eq, Spec.finishR_eq]); (try rfl); done)
  | (delta _root_.Spec.Answer.wholeEndR _root_.Spec.Answer.wholeEndR._unary _root_.Spec.Answer.wholeEnd _root_.Spec.Answer.wholeEnd._unary; (try simp only [List.sumR_eq, Spec.Stream.coreRunR_eq, Spec.Stream.rawR_eq, Spec.Stream.restR_eq, Spec.finishR_eq]); (try rfl); done)

def textBytesR (req : Json) : Nat :=
  ((Features.messagesR req).map Features.textBytesR).sumR
    + (((((req.field? "input").bind Embeddings.inputOfR).getD ([], [])).1).map String.utf8ByteSize).sumR

theorem textBytesR_eq : @_root_.Spec.Answer.textBytesR = @_root_.Spec.Answer.textBytes := by
  first
  | (delta _root_.Spec.Answer.textBytesR; (try simp only [List.sumR_eq, Spec.Embeddings.inputOfR_eq, Spec.Features.messagesR_eq, Spec.Features.textBytesR_eq]); (try rfl); done)
  | (delta _root_.Spec.Answer.textBytesR _root_.Spec.Answer.textBytes; (try simp only [List.sumR_eq, Spec.Embeddings.inputOfR_eq, Spec.Features.messagesR_eq, Spec.Features.textBytesR_eq]); (try rfl); done)
  | (delta _root_.Spec.Answer.textBytesR _root_.Spec.Answer.textBytesR._f _root_.Spec.Answer.textBytes _root_.Spec.Answer.textBytes._f; (try simp only [List.sumR_eq, Spec.Embeddings.inputOfR_eq, Spec.Features.messagesR_eq, Spec.Features.textBytesR_eq]); (try rfl); done)
  | (delta _root_.Spec.Answer.textBytesR _root_.Spec.Answer.textBytesR._unary _root_.Spec.Answer.textBytes _root_.Spec.Answer.textBytes._unary; (try simp only [List.sumR_eq, Spec.Embeddings.inputOfR_eq, Spec.Features.messagesR_eq, Spec.Features.textBytesR_eq]); (try rfl); done)

def contentBytesR : Reply → Nat
  | .turn t _ _ => (t.parts.map fun x => match x.common with
      | .text s | .reasoning s => s.utf8ByteSize
      | .toolCall _ n a => n.utf8ByteSize + (Json.obj a).compactR.utf8ByteSize
      | _ => 0).sumR
  | .refused .. => 0

theorem contentBytesR_eq : @_root_.Spec.Answer.contentBytesR = @_root_.Spec.Answer.contentBytes := by
  first
  | (delta _root_.Spec.Answer.contentBytesR; (try simp only [List.sumR_eq, Spec.Json.compactR_eq]); (try rfl); done)
  | (delta _root_.Spec.Answer.contentBytesR _root_.Spec.Answer.contentBytes; (try simp only [List.sumR_eq, Spec.Json.compactR_eq]); (try rfl); done)
  | (delta _root_.Spec.Answer.contentBytesR _root_.Spec.Answer.contentBytesR._f _root_.Spec.Answer.contentBytes _root_.Spec.Answer.contentBytes._f; (try simp only [List.sumR_eq, Spec.Json.compactR_eq]); (try rfl); done)
  | (delta _root_.Spec.Answer.contentBytesR _root_.Spec.Answer.contentBytesR._unary _root_.Spec.Answer.contentBytes _root_.Spec.Answer.contentBytes._unary; (try simp only [List.sumR_eq, Spec.Json.compactR_eq]); (try rfl); done)

def ofReportR (m : ModelCfg) (req : Json) (r : StreamReport) : Except UsageError (Metered × Bool × Estimated) :=
  if r.phase = .failed then .error .noAnswer else
  let i : InputTokens := r.usage.input.getD ⟨tokens m.bytesPerToken (textBytesR req), 0, 0⟩
  let o : OutputTokens := r.usage.output.getD ⟨outputTokens m.bytesPerToken req r.forwarded, 0⟩
  .ok (⟨⟨i.input, i.cacheRead, i.cacheWrite, o.output, o.reasoning⟩, r.images, Ratio.zero, r.toolCalls⟩,
       false, ⟨r.usage.input.isNone, r.usage.output.isNone⟩)

theorem ofReportR_eq : @_root_.Spec.Answer.ofReportR = @_root_.Spec.Answer.ofReport := by
  first
  | (delta _root_.Spec.Answer.ofReportR; (try simp only [Spec.Answer.textBytesR_eq]); (try rfl); done)
  | (delta _root_.Spec.Answer.ofReportR _root_.Spec.Answer.ofReport; (try simp only [Spec.Answer.textBytesR_eq]); (try rfl); done)
  | (delta _root_.Spec.Answer.ofReportR _root_.Spec.Answer.ofReportR._f _root_.Spec.Answer.ofReport _root_.Spec.Answer.ofReport._f; (try simp only [Spec.Answer.textBytesR_eq]); (try rfl); done)
  | (delta _root_.Spec.Answer.ofReportR _root_.Spec.Answer.ofReportR._unary _root_.Spec.Answer.ofReport _root_.Spec.Answer.ofReport._unary; (try simp only [Spec.Answer.textBytesR_eq]); (try rfl); done)

def embeddingsShapeR (b : Json) : Bool :=
  b.getStr "object" = some "list" && (b.getArrR "data").isSome

theorem embeddingsShapeR_eq : @_root_.Spec.Answer.embeddingsShapeR = @_root_.Spec.Answer.embeddingsShape := by
  first
  | (delta _root_.Spec.Answer.embeddingsShapeR; (try simp only [Spec.Json.getArrR_eq]); (try rfl); done)
  | (delta _root_.Spec.Answer.embeddingsShapeR _root_.Spec.Answer.embeddingsShape; (try simp only [Spec.Json.getArrR_eq]); (try rfl); done)
  | (delta _root_.Spec.Answer.embeddingsShapeR _root_.Spec.Answer.embeddingsShapeR._f _root_.Spec.Answer.embeddingsShape _root_.Spec.Answer.embeddingsShape._f; (try simp only [Spec.Json.getArrR_eq]); (try rfl); done)
  | (delta _root_.Spec.Answer.embeddingsShapeR _root_.Spec.Answer.embeddingsShapeR._unary _root_.Spec.Answer.embeddingsShape _root_.Spec.Answer.embeddingsShape._unary; (try simp only [Spec.Json.getArrR_eq]); (try rfl); done)

def meteredAnswerR (q : AnswerQuery) (mod : Module) (m : ModelCfg) : Except UsageError (Metered × Bool × Estimated) :=
  match q.answer with
  | .stream r => ofReportR m q.request r
  | .whole x =>
    let ab := Billing.answerBodyR mod x
    match Billing.meteredA mod ab with
    | .ok y => .ok (y, Billing.isEmbA ab, ⟨false, false⟩)
    | .error _ =>
      match x with
      | .body b =>
        let f := match (wireR mod).decode mod (stripEnvelopeR b) with
          | .ok r => contentBytesR r
          | .error _ => 0
        .ok (⟨⟨tokens m.bytesPerToken (textBytesR q.request), 0, 0, outputTokens m.bytesPerToken q.request f, 0⟩,
              Billing.imagesR mod b, Ratio.zero, Billing.toolCallsR mod b⟩,
             m.capabilities.embeddings && embeddingsShapeR b, ⟨true, true⟩)
      | .stream s => ofReportR m q.request (reportR (wholeEndR mod s))
      | .failed _ | .transport _ => .error .noAnswer

/-- By hand (answer-once): `metered` and `isEmbeddings` of the answer read once
(`Billing.meteredA_eq`, `Billing.isEmbA_eq`). -/
theorem meteredAnswerR_eq : @_root_.Spec.Answer.meteredAnswerR = @_root_.Spec.Answer.meteredAnswer := by
  funext q mod m
  simp only [meteredAnswerR, meteredAnswer, Billing.meteredA_eq, Billing.isEmbA_eq,
    Spec.Answer.contentBytesR_eq, Spec.Answer.embeddingsShapeR_eq, Spec.Answer.ofReportR_eq,
    Spec.Answer.reportR_eq, Spec.Answer.textBytesR_eq, Spec.Answer.wholeEndR_eq, Spec.Billing.imagesR_eq,
    Spec.Billing.toolCallsR_eq, Spec.stripEnvelopeR_eq, Spec.wireR_eq]
  rfl

def chargeAnswerObsR (c : Config) (b : Billing) (q : AnswerQuery) : Obs :=
  let c := c.basis
  match c.checkR with
  | some e => .invalidConfig e
  | none =>
    match Billing.check c b with
    | some e => .invalidBilling e
    | none => Billing.recordOf c b q.user q.route q.deployment q.requestId q.time q.labels (meteredAnswerR q)

theorem chargeAnswerObsR_eq : @_root_.Spec.Answer.chargeAnswerObsR = @_root_.Spec.Answer.chargeAnswerObs := by
  first
  | (delta _root_.Spec.Answer.chargeAnswerObsR; (try simp only [Spec.Answer.meteredAnswerR_eq, Spec.Config.checkR_eq]); (try rfl); done)
  | (delta _root_.Spec.Answer.chargeAnswerObsR _root_.Spec.Answer.chargeAnswerObs; (try simp only [Spec.Answer.meteredAnswerR_eq, Spec.Config.checkR_eq]); (try rfl); done)
  | (delta _root_.Spec.Answer.chargeAnswerObsR _root_.Spec.Answer.chargeAnswerObsR._f _root_.Spec.Answer.chargeAnswerObs _root_.Spec.Answer.chargeAnswerObs._f; (try simp only [Spec.Answer.meteredAnswerR_eq, Spec.Config.checkR_eq]); (try rfl); done)
  | (delta _root_.Spec.Answer.chargeAnswerObsR _root_.Spec.Answer.chargeAnswerObsR._unary _root_.Spec.Answer.chargeAnswerObs _root_.Spec.Answer.chargeAnswerObs._unary; (try simp only [Spec.Answer.meteredAnswerR_eq, Spec.Config.checkR_eq]); (try rfl); done)

end Answer

end Spec
