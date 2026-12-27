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

/-
Impl.Mirror.Top: the definitions of Spec that reach a recursion whose depth grows with the input,
written again on loops. Each `f` is here as `fR`, which calls the R versions (the loops themselves
are in Impl/Prim and Impl/PrimI), and `fR_eq : @fR = @f` proves the two equal. Maintained by hand: a
change of `f` needs the same change here, and the proof fails until it is made.
-/

namespace Spec

def readClientR (p : Profile) (j : Json) : Except NeutralError (String × Conversation × Settings × List Nat) :=
  match Client.requestR j with
  | .error (rule, param) =>
    .error (if rule = unsupportedForTarget
      then gatewayError p .unsupportedFeature ErrorClass.unsupportedFeature.status rule (some param) none
      else gatewayError p .invalidRequest 400 rule (some param) none)
  | .ok (m, c, e, s, starts) =>
    let s := { s with effort := e.getD ((p.efforts.head?.map (·.1)).getD .none) }
    if c.turns = [] then .error (gatewayError p .invalidRequest 400 "no message after the system prompt" (some "messages") none)
    else .ok (m, c, s, starts)

theorem readClientR_eq : @_root_.Spec.readClientR = @_root_.Spec.readClient := by
  first
  | (delta _root_.Spec.readClientR; (try simp only [Spec.Client.requestR_eq]); (try rfl); done)
  | (delta _root_.Spec.readClientR _root_.Spec.readClient; (try simp only [Spec.Client.requestR_eq]); (try rfl); done)
  | (delta _root_.Spec.readClientR _root_.Spec.readClientR._f _root_.Spec.readClient _root_.Spec.readClient._f; (try simp only [Spec.Client.requestR_eq]); (try rfl); done)
  | (delta _root_.Spec.readClientR _root_.Spec.readClientR._unary _root_.Spec.readClient _root_.Spec.readClient._unary; (try simp only [Spec.Client.requestR_eq]); (try rfl); done)

def startObsR (p : Profile) (j : Json) (st : ReplyMeta) (route : Option String) : Obs :=
  match readClientR p (match route with | some _ => Routed.unrouteR j | none => j) with
  | .error e => .client (Client.errorReplyR e)
  | .ok (m, c, s, starts) =>
    match encodeR p c { s with stream := true } (clientPath starts) with
    | .error e => .client (Client.errorReplyR e)
    | .ok _ =>
      if p.module = .geminiInteractions then
        .client (Client.errorReplyR (gatewayError p .unsupportedFeature ErrorClass.unsupportedFeature.status
          "Interactions streams are not read as they arrive" (some "stream") none))
      else .streamed (Stream.initialR p c s m st route) [] none

theorem startObsR_eq : @_root_.Spec.startObsR = @_root_.Spec.startObs := by
  first
  | (delta _root_.Spec.startObsR; (try simp only [Spec.Client.errorReplyR_eq, Spec.Routed.unrouteR_eq, Spec.Stream.initialR_eq, Spec.encodeR_eq, Spec.readClientR_eq]); (try rfl); done)
  | (delta _root_.Spec.startObsR _root_.Spec.startObs; (try simp only [Spec.Client.errorReplyR_eq, Spec.Routed.unrouteR_eq, Spec.Stream.initialR_eq, Spec.encodeR_eq, Spec.readClientR_eq]); (try rfl); done)
  | (delta _root_.Spec.startObsR _root_.Spec.startObsR._f _root_.Spec.startObs _root_.Spec.startObs._f; (try simp only [Spec.Client.errorReplyR_eq, Spec.Routed.unrouteR_eq, Spec.Stream.initialR_eq, Spec.encodeR_eq, Spec.readClientR_eq]); (try rfl); done)
  | (delta _root_.Spec.startObsR _root_.Spec.startObsR._unary _root_.Spec.startObs _root_.Spec.startObs._unary; (try simp only [Spec.Client.errorReplyR_eq, Spec.Routed.unrouteR_eq, Spec.Stream.initialR_eq, Spec.encodeR_eq, Spec.readClientR_eq]); (try rfl); done)

def answerR : Input → Obs
  | .encode p c s =>
    match encodeR p c s with
    | .ok r => .request r
    | .error e => .error e
  | .decode p c r => ofReply (decodeR p c none r)
  | .decodeStream p c st => ofReply (Stream.decodeStreamR p c none st)
  | .mapError p e => .error (mapErrorR p e)
  | .chat p j =>
    match readClientR p j with
    | .error e => .client (Client.errorReplyR e)
    | .ok (_, c, s, starts) =>
      match encodeR p c s (clientPath starts) with
      | .ok r => .request r
      | .error e => .client (Client.errorReplyR e)
  | .reply p j st r =>
    match readClientR p j with
    | .error e => .client (Client.errorReplyR e)
    | .ok (m, c, s, _) =>
      match r with
      | .body b =>
        match decodeR p c s.endUser b with
        | .ok x => .client (Client.wholeR m st (bodyLogprobsR p b) x)
        | .error e => .client (Client.errorReplyR e)
      | .stream x =>
        .clientStream (Client.stream x.count
          (match Stream.decodeStreamR p c s.endUser x with
           | .ok y => Client.streamTextR m st s.streamUsage (Stream.streamLogprobsR p.module x) y
           | .error e => Client.eventR (Client.errorJsonR e)))
      | .failed e => .client (Client.errorReplyR (mapErrorR p e))
      | .transport f => .client (Client.errorReplyR (transportError p f))
  | .chatRouted p j | .chatRoutedH _ p j =>
    match readClientR p (Routed.unrouteR j) with
    | .error e => .client (Client.errorReplyR e)
    | .ok (_, c, s, starts) =>
      match encodeR p c s (clientPath starts) with
      | .ok r => .request r
      | .error e => .client (Client.errorReplyR e)
  | .replyRouted p j st r state | .replyRoutedH _ p j st r state =>
    match readClientR p (Routed.unrouteR j) with
    | .error e => .client (Client.errorReplyR e)
    | .ok (m, c, s, _) =>
      match r with
      | .body b =>
        match decodeR p c s.endUser b with
        | .ok x => .client (Routed.wholeR m st state (bodyLogprobsR p b) x)
        | .error e => .client (Client.errorReplyR e)
      | .stream x =>
        .clientStream (Client.stream x.count
          (match Stream.decodeStreamR p c s.endUser x with
           | .ok y => Routed.streamTextR m st s.streamUsage state (Stream.streamLogprobsR p.module x) y
           | .error e => Client.eventR (Client.errorJsonR e)))
      | .failed e => .client (Client.errorReplyR (mapErrorR p e))
      | .transport f => .client (Client.errorReplyR (transportError p f))
  | .route q => routeObsR { q with config := q.config.basis, random := q.random % 4294967296 }
  | .usage c d r => usageObsR c.basis d r
  | .explain c r props => explainObsR c.basis r props
  | .streamStart p j st route => startObsR p j st route
  | .streamFeed st b =>
    match st.wire with
    | .chat => let (st, ps, fb) := Stream.feedR st b; .streamed st ps fb
    | .responses _ _ => let (st, ps, fb) := Stream.Resp.feedR st b; .streamed st ps fb
  | .streamFinish st o =>
    match st.wire with
    | .chat => let (st, ps, fb) := Stream.closeR st o; .streamed st ps fb
    | .responses _ _ => let (st, ps, fb) := Stream.Resp.closeR st o; .streamed st ps fb
  | .admit q b => Billing.admitObsR q b
  | .charge c b q => Billing.chargeObsR c b q
  | .convert u x d =>
    if x.den = 0 then .ledgerError (.zeroDenominator "amount") else
    match Billing.convert u x d with
    | some y => .converted y
    | none => .notConvertible u
  | .windowOf k a n =>
    match Billing.windowOf k a n with
    | some (s, e) => .window s e
    | none => .noWindow
  | .ledgerStep c b s l e => Ledger.stepObsR c b s l e
  | .usageView c b u cs bal now => Ledger.viewObsR c b u cs bal now
  | .load c b => Handle.loadObsR c b
  | .routeH h q =>
    routeObsR { q.query h.config with config := h.config.basis, random := q.random % 4294967296 }
  | .admitH h q b =>
    match h.billing with
    | some bl => Billing.admitObsR (q.query h.config) (b.query bl)
    | none => .noBilling
  | .chargeH h q =>
    match h.billing with
    | some bl => Billing.chargeObsR h.config bl q
    | none => .noBilling
  | .ledgerStepH h s l e =>
    match h.billing with
    | some bl => Ledger.stepObsR h.config bl s l e
    | none => .noBilling
  | .usageViewH h u cs bal now =>
    match h.billing with
    | some bl => Ledger.viewObsR h.config bl u cs bal now
    | none => .noBilling
  | .usageH h d r => usageObsR h.config.basis d r
  | .explainH h r props => explainObsR h.config.basis r props
  | .report rows start stop g => Report.reportObsR rows start stop g
  | .reportMerge parts => Report.mergeObsR parts
  | .embeddingsRouted c d j => Embeddings.routedObsR c d j
  | .embeddingsRoutedH h d j => Embeddings.routedObsR h.config d j
  | .routeEmbeddings q => Embeddings.routeObsR q
  | .admitEmbeddings q b => Billing.admitObsR q b Embeddings.featuresR
  | .routeEmbeddingsH h q => Embeddings.routeObsR (q.query h.config)
  | .admitEmbeddingsH h q b =>
    match h.billing with
    | some bl => Billing.admitObsR (q.query h.config) (b.query bl) Embeddings.featuresR
    | none => .noBilling
  | .responsesRead j =>
    match ResponsesApi.readR j with
    | .ok c => .chatRequest c
    | .error e => .error e
  | .responsesReply r => .client (ResponsesApi.replyR r)
  | .streamStartAs w p j st route =>
    match w, startObsR p j st route with
    | .responses, .streamed st ps fb => .streamed { st with wire := .responses 0 none } ps fb
    | _, o => o
  | .dialectOf c d => Embeddings.dialectObsR c d
  | .dialectOfH h d => Embeddings.dialectObsR h.config d
  | .meterValue a u carry r => Meter.meterObs a u carry r
  | .streamReport st => .streamReported (Answer.reportR st)
  | .chargeAnswer c b q => Answer.chargeAnswerObsR c b q
  | .chargeAnswerH h q =>
    match h.billing with
    | some bl => Billing.recordOf h.basis bl q.user q.route q.deployment q.requestId q.time q.labels
        (Answer.meteredAnswerR q)
    | none => .noBilling

theorem answerR_eq : @_root_.Spec.answerR = @_root_.Spec.answer := by
  first
  | (delta _root_.Spec.answerR; (try simp only [Spec.Answer.chargeAnswerObsR_eq, Spec.Answer.meteredAnswerR_eq, Spec.Answer.reportR_eq, Spec.Billing.admitObsR_eq, Spec.Billing.chargeObsR_eq, Spec.Client.errorJsonR_eq, Spec.Client.errorReplyR_eq, Spec.Client.eventR_eq, Spec.Client.streamTextR_eq, Spec.Client.wholeR_eq, Spec.Embeddings.dialectObsR_eq, Spec.Embeddings.featuresR_eq, Spec.Embeddings.routeObsR_eq, Spec.Embeddings.routedObsR_eq, Spec.Handle.loadObsR_eq, Spec.Ledger.stepObsR_eq, Spec.Ledger.viewObsR_eq, Spec.Report.mergeObsR_eq, Spec.Report.reportObsR_eq, Spec.ResponsesApi.readR_eq, Spec.ResponsesApi.replyR_eq, Spec.Routed.streamTextR_eq, Spec.Routed.unrouteR_eq, Spec.Routed.wholeR_eq, Spec.Stream.Resp.closeR_eq, Spec.Stream.Resp.feedR_eq, Spec.Stream.closeR_eq, Spec.Stream.decodeStreamR_eq, Spec.Stream.feedR_eq, Spec.Stream.streamLogprobsR_eq, Spec.bodyLogprobsR_eq, Spec.decodeR_eq, Spec.encodeR_eq, Spec.explainObsR_eq, Spec.featuresR_eq, Spec.mapErrorR_eq, Spec.readClientR_eq, Spec.routeObsR_eq, Spec.startObsR_eq, Spec.usageObsR_eq]); (try rfl); done)
  | (delta _root_.Spec.answerR _root_.Spec.answer; (try simp only [Spec.Answer.chargeAnswerObsR_eq, Spec.Answer.meteredAnswerR_eq, Spec.Answer.reportR_eq, Spec.Billing.admitObsR_eq, Spec.Billing.chargeObsR_eq, Spec.Client.errorJsonR_eq, Spec.Client.errorReplyR_eq, Spec.Client.eventR_eq, Spec.Client.streamTextR_eq, Spec.Client.wholeR_eq, Spec.Embeddings.dialectObsR_eq, Spec.Embeddings.featuresR_eq, Spec.Embeddings.routeObsR_eq, Spec.Embeddings.routedObsR_eq, Spec.Handle.loadObsR_eq, Spec.Ledger.stepObsR_eq, Spec.Ledger.viewObsR_eq, Spec.Report.mergeObsR_eq, Spec.Report.reportObsR_eq, Spec.ResponsesApi.readR_eq, Spec.ResponsesApi.replyR_eq, Spec.Routed.streamTextR_eq, Spec.Routed.unrouteR_eq, Spec.Routed.wholeR_eq, Spec.Stream.Resp.closeR_eq, Spec.Stream.Resp.feedR_eq, Spec.Stream.closeR_eq, Spec.Stream.decodeStreamR_eq, Spec.Stream.feedR_eq, Spec.Stream.streamLogprobsR_eq, Spec.bodyLogprobsR_eq, Spec.decodeR_eq, Spec.encodeR_eq, Spec.explainObsR_eq, Spec.featuresR_eq, Spec.mapErrorR_eq, Spec.readClientR_eq, Spec.routeObsR_eq, Spec.startObsR_eq, Spec.usageObsR_eq]); (try rfl); done)
  | (delta _root_.Spec.answerR _root_.Spec.answerR._f _root_.Spec.answer _root_.Spec.answer._f; (try simp only [Spec.Answer.chargeAnswerObsR_eq, Spec.Answer.meteredAnswerR_eq, Spec.Answer.reportR_eq, Spec.Billing.admitObsR_eq, Spec.Billing.chargeObsR_eq, Spec.Client.errorJsonR_eq, Spec.Client.errorReplyR_eq, Spec.Client.eventR_eq, Spec.Client.streamTextR_eq, Spec.Client.wholeR_eq, Spec.Embeddings.dialectObsR_eq, Spec.Embeddings.featuresR_eq, Spec.Embeddings.routeObsR_eq, Spec.Embeddings.routedObsR_eq, Spec.Handle.loadObsR_eq, Spec.Ledger.stepObsR_eq, Spec.Ledger.viewObsR_eq, Spec.Report.mergeObsR_eq, Spec.Report.reportObsR_eq, Spec.ResponsesApi.readR_eq, Spec.ResponsesApi.replyR_eq, Spec.Routed.streamTextR_eq, Spec.Routed.unrouteR_eq, Spec.Routed.wholeR_eq, Spec.Stream.Resp.closeR_eq, Spec.Stream.Resp.feedR_eq, Spec.Stream.closeR_eq, Spec.Stream.decodeStreamR_eq, Spec.Stream.feedR_eq, Spec.Stream.streamLogprobsR_eq, Spec.bodyLogprobsR_eq, Spec.decodeR_eq, Spec.encodeR_eq, Spec.explainObsR_eq, Spec.featuresR_eq, Spec.mapErrorR_eq, Spec.readClientR_eq, Spec.routeObsR_eq, Spec.startObsR_eq, Spec.usageObsR_eq]); (try rfl); done)
  | (delta _root_.Spec.answerR _root_.Spec.answerR._unary _root_.Spec.answer _root_.Spec.answer._unary; (try simp only [Spec.Answer.chargeAnswerObsR_eq, Spec.Answer.meteredAnswerR_eq, Spec.Answer.reportR_eq, Spec.Billing.admitObsR_eq, Spec.Billing.chargeObsR_eq, Spec.Client.errorJsonR_eq, Spec.Client.errorReplyR_eq, Spec.Client.eventR_eq, Spec.Client.streamTextR_eq, Spec.Client.wholeR_eq, Spec.Embeddings.dialectObsR_eq, Spec.Embeddings.featuresR_eq, Spec.Embeddings.routeObsR_eq, Spec.Embeddings.routedObsR_eq, Spec.Handle.loadObsR_eq, Spec.Ledger.stepObsR_eq, Spec.Ledger.viewObsR_eq, Spec.Report.mergeObsR_eq, Spec.Report.reportObsR_eq, Spec.ResponsesApi.readR_eq, Spec.ResponsesApi.replyR_eq, Spec.Routed.streamTextR_eq, Spec.Routed.unrouteR_eq, Spec.Routed.wholeR_eq, Spec.Stream.Resp.closeR_eq, Spec.Stream.Resp.feedR_eq, Spec.Stream.closeR_eq, Spec.Stream.decodeStreamR_eq, Spec.Stream.feedR_eq, Spec.Stream.streamLogprobsR_eq, Spec.bodyLogprobsR_eq, Spec.decodeR_eq, Spec.encodeR_eq, Spec.explainObsR_eq, Spec.featuresR_eq, Spec.mapErrorR_eq, Spec.readClientR_eq, Spec.routeObsR_eq, Spec.startObsR_eq, Spec.usageObsR_eq]); (try rfl); done)

def specR : Forma.System Input Obs := fun i o =>
  ((∀ h, i.handle? = some h → h.MadeR) → o = answerR i) ∧ Unestimated i o

theorem specR_eq : @_root_.Spec.specR = @_root_.Spec.spec := by
  first
  | (delta _root_.Spec.specR; (try simp only [Spec.Handle.MadeR_eq, Spec.answerR_eq]); (try rfl); done)
  | (delta _root_.Spec.specR _root_.Spec.spec; (try simp only [Spec.Handle.MadeR_eq, Spec.answerR_eq]); (try rfl); done)
  | (delta _root_.Spec.specR _root_.Spec.specR._f _root_.Spec.spec _root_.Spec.spec._f; (try simp only [Spec.Handle.MadeR_eq, Spec.answerR_eq]); (try rfl); done)
  | (delta _root_.Spec.specR _root_.Spec.specR._unary _root_.Spec.spec _root_.Spec.spec._unary; (try simp only [Spec.Handle.MadeR_eq, Spec.answerR_eq]); (try rfl); done)

end Spec
