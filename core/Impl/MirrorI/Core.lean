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
import Impl.MirrorI.Encode
import Impl.PrimI.Encode
import Impl.MirrorI.EncodeB
import Impl.MirrorI.Decode
import Impl.MirrorI.Client
import Impl.MirrorI.Routed
import Impl.MirrorI.Router
import Impl.MirrorI.Usage
import Impl.MirrorI.Explain
import Impl.PrimI.Lines
import Impl.MirrorI.LinesB
import Impl.MirrorI.Stream
import Impl.MirrorI.Billing
import Impl.MirrorI.Ledger
import Impl.MirrorI.Handle
import Impl.MirrorI.Report
import Impl.MirrorI.Embeddings
import Impl.MirrorI.ResponsesApi
import Impl.MirrorI.Answer

/-
Impl.MirrorI.Core: the definitions of Impl.Core that reach a recursion whose depth grows with the
input, written again on loops. Each `f` is here as `fR`, which calls the R versions (the loops
themselves are in Impl/Prim and Impl/PrimI), and `fR_eq : @fR = @f` proves the two equal. Maintained
by hand: a change of `f` needs the same change here, and the proof fails until it is made.
-/

namespace Impl

def startR (p : Spec.Profile) (j : Spec.Json) (st : Spec.ReplyMeta) (route : Option String) : Spec.Obs :=
  match readClientR p (match route with | some _ => unrouteR j | none => j) with
  | .error e => .client (errorReplyR e)
  | .ok (m, c, s, starts) =>
    match encodeR p c { s with stream := true } (clientPath starts) with
    | .error e => .client (errorReplyR e)
    | .ok _ =>
      if p.module = .geminiInteractions then .client (errorReplyR (streamRefusal p))
      else .streamed (streamInitialR p c s m st route) [] none

theorem startR_eq : @_root_.Impl.startR = @_root_.Impl.start := by
  first
  | (delta _root_.Impl.startR; (try simp only [Impl.encodeR_eq, Impl.errorReplyR_eq, Impl.readClientR_eq, Impl.streamInitialR_eq, Impl.unrouteR_eq]); (try rfl); done)
  | (delta _root_.Impl.startR _root_.Impl.start; (try simp only [Impl.encodeR_eq, Impl.errorReplyR_eq, Impl.readClientR_eq, Impl.streamInitialR_eq, Impl.unrouteR_eq]); (try rfl); done)
  | (delta _root_.Impl.startR _root_.Impl.startR._f _root_.Impl.start _root_.Impl.start._f; (try simp only [Impl.encodeR_eq, Impl.errorReplyR_eq, Impl.readClientR_eq, Impl.streamInitialR_eq, Impl.unrouteR_eq]); (try rfl); done)
  | (delta _root_.Impl.startR _root_.Impl.startR._unary _root_.Impl.start _root_.Impl.start._unary; (try simp only [Impl.encodeR_eq, Impl.errorReplyR_eq, Impl.readClientR_eq, Impl.streamInitialR_eq, Impl.unrouteR_eq]); (try rfl); done)

def run0R : Spec.Input → Spec.Obs
  | .encode p c s =>
    match encodeR p c s Spec.Loc.path with
    | .ok r => .request r
    | .error e => .error e
  | .decode p c r => ofReply (decodeR p c none r)
  | .decodeStream p c st => ofReply (streamDecodeR p c none st)
  | .mapError p e => .error (mapErrorR p e)
  | .chat p j =>
    match readClientR p j with
    | .error e => .client (errorReplyR e)
    | .ok (_, c, s, starts) =>
      match encodeR p c s (clientPath starts) with
      | .ok r => .request r
      | .error e => .client (errorReplyR e)
  | .reply p j st r =>
    match readClientR p j with
    | .error e => .client (errorReplyR e)
    | .ok (m, c, s, _) =>
      match r with
      | .body b =>
        match decodeR p c s.endUser b with
        | .ok x => .client (wholeR m st (Spec.bodyLogprobsR p b) x)
        | .error e => .client (errorReplyR e)
      | .stream x =>
        .clientStream (streamPiecesR x.count m st s.streamUsage (streamLogprobsR p.module x) (streamDecodeR p c s.endUser x))
      | .failed e => .client (errorReplyR (mapErrorR p e))
      | .transport f => .client (errorReplyR (transportError p f))
  | .chatRouted p j | .chatRoutedH _ p j =>
    match readClientR p (unrouteR j) with
    | .error e => .client (errorReplyR e)
    | .ok (_, c, s, starts) =>
      match encodeR p c s (clientPath starts) with
      | .ok r => .request r
      | .error e => .client (errorReplyR e)
  | .replyRouted p j st r state | .replyRoutedH _ p j st r state =>
    match readClientR p (unrouteR j) with
    | .error e => .client (errorReplyR e)
    | .ok (m, c, s, _) =>
      match r with
      | .body b =>
        match decodeR p c s.endUser b with
        | .ok x => .client (routedWholeR m st state (Spec.bodyLogprobsR p b) x)
        | .error e => .client (errorReplyR e)
      | .stream x =>
        .clientStream (routedStreamR x.count m st s.streamUsage state (streamLogprobsR p.module x)
          (streamDecodeR p c s.endUser x))
      | .failed e => .client (errorReplyR (mapErrorR p e))
      | .transport f => .client (errorReplyR (transportError p f))
  | .route q => routeR q
  | .usage c d r => usageR c d r
  | .explain c r props => explainR c r props
  | .streamStart p j st route => startR p j st route
  | .streamFeed st b =>
    match st.wire with
    | .chat => let (st, ps, fb) := streamFeedR st b; .streamed st ps fb
    | .responses _ _ => let (st, ps, fb) := respFeedR st b; .streamed st ps fb
  | .streamFinish st o =>
    match st.wire with
    | .chat => let (st, ps, fb) := streamCloseR st o; .streamed st ps fb
    | .responses _ _ => let (st, ps, fb) := respCloseR st o; .streamed st ps fb
  | .admit q b => admitR q b
  | .charge c b q => chargeR c b q
  | .convert u x d => convert u x d
  | .windowOf k a n => windowOf k a n
  | .ledgerStep c b s l e => ledgerStepR c b s l e
  | .usageView c b u cs bal now => usageViewR c b u cs bal now
  | .load c b => loadR c b
  | .routeH h q => routeHR h q
  | .admitH h q b => admitHR h q b
  | .chargeH h q => chargeHR h q
  | .ledgerStepH h s l e => ledgerStepHR h s l e
  | .usageViewH h u cs bal now => usageViewHR h u cs bal now
  | .usageH h d r => usageHR h d r
  | .explainH h r props => explainH h r props
  | .report rows start stop g => reportR rows start stop g
  | .reportMerge parts => reportMergeR parts
  | .embeddingsRouted c d j => embeddingsRoutedR c d j
  | .embeddingsRoutedH h d j => embeddingsRoutedR h.config d j
  | .routeEmbeddings q => routeEmbeddingsR q
  | .admitEmbeddings q b => admitEmbeddingsR q b
  | .routeEmbeddingsH h q => routeEmbeddingsR (q.query h.config)
  | .admitEmbeddingsH h q b =>
    match h.billing with
    | some bl => admitEmbeddingsR (q.query h.config) (b.query bl)
    | none => .noBilling
  | .responsesRead j =>
    match ResponsesApi.readFR j with
    | .ok c => .chatRequest c
    | .error e => .error e
  | .responsesReply r => .client (ResponsesApi.replyFR r)
  | .streamStartAs w p j st route =>
    match w, startR p j st route with
    | .responses, .streamed st ps fb => .streamed { st with wire := .responses 0 none } ps fb
    | _, o => o
  | .dialectOf c d => dialectOfR c d
  | .dialectOfH h d => dialectOfR h.config d
  | .meterValue a u carry r => meterValue a u carry r
  | .streamReport st => .streamReported (streamReportR st)
  | .chargeAnswer c b q => chargeAnswerR c b q
  | .chargeAnswerH h q => chargeAnswerHR h q

theorem run0R_eq : @_root_.Impl.run0R = @_root_.Impl.run0 := by
  first
  | (delta _root_.Impl.run0R; (try simp only [Impl.ResponsesApi.readFR_eq, Impl.ResponsesApi.replyFR_eq, Impl.admitEmbeddingsR_eq, Impl.admitHR_eq, Impl.admitR_eq, Impl.chargeAnswerHR_eq, Impl.chargeAnswerR_eq, Impl.chargeHR_eq, Impl.chargeR_eq, Impl.decodeR_eq, Impl.dialectOfR_eq, Impl.embeddingsRoutedR_eq, Impl.encodeR_eq, Impl.errorReplyR_eq, Impl.explainR_eq, Impl.ledgerStepHR_eq, Impl.ledgerStepR_eq, Impl.loadR_eq, Impl.mapErrorR_eq, Impl.readClientR_eq, Impl.reportMergeR_eq, Impl.reportR_eq, Impl.respCloseR_eq, Impl.respFeedR_eq, Impl.routeEmbeddingsR_eq, Impl.routeHR_eq, Impl.routeR_eq, Impl.routedStreamR_eq, Impl.routedWholeR_eq, Impl.startR_eq, Impl.streamCloseR_eq, Impl.streamDecodeR_eq, Impl.streamFeedR_eq, Impl.streamLogprobsR_eq, Impl.streamPiecesR_eq, Impl.streamReportR_eq, Impl.unrouteR_eq, Impl.usageHR_eq, Impl.usageR_eq, Impl.usageViewHR_eq, Impl.usageViewR_eq, Impl.wholeR_eq, Spec.bodyLogprobsR_eq, Spec.featuresR_eq]); (try rfl); done)
  | (delta _root_.Impl.run0R _root_.Impl.run0; (try simp only [Impl.ResponsesApi.readFR_eq, Impl.ResponsesApi.replyFR_eq, Impl.admitEmbeddingsR_eq, Impl.admitHR_eq, Impl.admitR_eq, Impl.chargeAnswerHR_eq, Impl.chargeAnswerR_eq, Impl.chargeHR_eq, Impl.chargeR_eq, Impl.decodeR_eq, Impl.dialectOfR_eq, Impl.embeddingsRoutedR_eq, Impl.encodeR_eq, Impl.errorReplyR_eq, Impl.explainR_eq, Impl.ledgerStepHR_eq, Impl.ledgerStepR_eq, Impl.loadR_eq, Impl.mapErrorR_eq, Impl.readClientR_eq, Impl.reportMergeR_eq, Impl.reportR_eq, Impl.respCloseR_eq, Impl.respFeedR_eq, Impl.routeEmbeddingsR_eq, Impl.routeHR_eq, Impl.routeR_eq, Impl.routedStreamR_eq, Impl.routedWholeR_eq, Impl.startR_eq, Impl.streamCloseR_eq, Impl.streamDecodeR_eq, Impl.streamFeedR_eq, Impl.streamLogprobsR_eq, Impl.streamPiecesR_eq, Impl.streamReportR_eq, Impl.unrouteR_eq, Impl.usageHR_eq, Impl.usageR_eq, Impl.usageViewHR_eq, Impl.usageViewR_eq, Impl.wholeR_eq, Spec.bodyLogprobsR_eq, Spec.featuresR_eq]); (try rfl); done)
  | (delta _root_.Impl.run0R _root_.Impl.run0R._f _root_.Impl.run0 _root_.Impl.run0._f; (try simp only [Impl.ResponsesApi.readFR_eq, Impl.ResponsesApi.replyFR_eq, Impl.admitEmbeddingsR_eq, Impl.admitHR_eq, Impl.admitR_eq, Impl.chargeAnswerHR_eq, Impl.chargeAnswerR_eq, Impl.chargeHR_eq, Impl.chargeR_eq, Impl.decodeR_eq, Impl.dialectOfR_eq, Impl.embeddingsRoutedR_eq, Impl.encodeR_eq, Impl.errorReplyR_eq, Impl.explainR_eq, Impl.ledgerStepHR_eq, Impl.ledgerStepR_eq, Impl.loadR_eq, Impl.mapErrorR_eq, Impl.readClientR_eq, Impl.reportMergeR_eq, Impl.reportR_eq, Impl.respCloseR_eq, Impl.respFeedR_eq, Impl.routeEmbeddingsR_eq, Impl.routeHR_eq, Impl.routeR_eq, Impl.routedStreamR_eq, Impl.routedWholeR_eq, Impl.startR_eq, Impl.streamCloseR_eq, Impl.streamDecodeR_eq, Impl.streamFeedR_eq, Impl.streamLogprobsR_eq, Impl.streamPiecesR_eq, Impl.streamReportR_eq, Impl.unrouteR_eq, Impl.usageHR_eq, Impl.usageR_eq, Impl.usageViewHR_eq, Impl.usageViewR_eq, Impl.wholeR_eq, Spec.bodyLogprobsR_eq, Spec.featuresR_eq]); (try rfl); done)
  | (delta _root_.Impl.run0R _root_.Impl.run0R._unary _root_.Impl.run0 _root_.Impl.run0._unary; (try simp only [Impl.ResponsesApi.readFR_eq, Impl.ResponsesApi.replyFR_eq, Impl.admitEmbeddingsR_eq, Impl.admitHR_eq, Impl.admitR_eq, Impl.chargeAnswerHR_eq, Impl.chargeAnswerR_eq, Impl.chargeHR_eq, Impl.chargeR_eq, Impl.decodeR_eq, Impl.dialectOfR_eq, Impl.embeddingsRoutedR_eq, Impl.encodeR_eq, Impl.errorReplyR_eq, Impl.explainR_eq, Impl.ledgerStepHR_eq, Impl.ledgerStepR_eq, Impl.loadR_eq, Impl.mapErrorR_eq, Impl.readClientR_eq, Impl.reportMergeR_eq, Impl.reportR_eq, Impl.respCloseR_eq, Impl.respFeedR_eq, Impl.routeEmbeddingsR_eq, Impl.routeHR_eq, Impl.routeR_eq, Impl.routedStreamR_eq, Impl.routedWholeR_eq, Impl.startR_eq, Impl.streamCloseR_eq, Impl.streamDecodeR_eq, Impl.streamFeedR_eq, Impl.streamLogprobsR_eq, Impl.streamPiecesR_eq, Impl.streamReportR_eq, Impl.unrouteR_eq, Impl.usageHR_eq, Impl.usageR_eq, Impl.usageViewHR_eq, Impl.usageViewR_eq, Impl.wholeR_eq, Spec.bodyLogprobsR_eq, Spec.featuresR_eq]); (try rfl); done)

end Impl
