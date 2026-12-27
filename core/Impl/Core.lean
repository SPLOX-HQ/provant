import Spec
import Impl.Encode
import Impl.Decode
import Impl.Client
import Impl.Text
import Impl.Routed
import Impl.Router
import Impl.Usage
import Impl.Explain
import Impl.Stream
import Impl.Billing
import Impl.Ledger
import Impl.Handle
import Impl.Report
import Impl.Embeddings
import Impl.ResponsesApi
import Impl.Answer
/-
The program in the shape of the specification: `run0` answers each command of `Spec.Input` as
`Spec.answer` does, with the components of Impl/*.lean in place of the specification's functions.
JSON text is read and printed outside it, by the binaries, with Impl/Text.lean.

  Impl/Encode.lean, Decode.lean, Client.lean   requests, replies and the client's format
  Impl/Seal.lean, Sha256.lean                  the prefix hash of a seal
  Impl/Stream.lean, Lines.lean                 whole streams and the stream steps of both wires
  Impl/Router.lean, Routed.lean, Explain.lean  the routing decision, routed chat and reply, explain
  Impl/Usage.lean, Billing.lean, BillingCheck.lean, Answer.lean
                                               usage and cost, the billing commands, the check of the
                                               billing section, the charge of an answer
  Impl/Ledger.lean, Report.lean                the ledger rules, the report and the merge of reports
  Impl/Handle.lean                             `load`, and the commands through a handle that skip the
                                               checks `load` already ran
  Impl/Embeddings.lean, ResponsesApi.lean      embeddings, dialects, meter values, the Responses API

Each component states its contract in its header and proves it. `Final.correct` rests on these
contracts and on `Impl.run_eq` (Impl.lean).
-/
namespace Impl

def ofReply : Except Spec.NeutralError Spec.Reply → Spec.Obs
  | .ok (.turn t r u) => .turn t r u
  | .ok (.refused why code) => .refused why code
  | .error e => .error e

/-- `streamStart` (`Spec.startObs`). -/
def start (p : Spec.Profile) (j : Spec.Json) (st : Spec.ReplyMeta) (route : Option String) : Spec.Obs :=
  match readClient p (match route with | some _ => unroute j | none => j) with
  | .error e => .client (errorReply e)
  | .ok (m, c, s, starts) =>
    match encode p c { s with stream := true } (clientPath starts) with
    | .error e => .client (errorReply e)
    | .ok _ =>
      if p.module = .geminiInteractions then .client (errorReply (streamRefusal p))
      else .streamed (streamInitial p c s m st route) [] none

def run0 : Spec.Input → Spec.Obs
  | .encode p c s =>
    match encode p c s Spec.Loc.path with
    | .ok r => .request r
    | .error e => .error e
  | .decode p c r => ofReply (decode p c none r)
  | .decodeStream p c st => ofReply (streamDecode p c none st)
  | .mapError p e => .error (mapError p e)
  | .chat p j =>
    match readClient p j with
    | .error e => .client (errorReply e)
    | .ok (_, c, s, starts) =>
      match encode p c s (clientPath starts) with
      | .ok r => .request r
      | .error e => .client (errorReply e)
  | .reply p j st r =>
    match readClient p j with
    | .error e => .client (errorReply e)
    | .ok (m, c, s, _) =>
      match r with
      | .body b =>
        match decode p c s.endUser b with
        | .ok x => .client (whole m st (Spec.bodyLogprobs p b) x)
        | .error e => .client (errorReply e)
      | .stream x =>
        .clientStream (streamPieces x.count m st s.streamUsage (streamLogprobs p.module x) (streamDecode p c s.endUser x))
      | .failed e => .client (errorReply (mapError p e))
      | .transport f => .client (errorReply (transportError p f))
  | .chatRouted p j | .chatRoutedH _ p j =>
    match readClient p (unroute j) with
    | .error e => .client (errorReply e)
    | .ok (_, c, s, starts) =>
      match encode p c s (clientPath starts) with
      | .ok r => .request r
      | .error e => .client (errorReply e)
  | .replyRouted p j st r state | .replyRoutedH _ p j st r state =>
    match readClient p (unroute j) with
    | .error e => .client (errorReply e)
    | .ok (m, c, s, _) =>
      match r with
      | .body b =>
        match decode p c s.endUser b with
        | .ok x => .client (routedWhole m st state (Spec.bodyLogprobs p b) x)
        | .error e => .client (errorReply e)
      | .stream x =>
        .clientStream (routedStream x.count m st s.streamUsage state (streamLogprobs p.module x)
          (streamDecode p c s.endUser x))
      | .failed e => .client (errorReply (mapError p e))
      | .transport f => .client (errorReply (transportError p f))
  | .route q => route q
  | .usage c d r => usage c d r
  | .explain c r props => explain c r props
  | .streamStart p j st route => start p j st route
  | .streamFeed st b =>
    match st.wire with
    | .chat => let (st, ps, fb) := streamFeed st b; .streamed st ps fb
    | .responses _ _ => let (st, ps, fb) := respFeed st b; .streamed st ps fb
  | .streamFinish st o =>
    match st.wire with
    | .chat => let (st, ps, fb) := streamClose st o; .streamed st ps fb
    | .responses _ _ => let (st, ps, fb) := respClose st o; .streamed st ps fb
  | .admit q b => admit q b
  | .charge c b q => charge c b q
  | .convert u x d => convert u x d
  | .windowOf k a n => windowOf k a n
  | .ledgerStep c b s l e => ledgerStep c b s l e
  | .usageView c b u cs bal now => usageView c b u cs bal now
  | .load c b => load c b
  | .routeH h q => routeH h q
  | .admitH h q b => admitH h q b
  | .chargeH h q => chargeH h q
  | .ledgerStepH h s l e => ledgerStepH h s l e
  | .usageViewH h u cs bal now => usageViewH h u cs bal now
  | .usageH h d r => usageH h d r
  | .explainH h r props => explainH h r props
  | .report rows start stop g => report rows start stop g
  | .reportMerge parts => reportMerge parts
  | .embeddingsRouted c d j => embeddingsRouted c d j
  | .embeddingsRoutedH h d j => embeddingsRouted h.config d j
  | .routeEmbeddings q => routeEmbeddings q
  | .admitEmbeddings q b => admitEmbeddings q b
  | .routeEmbeddingsH h q => routeEmbeddings (q.query h.config)
  | .admitEmbeddingsH h q b =>
    match h.billing with
    | some bl => admitEmbeddings (q.query h.config) (b.query bl)
    | none => .noBilling
  | .responsesRead j =>
    match ResponsesApi.readF j with
    | .ok c => .chatRequest c
    | .error e => .error e
  | .responsesReply r => .client (ResponsesApi.replyF r)
  | .streamStartAs w p j st route =>
    match w, start p j st route with
    | .responses, .streamed st ps fb => .streamed { st with wire := .responses 0 none } ps fb
    | _, o => o
  | .dialectOf c d => dialectOf c d
  | .dialectOfH h d => dialectOf h.config d
  | .meterValue a u carry r => meterValue a u carry r
  | .streamReport st => .streamReported (streamReport st)
  | .chargeAnswer c b q => chargeAnswer c b q
  | .chargeAnswerH h q => chargeAnswerH h q

theorem start_eq (p : Spec.Profile) (j : Spec.Json) (st : Spec.ReplyMeta) (route : Option String) :
    start p j st route = Spec.startObs p j st route := by
  simp only [start, Spec.startObs, unroute_eq, readClient_eq, encode_eq, clientPath_eq, errorReply_eq,
    streamRefusal_eq, streamInitial_eq]
  cases Spec.readClient p (match route with | some _ => Spec.Routed.unroute j | none => j) with
  | error e => rfl
  | ok x =>
    obtain ⟨m, c, s, starts⟩ := x
    cases Spec.encode p c { s with stream := true } (Spec.clientPath starts) <;> rfl

theorem ofReply_eq (x : Except Spec.NeutralError Spec.Reply) : ofReply x = Spec.ofReply x := by
  cases x with
  | error e => rfl
  | ok y => cases y <;> rfl

end Impl
