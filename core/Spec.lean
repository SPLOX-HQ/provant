import Forma
import Spec.Types
import Spec.Client
import Spec.Routed
import Spec.Router
import Spec.Usage
import Spec.Explain
import Spec.Stream
import Spec.Billing
import Spec.Ledger
import Spec.Handle
import Spec.Report
import Spec.ReportMerge
import Spec.Embeddings
import Spec.ResponsesApi
import Spec.ResponsesStream
import Spec.Meter
import Spec.Answer
/-
The specification of the Provant core. `answer` gives the one correct observation for every input,
and `spec`, the relation the program is proved to obey, is `answer`. In words: docs/SPEC.md.

Every answer is determined: the laws tie answers to different inputs together (a decoded turn
encoded again, a conversation and its extension, a stream and any other split of it, a reply and
the client request that echoes it), and only one fixed choice of the free details -- member order,
seal payloads, rewritten ids, the wording of the gateway's errors -- makes them hold. A stream step
is determined by the state it is given and what arrived. Stack depth and cost are not observed.

  Spec/Types.lean      the inputs, the observations and the types they are made of
  Spec/Json.lean       JSON values, read and written; Spec/Lenient.lean, the lenient reader
  Spec/Sha256.lean     SHA-256, the fixed-size prefix binding
  Spec/Seal.lean       tags, the prefix digest, the seal rule, no transfer between issuers
  Spec/Errors.lean     the neutral error model
  Spec/Wire.lean       the provider contract and what every module is given
  Spec/Anthropic.lean, Gemini, Responses, Converse, Interactions, Chat (+Mistral), Cohere,
                       Ollama: the provider modules
  Spec/Gateway.lean    encode, decode, decodeStream, mapError, once for every module
  Spec/Client.lean     the chat.completions-compatible client codec
  Spec/Config.lean     exact rationals, the config check, a route's tree in the basis (sugar
                       expanded)
  Spec/Router.lean     features, overrides, the signed route state, guards, choices/pick, the
                       decision
  Spec/Routed.lean     chat and reply of a routed request
  Spec/Usage.lean      each module's usage fields, cost with tiers
  Spec/Explain.lean    every path of a route, the properties checked over them
  Spec/StreamCore.lean    framing of the provider's bytes, the stream state's parts, `<think>`
  Spec/StreamEvents.lean  each module's events, one at a time, and the reply they add up to
  Spec/Stream.lean        the three steps (start, feed, finish) and the client pieces
  Spec/Billing.lean    windows, unit conversion, the billing check, admission with downgrade, what
                       is metered, cost and client charge, the charge record
  Spec/Answer.lean     what a stream session reports, and the charge of such a report
  Spec/Ledger.lean     one ledger event applied to the rows it touches (rows to write, webhooks,
                       headers), and the usage view of an end user
  Spec/Handle.lean     what `load` answers (the checks, then the handle and its tables);
                       `Handle.Made`
  Spec/Report.lean     ledger rows of a period grouped by a key, summed exactly
  Spec/ReportMerge.lean   report answers added into one, per key and per unit, exactly
  Spec/Embeddings.lean    an embeddings request read, routed, translated for a deployment;
                          `dialectOf`
  Spec/ResponsesApi.lean  a Responses request read into a chat request; a chat reply written as a
                          Responses answer
  Spec/ResponsesStream.lean  the stream steps written as Responses events (`StreamState.wire`)
  Spec/Meter.lean      a whole meter value and the carried remainder
  Spec/ReportFacts.lean, MergeFacts.lean  lemmas on reports and their merge, for the proofs

Each command through a handle answers what its plain command answers with the handle's config and
billing section (the same functions in `answer`; `noBilling` for a billing command when the handle
has no billing section). A handle no `load` gave is never given by the glue: of its answers `spec`
requires only `Unestimated`.

A text's characters are read with `chars` and a text is built with `strOf` (Spec/Json.lean), proved
equal to `String.toList` and `String.ofList`, so that the kernel evaluates the specification in the
proofs of Critic/Holds.lean without decoding UTF-8 by well-founded recursion.
-/
namespace Spec

/-- A path into the client request for a rejection of the conversation it was read into. -/
def clientPath (starts : List Nat) : Loc → String
  | .setting n => n
  | .system _ => Client.at' 0 ".content"
  | .tool j => "tools[" ++ toString j ++ "]"
  | .turn k | .part k _ => Client.at' (starts.getD k 0) ""

/-- A client request read, or the error the client is shown. -/
def readClient (p : Profile) (j : Json) : Except NeutralError (String × Conversation × Settings × List Nat) :=
  match Client.request j with
  | .error (rule, param) =>
    .error (if rule = unsupportedForTarget
      then gatewayError p .unsupportedFeature ErrorClass.unsupportedFeature.status rule (some param) none
      else gatewayError p .invalidRequest 400 rule (some param) none)
  | .ok (m, c, e, s, starts) =>
    let s := { s with effort := e.getD ((p.efforts.head?.map (·.1)).getD .none) }
    if c.turns = [] then .error (gatewayError p .invalidRequest 400 "no message after the system prompt" (some "messages") none)
    else .ok (m, c, s, starts)

/-- `streamStart`: the client request read (unrouted when it carries a route state, as `chatRouted`
reads it) and its native request made as `chat` makes it for a stream, or the client's error reply
(Gemini Interactions: unsupported_feature); the stream's first state, nothing shown. -/
def startObs (p : Profile) (j : Json) (st : ReplyMeta) (route : Option String) : Obs :=
  match readClient p (match route with | some _ => Routed.unroute j | none => j) with
  | .error e => .client (Client.errorReply e)
  | .ok (m, c, s, starts) =>
    match encode p c { s with stream := true } (clientPath starts) with
    | .error e => .client (Client.errorReply e)
    | .ok _ =>
      if p.module = .geminiInteractions then
        .client (Client.errorReply (gatewayError p .unsupportedFeature ErrorClass.unsupportedFeature.status
          "Interactions streams are not read as they arrive" (some "stream") none))
      else .streamed (Stream.initial p c s m st route) [] none

/-- The answer to each command.
- encode, decode, decodeStream, mapError: the gateway's operations (Spec/Gateway.lean); `decode`
  and `decodeStream` name no end user.
- chat: the client request read and encoded; the native request, or the client's error reply.
- chatRouted, replyRouted: chat and reply of the request without what the router added
  (`Routed.unroute`); replyRouted puts the signed state into the assistant message's "provant".
- route, usage, explain: Spec/Router.lean, Spec/Usage.lean, Spec/Explain.lean.
- streamStart: the client request read (unrouted when it carries a route state, as `chatRouted`
  reads it) and its native request made as `chat` makes it for a stream, or the client's error
  reply (Gemini Interactions: unsupported_feature); the stream's first state, nothing shown.
- decodeStream, and the reply of a whole stream: `Stream.decodeStream`, the module's reader and
  assembler, which the stream steps must agree with.
  streamFeed, streamFinish: Spec/Stream.lean.
- reply: the client request read again (it holds the conversation the seals are bound to, the
  requested model name and the end user); then the provider's body as the whole client reply, its
  stream as the client stream, its HTTP error as mapError rendered, no answer as the transport
  error rendered.
- convert: an amount of denominator 0 is refused by name, before the unit, as `meterValue` refuses
  it; else the amount converted, or `notConvertible`. -/
def answer : Input → Obs
  | .encode p c s =>
    match encode p c s with
    | .ok r => .request r
    | .error e => .error e
  | .decode p c r => ofReply (decode p c none r)
  | .decodeStream p c st => ofReply (Stream.decodeStream p c none st)
  | .mapError p e => .error (mapError p e)
  | .chat p j =>
    match readClient p j with
    | .error e => .client (Client.errorReply e)
    | .ok (_, c, s, starts) =>
      match encode p c s (clientPath starts) with
      | .ok r => .request r
      | .error e => .client (Client.errorReply e)
  | .reply p j st r =>
    match readClient p j with
    | .error e => .client (Client.errorReply e)
    | .ok (m, c, s, _) =>
      match r with
      | .body b =>
        match decode p c s.endUser b with
        | .ok x => .client (Client.whole m st (bodyLogprobs p b) x)
        | .error e => .client (Client.errorReply e)
      | .stream x =>
        .clientStream (Client.stream x.count
          (match Stream.decodeStream p c s.endUser x with
           | .ok y => Client.streamText m st s.streamUsage (Stream.streamLogprobs p.module x) y
           | .error e => Client.event (Client.errorJson e)))
      | .failed e => .client (Client.errorReply (mapError p e))
      | .transport f => .client (Client.errorReply (transportError p f))
  | .chatRouted p j | .chatRoutedH _ p j =>
    match readClient p (Routed.unroute j) with
    | .error e => .client (Client.errorReply e)
    | .ok (_, c, s, starts) =>
      match encode p c s (clientPath starts) with
      | .ok r => .request r
      | .error e => .client (Client.errorReply e)
  | .replyRouted p j st r state | .replyRoutedH _ p j st r state =>
    match readClient p (Routed.unroute j) with
    | .error e => .client (Client.errorReply e)
    | .ok (m, c, s, _) =>
      match r with
      | .body b =>
        match decode p c s.endUser b with
        | .ok x => .client (Routed.whole m st state (bodyLogprobs p b) x)
        | .error e => .client (Client.errorReply e)
      | .stream x =>
        .clientStream (Client.stream x.count
          (match Stream.decodeStream p c s.endUser x with
           | .ok y => Routed.streamText m st s.streamUsage state (Stream.streamLogprobs p.module x) y
           | .error e => Client.event (Client.errorJson e)))
      | .failed e => .client (Client.errorReply (mapError p e))
      | .transport f => .client (Client.errorReply (transportError p f))
  | .route q => routeObs { q with config := q.config.basis, random := q.random % 4294967296 }
  | .usage c d r => usageObs c.basis d r
  | .explain c r props => explainObs c.basis r props
  | .streamStart p j st route => startObs p j st route
  | .streamFeed st b =>
    match st.wire with
    | .chat => let (st, ps, fb) := Stream.feed st b; .streamed st ps fb
    | .responses _ _ => let (st, ps, fb) := Stream.Resp.feed st b; .streamed st ps fb
  | .streamFinish st o =>
    match st.wire with
    | .chat => let (st, ps, fb) := Stream.close st o; .streamed st ps fb
    | .responses _ _ => let (st, ps, fb) := Stream.Resp.close st o; .streamed st ps fb
  | .admit q b => Billing.admitObs q b
  | .charge c b q => Billing.chargeObs c b q
  | .convert u x d =>
    if x.den = 0 then .ledgerError (.zeroDenominator "amount") else
    match Billing.convert u x d with
    | some y => .converted y
    | none => .notConvertible u
  | .windowOf k a n =>
    match Billing.windowOf k a n with
    | some (s, e) => .window s e
    | none => .noWindow
  | .ledgerStep c b s l e => Ledger.stepObs c b s l e
  | .usageView c b u cs bal now => Ledger.viewObs c b u cs bal now
  | .load c b => Handle.loadObs c b
  | .routeH h q =>
    routeObs { q.query h.config with config := h.config.basis, random := q.random % 4294967296 }
  | .admitH h q b =>
    match h.billing with
    | some bl => Billing.admitObs (q.query h.config) (b.query bl)
    | none => .noBilling
  | .chargeH h q =>
    match h.billing with
    | some bl => Billing.chargeObs h.config bl q
    | none => .noBilling
  | .ledgerStepH h s l e =>
    match h.billing with
    | some bl => Ledger.stepObs h.config bl s l e
    | none => .noBilling
  | .usageViewH h u cs bal now =>
    match h.billing with
    | some bl => Ledger.viewObs h.config bl u cs bal now
    | none => .noBilling
  | .usageH h d r => usageObs h.config.basis d r
  | .explainH h r props => explainObs h.config.basis r props
  | .report rows start stop g => Report.reportObs rows start stop g
  | .reportMerge parts => Report.mergeObs parts
  | .embeddingsRouted c d j => Embeddings.routedObs c d j
  | .embeddingsRoutedH h d j => Embeddings.routedObs h.config d j
  | .routeEmbeddings q => Embeddings.routeObs q
  | .admitEmbeddings q b => Billing.admitObs q b Embeddings.features
  | .routeEmbeddingsH h q => Embeddings.routeObs (q.query h.config)
  | .admitEmbeddingsH h q b =>
    match h.billing with
    | some bl => Billing.admitObs (q.query h.config) (b.query bl) Embeddings.features
    | none => .noBilling
  | .responsesRead j =>
    match ResponsesApi.read j with
    | .ok c => .chatRequest c
    | .error e => .error e
  | .responsesReply r => .client (ResponsesApi.reply r)
  | .streamStartAs w p j st route =>
    match w, startObs p j st route with
    | .responses, .streamed st ps fb => .streamed { st with wire := .responses 0 none } ps fb
    | _, o => o
  | .dialectOf c d => Embeddings.dialectObs c d
  | .dialectOfH h d => Embeddings.dialectObs h.config d
  | .meterValue a u carry r => Meter.meterObs a u carry r
  | .streamReport st => .streamReported (Answer.report st)
  | .chargeAnswer c b q => Answer.chargeAnswerObs c b q
  | .chargeAnswerH h q =>
    match h.billing with
    | some bl => Billing.recordOf h.basis bl q.user q.route q.deployment q.requestId q.time q.labels
        (Answer.meteredAnswer q)
    | none => .noBilling

/-- What is required even of an input through a handle no `load` gave: `chargeH` never answers a
record marked estimated. -/
def Unestimated (i : Input) (o : Obs) : Prop :=
  ∀ h q r, i = .chargeH h q → o = .charged r → r.estimated = ⟨false, false⟩

/-- Every answer is determined (`answer`) for an input whose handle, if it has one, is one `load`
gave; an input through any other handle is never given by the glue, and nothing more is required of
it than `Unestimated`. -/
def spec : Forma.System Input Obs := fun i o =>
  ((∀ h, i.handle? = some h → h.Made) → o = answer i) ∧ Unestimated i o

end Spec
