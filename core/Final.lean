import Forma
import Spec
import Impl
/-
The final theorem, `Final.correct`: `Impl.run`, the function the binary runs, shows for every input
only what `Spec.spec` allows. What that is depends on the handle of the input
(`Spec.Input.handle?`):
- An input without a handle, or with one that `load` answered (`Handle.Made`), gets exactly
  `Spec.answer` (`run_eq`).
- For an input with any other handle the specification leaves the answer open, but for one thing:
  `chargeH` never answers a record marked estimated (`unestimated`). The program does not build such
  an input: Main.lean takes handles only from its registry, which `load` fills.

`handle?` knows nine commands. The five others that go through a handle (`embeddingsRoutedH`,
`routeEmbeddingsH`, `admitEmbeddingsH`, `dialectOfH`, `chargeAnswerH`) get exactly `Spec.answer` for
any handle.

The proof uses the contracts of the components alone. How Main.lean reads an input from JSON is not
part of the theorem.
-/
namespace Final

theorem run_eq (i : Spec.Input) (hm : ∀ h, i.handle? = some h → h.Made) :
    Impl.run i = Spec.answer i := by
  rw [Impl.run_eq]
  cases i with
  | encode p c s =>
    simp only [Impl.run0, Spec.answer, Impl.encode_eq]
    cases Spec.encode p c s Spec.Loc.path <;> rfl
  | decode p c r =>
    simp only [Impl.run0, Spec.answer, Impl.decode_eq, Impl.ofReply_eq]
  | decodeStream p c st =>
    simp only [Impl.run0, Spec.answer, Impl.streamDecode_eq, Impl.ofReply_eq]
  | mapError p e =>
    simp only [Impl.run0, Spec.answer, Impl.mapError_eq]
  | chat p j =>
    simp only [Impl.run0, Spec.answer, Impl.readClient_eq, Impl.encode_eq, Impl.clientPath_eq,
      Impl.errorReply_eq]
    cases Spec.readClient p j with
    | error e => rfl
    | ok x =>
      obtain ⟨m, c, s, starts⟩ := x
      cases Spec.encode p c s (Spec.clientPath starts) <;> rfl
  | reply p j st r =>
    simp only [Impl.run0, Spec.answer, Impl.readClient_eq, Impl.decode_eq, Impl.streamDecode_eq,
      Impl.mapError_eq, Impl.transportError_eq, Impl.whole_eq, Impl.errorReply_eq,
      Impl.streamPieces_eq, Impl.streamLogprobs_eq]
    cases Spec.readClient p j with
    | error e => rfl
    | ok x =>
      obtain ⟨m, c, s, starts⟩ := x
      cases r with
      | body b => cases Spec.decode p c s.endUser b <;> rfl
      | stream x => cases Spec.Stream.decodeStream p c s.endUser x <;> rfl
      | failed e => rfl
      | transport f => rfl
  | chatRouted p j | chatRoutedH _ p j =>
    simp only [Impl.run0, Spec.answer, Impl.unroute_eq, Impl.readClient_eq, Impl.encode_eq,
      Impl.clientPath_eq, Impl.errorReply_eq]
    cases Spec.readClient p (Spec.Routed.unroute j) with
    | error e => rfl
    | ok x =>
      obtain ⟨m, c, s, starts⟩ := x
      cases Spec.encode p c s (Spec.clientPath starts) <;> rfl
  | replyRouted p j st r state | replyRoutedH _ p j st r state =>
    simp only [Impl.run0, Spec.answer, Impl.unroute_eq, Impl.readClient_eq, Impl.decode_eq,
      Impl.streamDecode_eq, Impl.mapError_eq, Impl.transportError_eq, Impl.routedWhole_eq,
      Impl.errorReply_eq, Impl.routedStream_eq, Impl.streamLogprobs_eq]
    cases Spec.readClient p (Spec.Routed.unroute j) with
    | error e => rfl
    | ok x =>
      obtain ⟨m, c, s, starts⟩ := x
      cases r with
      | body b => cases Spec.decode p c s.endUser b <;> rfl
      | stream x => cases Spec.Stream.decodeStream p c s.endUser x <;> rfl
      | failed e => rfl
      | transport f => rfl
  | route q => simp only [Impl.run0, Spec.answer, Impl.route_eq]
  | usage c d r => simp only [Impl.run0, Spec.answer, Impl.usage_eq]
  | explain c r props => simp only [Impl.run0, Spec.answer, Impl.explain_eq]
  | streamStart p j st route => simp only [Impl.run0, Spec.answer, Impl.start_eq]
  | streamFeed st b =>
    simp only [Impl.run0, Spec.answer, Impl.streamFeed_eq, Impl.respFeed_eq]
    cases st.wire <;> rfl
  | streamFinish st o =>
    simp only [Impl.run0, Spec.answer, Impl.streamClose_eq, Impl.respClose_eq]
    cases st.wire <;> rfl
  | admit q b => simp only [Impl.run0, Spec.answer, Impl.admit_eq]
  | charge c b q => simp only [Impl.run0, Spec.answer, Impl.charge_eq]
  | convert u x d =>
    simp only [Impl.run0, Spec.answer, Impl.convert_eq]
    split
    · rfl
    · cases Spec.Billing.convert u x d <;> rfl
  | windowOf k a n =>
    simp only [Impl.run0, Spec.answer, Impl.windowOf_eq]
    cases Spec.Billing.windowOf k a n with
    | none => rfl
    | some p => obtain ⟨s, e⟩ := p; rfl
  | ledgerStep c b s l e => simp only [Impl.run0, Spec.answer, Impl.ledgerStep_eq]
  | usageView c b u cs bal now => simp only [Impl.run0, Spec.answer, Impl.usageView_eq]
  | load c b => simp only [Impl.run0, Spec.answer, Impl.load_eq]
  | routeH h q => simp only [Impl.run0, Spec.answer, Impl.routeH_eq h (hm h rfl)]
  | admitH h q b =>
    simp only [Impl.run0, Spec.answer, Impl.admitH_eq h (hm h rfl)]
    cases h.billing <;> rfl
  | chargeH h q =>
    simp only [Impl.run0, Spec.answer, Impl.chargeH_eq h (hm h rfl)]
    cases h.billing <;> rfl
  | ledgerStepH h s l e =>
    simp only [Impl.run0, Spec.answer, Impl.ledgerStepH_eq h (hm h rfl)]
    cases h.billing <;> rfl
  | usageViewH h u cs bal now =>
    simp only [Impl.run0, Spec.answer, Impl.usageViewH_eq h (hm h rfl)]
    cases h.billing <;> rfl
  | usageH h d r => simp only [Impl.run0, Spec.answer, Impl.usageH_eq h (hm h rfl)]
  | explainH h r props => simp only [Impl.run0, Spec.answer, Impl.explainH_eq h (hm h rfl)]
  | report rows start stop g => simp only [Impl.run0, Spec.answer, Impl.report_eq]
  | reportMerge parts => simp only [Impl.run0, Spec.answer, Impl.reportMerge_eq]
  | embeddingsRouted c d j => simp only [Impl.run0, Spec.answer, Impl.embeddingsRouted_eq]
  | embeddingsRoutedH h d j => simp only [Impl.run0, Spec.answer, Impl.embeddingsRouted_eq]
  | routeEmbeddings q => simp only [Impl.run0, Spec.answer, Impl.routeEmbeddings_eq]
  | admitEmbeddings q b => simp only [Impl.run0, Spec.answer, Impl.admitEmbeddings_eq]
  | routeEmbeddingsH h q => simp only [Impl.run0, Spec.answer, Impl.routeEmbeddings_eq]
  | admitEmbeddingsH h q b =>
    simp only [Impl.run0, Spec.answer, Impl.admitEmbeddings_eq]
    cases h.billing <;> rfl
  | responsesRead j =>
    simp only [Impl.run0, Spec.answer, Impl.ResponsesApi.readF_eq]
    cases Spec.ResponsesApi.read j <;> rfl
  | responsesReply r => simp only [Impl.run0, Spec.answer, Impl.ResponsesApi.replyF_eq]
  | streamStartAs w p j st route =>
    simp only [Impl.run0, Spec.answer, Impl.start_eq]
    cases w <;> cases Spec.startObs p j st route <;> rfl
  | dialectOf c d => simp only [Impl.run0, Spec.answer, Impl.dialectOf_eq]
  | dialectOfH h d => simp only [Impl.run0, Spec.answer, Impl.dialectOf_eq]
  | meterValue a u carry r => simp only [Impl.run0, Spec.answer, Impl.meterValue_eq]
  | streamReport st => simp only [Impl.run0, Spec.answer, Impl.streamReport_eq]
  | chargeAnswer c b q => simp only [Impl.run0, Spec.answer, Impl.chargeAnswer_eq]
  | chargeAnswerH h q =>
    simp only [Impl.run0, Spec.answer, Impl.chargeAnswerH_eq]
    cases h.billing <;> rfl

/-- `chargeH` through any handle never answers a record marked estimated. -/
theorem unestimated (i : Spec.Input) : Spec.Unestimated i (Impl.run i) := by
  intro h q r hi ho
  subst hi
  rw [Impl.run_eq] at ho
  exact Impl.chargeH_unestimated h q r ho

/-- What the binaries read of an observation: its kind, a request's path and body, a client
reply's status and body. -/
def visible : Spec.Obs → Nat × String × Nat × Option Spec.Json
  | .request r => (0, r.path, 0, some r.body)
  | .client r => (1, "", r.status, some r.body)
  | o => (Spec.Obs.ctorIdx o, "", 0, none)

/-- What the binaries print of `Impl.run i` is what they would print of the specified answer. -/
theorem visible_eq (i : Spec.Input) (hm : ∀ h, i.handle? = some h → h.Made) :
    visible (Impl.run i) = visible (Spec.answer i) := by
  rw [run_eq i hm]

/-- The binaries read JSON text with `Impl.readJson` and print with `Impl.showJson`: what the Spec
reader reads and the Spec printer prints. -/
theorem text_eq (s : String) (j : Spec.Json) :
    Impl.readJson s = Spec.readJson s ∧ Impl.showJson j = j.compact :=
  ⟨Impl.readJson_eq s, Impl.showJson_eq j⟩

/-- What the binary `app` reads of a routing, usage or explain observation: the config error's
path and problem, the target of a decision, the usage error, and each path and check. -/
def problemTag : Spec.ConfigProblem → Nat
  | .unsupportedVersion n => n
  | _ => 0

def decisionView : Spec.Decision → List String
  | .send t s | .retry t s | .next _ t s => [t.deployment, t.provider, t.model, t.keyRef, s, t.profile.issuer]
  | .fail _ r => [toString r.status]

def usageErrorView : Spec.UsageError → List String
  | .unknownDeployment d => [d]
  | _ => []

def skipView : Spec.SkipReason → Nat
  | .paused n => n
  | _ => 0

def pathView (p : Spec.Path) : List String :=
  [p.start.key, p.start.classifier.getD "", toString p.start.size.atLeast,
   toString p.start.size.below, toString p.picks]
  ++ p.steps.map (fun x => match x with
    | .skipped k => k.deployment ++ toString (skipView k.reason)
    | .failed d _ => d)

def routeView : Spec.Obs → List String
  | .invalidConfig e => [e.path, toString (problemTag e.problem)]
  | .routed d => decisionView d
  | .usageError e => usageErrorView e
  | .explained ps cs =>
    ps.flatMap pathView ++ cs.flatMap (fun c =>
      toString c.holds :: ((c.counterexample.map pathView).getD [] ++
        [toString (c.property == c.property)]))
  | _ => []

theorem routeView_eq (i : Spec.Input) (hm : ∀ h, i.handle? = some h → h.Made) :
    routeView (Impl.run i) = routeView (Spec.answer i) := by
  rw [run_eq i hm]

/-- What the binary `app` prints of a billing observation: the error's path and kind, the reply's
headers, every window status, and every field of the charge record. -/
def problemView : Spec.BillingProblem → Nat
  | .duplicateName _ => 0
  | .unknownPlan _ => 1
  | .unknownAccount _ => 2
  | .unknownUser _ => 3
  | .unknownRoute _ => 4
  | .unknownModel _ => 5
  | .unknownLimit _ => 6
  | .zeroDenominator => 7
  | .zeroWindow => 8
  | .zeroRate => 9

def sourceView : Spec.PriceSource → Nat
  | .route _ => 0
  | .model _ => 1
  | .markup _ => 2
  | .count => 3

def chargeErrorView : Spec.ChargeError → Nat
  | .usage _ => 0
  | .unknownUser _ => 1
  | .unknownKey _ => 2

def statusView (w : Spec.WindowStatus) : List String :=
  [w.owner, w.limit, toString w.start, toString w.resetsAt, toString (w.window == w.window)]

def windowRefView (w : Spec.WindowRef) : List String :=
  [toString (w.scope == w.scope), w.owner, w.limit, toString w.start, toString w.resetsAt]

def recordView (r : Spec.ChargeRecord) : List String :=
  [r.requestId, r.user, r.plan, r.account.getD "", r.route, r.deployment, r.model,
   toString (r.metered == r.metered), toString r.cost.num, toString r.cost.den, toString r.costTier,
   toString r.charge.num, toString r.charge.den, toString (r.unit == r.unit), toString (sourceView r.source),
   toString r.chargeTier, toString (r.balance.isSome), toString r.labels.length,
   toString r.estimated.input, toString r.estimated.output]
  ++ r.windows.flatMap windowRefView

def billingView : Spec.Obs → List String
  | .invalidBilling e => [e.path, toString (problemView e.problem)]
  | .admitted _ _ ws => ws.flatMap statusView
  | .billingRefused _ r => r.headers.map (·.1)
  | .charged r => recordView r
  | .chargeError e => [toString (chargeErrorView e)]
  | _ => []

theorem billingView_eq (i : Spec.Input) (hm : ∀ h, i.handle? = some h → h.Made) :
    billingView (Impl.run i) = billingView (Spec.answer i) := by
  rw [run_eq i hm]

/-- What the binary `app` prints of a ledger observation: the error, every mark, record time,
webhook and header field. -/
def markView (m : Spec.Mark) : List String :=
  [toString (m.kind == m.kind), toString (m.scope == m.scope), m.owner, m.limit, toString m.start]

def webhookView : Spec.Webhook → List String
  | .limitWarning rid _ _ _ _ _ => ["w", rid]
  | .limitReached rid _ _ _ _ _ => ["r", rid]
  | .balanceLow id _ _ _ _ => ["b", id]
  | .requestRefused rid _ _ _ _ => ["x", rid]
  | .usageRecorded r => ["u", toString r.time]

def headersView (h : Spec.ChargeHeaders) : List String :=
  [toString h.cost.num, toString h.charge.num, toString (h.unit == h.unit), toString h.charged,
   toString h.tightest.isSome, toString h.balance.isSome, h.deployment, h.user]

def ledgerView : Spec.Obs → List String
  | .ledgerStepped L _ hs h =>
    L.marks.flatMap markView ++ L.records.map (fun r => toString r.time) ++ hs.flatMap webhookView
      ++ (h.map headersView).getD []
  | .ledgerError (.emptyId f) => [f]
  | .ledgerError (.zeroDenominator p) => [p]
  | _ => []

theorem ledgerView_eq (i : Spec.Input) (hm : ∀ h, i.handle? = some h → h.Made) :
    ledgerView (Impl.run i) = ledgerView (Spec.answer i) := by
  rw [run_eq i hm]

/-- What the binary `app` prints of a handle or report observation: the handle's config (the
session reads deployments' profiles from it), every group's key and sums, the total. -/
def sumsView (s : Spec.ReportSums) : List String :=
  [toString s.requests, toString (s.tokens == s.tokens), toString s.cost.num, toString s.cost.den]
  ++ s.charges.flatMap fun c => [toString (c.unit == c.unit), toString c.charge.num, toString c.charge.den]

def reportView : Spec.Obs → List String
  | .loaded h => [toString (h.config == h.config)]
  | .noBilling => ["no_billing"]
  | .reported gs t => gs.flatMap (fun g => g.key.getD "" :: sumsView g.sums) ++ sumsView t
  | _ => []

theorem reportView_eq (i : Spec.Input) (hm : ∀ h, i.handle? = some h → h.Made) :
    reportView (Impl.run i) = reportView (Spec.answer i) := by
  rw [run_eq i hm]

/-- What the binary `app` prints of a dialect, a chat request read and a meter value. -/
def dialectName : Spec.Dialect → String
  | .chat => "chat"
  | .responses => "responses"
  | .anthropic => "anthropic"
  | .gemini => "gemini"
  | .interactions => "interactions"
  | .converse => "converse"
  | .cohere => "cohere"
  | .ollama => "ollama"

def extraView : Spec.Obs → List String
  | .dialect d => [dialectName d]
  | .unknownDeployment d => [d]
  | .meterValue v c => [toString v, toString c.num, toString c.den]
  | _ => []

theorem extraView_eq (i : Spec.Input) (hm : ∀ h, i.handle? = some h → h.Made) :
    extraView (Impl.run i) = extraView (Spec.answer i) := by
  rw [run_eq i hm]

/-- What the binary `app` prints of a stream report: each side of the usage read, the images, the
tool calls, the bytes forwarded, the phase. -/
def phaseView : Spec.StreamPhase → Nat
  | .streaming => 0
  | .completed => 1
  | .interrupted => 2
  | .failed => 3

def streamView : Spec.Obs → List String
  | .streamReported r =>
    ((r.usage.input.map fun x => [toString x.input, toString x.cacheRead, toString x.cacheWrite]).getD [])
    ++ ((r.usage.output.map fun x => [toString x.output, toString x.reasoning]).getD [])
    ++ [toString r.images, toString r.forwarded, toString (phaseView r.phase)]
    ++ r.toolCalls.map (fun t => toString (t == t))
  | _ => []

theorem streamView_eq (i : Spec.Input) (hm : ∀ h, i.handle? = some h → h.Made) :
    streamView (Impl.run i) = streamView (Spec.answer i) := by
  rw [run_eq i hm]

theorem correct : Forma.Correct Spec.spec Impl.run :=
  Forma.correct_iff.mpr fun i =>
    ⟨fun hm => (fun _ _ _ _ _ _ _ _ => run_eq i hm) (visible_eq i hm) (text_eq "" .null) (routeView_eq i hm)
      (billingView_eq i hm) (ledgerView_eq i hm) (reportView_eq i hm) (extraView_eq i hm)
      (streamView_eq i hm),
     unestimated i⟩

end Final
