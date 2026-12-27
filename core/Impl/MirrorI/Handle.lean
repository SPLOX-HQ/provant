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
import Impl.MirrorI.Billing
import Impl.MirrorI.Ledger
import Impl.MirrorI.Usage
import Impl.MirrorI.Explain

/-
Impl.MirrorI.Handle: the definitions of Impl.Handle that reach a recursion whose depth grows with
the input, written again on loops. Each `f` is here as `fR`, which calls the R versions (the loops
themselves are in Impl/Prim and Impl/PrimI), and `fR_eq : @fR = @f` proves the two equal. Maintained
by hand: a change of `f` needs the same change here, and the proof fails until it is made.
-/

namespace Impl

open Spec

def loadR (c : Config) (b : Option Billing) : Obs :=
  let cb := c.basis
  match checkFastR cb with
  | some e => .invalidConfig e
  | none =>
    match b with
    | none => .loaded (Handle.makeR c none)
    | some bs =>
      match BillingCheck.checkFastB cb bs with
      | some e => .invalidBilling e
      | none => .loaded (Handle.makeR c (some bs))

theorem loadR_eq : @_root_.Impl.loadR = @_root_.Impl.load := by
  first
  | (delta _root_.Impl.loadR; (try simp only [Impl.checkFastR_eq, Spec.Handle.makeR_eq]); (try rfl); done)
  | (delta _root_.Impl.loadR _root_.Impl.load; (try simp only [Impl.checkFastR_eq, Spec.Handle.makeR_eq]); (try rfl); done)
  | (delta _root_.Impl.loadR _root_.Impl.loadR._f _root_.Impl.load _root_.Impl.load._f; (try simp only [Impl.checkFastR_eq, Spec.Handle.makeR_eq]); (try rfl); done)
  | (delta _root_.Impl.loadR _root_.Impl.loadR._unary _root_.Impl.load _root_.Impl.load._unary; (try simp only [Impl.checkFastR_eq, Spec.Handle.makeR_eq]); (try rfl); done)

def routeHR (h : Handle) (q : RouteAsk) : Obs :=
  .routed (decideFR noBudget { q.query h.config with config := h.basis, random := q.random % 4294967296 })

theorem routeHR_eq : @_root_.Impl.routeHR = @_root_.Impl.routeH := by
  first
  | (delta _root_.Impl.routeHR; (try simp only [Impl.decideFR_eq, Spec.featuresR_eq]); (try rfl); done)
  | (delta _root_.Impl.routeHR _root_.Impl.routeH; (try simp only [Impl.decideFR_eq, Spec.featuresR_eq]); (try rfl); done)
  | (delta _root_.Impl.routeHR _root_.Impl.routeHR._f _root_.Impl.routeH _root_.Impl.routeH._f; (try simp only [Impl.decideFR_eq, Spec.featuresR_eq]); (try rfl); done)
  | (delta _root_.Impl.routeHR _root_.Impl.routeHR._unary _root_.Impl.routeH _root_.Impl.routeH._unary; (try simp only [Impl.decideFR_eq, Spec.featuresR_eq]); (try rfl); done)

def admitMoneyFR (c0 : Config) (q : RouteQuery) (bq : BillingQuery) (w : Billing.Who)
    (feat : Json → Features := featuresR) : Obs :=
  let refuse := fun (r : BillingRefusal) => Obs.billingRefused r r.replyR
  if w.rpm.any (· ≤ bq.requests) then refuse (.rpmReached (w.rpm.getD 0) (q.now + 60)) else
  if w.tpm.any (· ≤ bq.tokens) then refuse (.tpmReached (w.tpm.getD 0) (q.now + 60)) else
  if !w.windowed q.now then refuse (.unknownUser w.user.id) else
  let ws := w.statuses bq.counters q.now
  let rb := Billing.routeHas c0 q.request Billing.readsBudget
  let B := fun sc l t => rb && Billing.budgetOf ws sc l t
  let d := decideFR B q feat
  let sent := (Billing.sentTo d).isSome
  match ws.find? fun s => s.reached && !(sent && Billing.routeHas c0 q.request (Billing.readsLimit s.scope s.limit)) with
  | some s => refuse (.limitReached s)
  | none =>
    let owner := match w.user.account with
      | some a => (Scope.account, a)
      | none => (Scope.user, w.user.id)
    if w.plan.prepaid && !Billing.positive bq.balance w.plan.overdraft then
      refuse (.balanceExhausted owner.1 owner.2 ((bq.balance.filter (·.den != 0)).getD ⟨0, 1⟩) w.plan.overdraft)
    else .admitted w.user.id d ws

theorem admitMoneyFR_eq : @_root_.Impl.admitMoneyFR = @_root_.Impl.admitMoneyF := by
  first
  | (delta _root_.Impl.admitMoneyFR; (try simp only [Impl.decideFR_eq, Spec.BillingRefusal.replyR_eq, Spec.featuresR_eq]); (try rfl); done)
  | (delta _root_.Impl.admitMoneyFR _root_.Impl.admitMoneyF; (try simp only [Impl.decideFR_eq, Spec.BillingRefusal.replyR_eq, Spec.featuresR_eq]); (try rfl); done)
  | (delta _root_.Impl.admitMoneyFR _root_.Impl.admitMoneyFR._f _root_.Impl.admitMoneyF _root_.Impl.admitMoneyF._f; (try simp only [Impl.decideFR_eq, Spec.BillingRefusal.replyR_eq, Spec.featuresR_eq]); (try rfl); done)
  | (delta _root_.Impl.admitMoneyFR _root_.Impl.admitMoneyFR._unary _root_.Impl.admitMoneyF _root_.Impl.admitMoneyF._unary; (try simp only [Impl.decideFR_eq, Spec.BillingRefusal.replyR_eq, Spec.featuresR_eq]); (try rfl); done)

def admitRestFR (c0 : Config) (q : RouteQuery) (bq : BillingQuery) (w : Billing.Who)
    (feat : Json → Features := featuresR) : Obs :=
  let refuse := fun (r : BillingRefusal) => Obs.billingRefused r r.replyR
  match q.request.getStr "model", w.keyRoutes with
  | some r, some rs => if !rs.contains r then refuse (.routeNotInKey r) else admitMoneyFR c0 q bq w feat
  | _, _ => admitMoneyFR c0 q bq w feat

theorem admitRestFR_eq : @_root_.Impl.admitRestFR = @_root_.Impl.admitRestF := by
  first
  | (delta _root_.Impl.admitRestFR; (try simp only [Impl.admitMoneyFR_eq, Spec.BillingRefusal.replyR_eq, Spec.featuresR_eq]); (try rfl); done)
  | (delta _root_.Impl.admitRestFR _root_.Impl.admitRestF; (try simp only [Impl.admitMoneyFR_eq, Spec.BillingRefusal.replyR_eq, Spec.featuresR_eq]); (try rfl); done)
  | (delta _root_.Impl.admitRestFR _root_.Impl.admitRestFR._f _root_.Impl.admitRestF _root_.Impl.admitRestF._f; (try simp only [Impl.admitMoneyFR_eq, Spec.BillingRefusal.replyR_eq, Spec.featuresR_eq]); (try rfl); done)
  | (delta _root_.Impl.admitRestFR _root_.Impl.admitRestFR._unary _root_.Impl.admitRestF _root_.Impl.admitRestF._unary; (try simp only [Impl.admitMoneyFR_eq, Spec.BillingRefusal.replyR_eq, Spec.featuresR_eq]); (try rfl); done)

def admitCheckedFR (c0 : Config) (q : RouteQuery) (bq : BillingQuery) (feat : Json → Features := featuresR) : Obs :=
  let b := bq.billing
  let refuse := fun (r : BillingRefusal) => Obs.billingRefused r r.replyR
  match Billing.who b bq.user with
  | .error r => refuse r
  | .ok w =>
    let route := q.request.getStr "model"
    if w.user.frozen then refuse (.frozen .user w.user.id) else
    match w.account.filter (·.frozen) with
    | some a => refuse (.frozen .account a.id)
    | none =>
    match route, w.plan.routes with
    | some r, some rs => if !rs.contains r then refuse (.routeNotInPlan r w.plan.name) else admitRestFR c0 q bq w feat
    | _, _ => admitRestFR c0 q bq w feat

theorem admitCheckedFR_eq : @_root_.Impl.admitCheckedFR = @_root_.Impl.admitCheckedF := by
  first
  | (delta _root_.Impl.admitCheckedFR; (try simp only [Impl.admitRestFR_eq, Spec.BillingRefusal.replyR_eq, Spec.featuresR_eq]); (try rfl); done)
  | (delta _root_.Impl.admitCheckedFR _root_.Impl.admitCheckedF; (try simp only [Impl.admitRestFR_eq, Spec.BillingRefusal.replyR_eq, Spec.featuresR_eq]); (try rfl); done)
  | (delta _root_.Impl.admitCheckedFR _root_.Impl.admitCheckedFR._f _root_.Impl.admitCheckedF _root_.Impl.admitCheckedF._f; (try simp only [Impl.admitRestFR_eq, Spec.BillingRefusal.replyR_eq, Spec.featuresR_eq]); (try rfl); done)
  | (delta _root_.Impl.admitCheckedFR _root_.Impl.admitCheckedFR._unary _root_.Impl.admitCheckedF _root_.Impl.admitCheckedF._unary; (try simp only [Impl.admitRestFR_eq, Spec.BillingRefusal.replyR_eq, Spec.featuresR_eq]); (try rfl); done)

def admitHR (h : Handle) (q : RouteAsk) (b : BillingAsk) : Obs :=
  match h.billing with
  | some bl =>
    let q0 := q.query h.config
    admitCheckedFR h.config { q0 with config := h.basis, random := q0.random % 4294967296 } (b.query bl)
  | none => .noBilling

theorem admitHR_eq : @_root_.Impl.admitHR = @_root_.Impl.admitH := by
  first
  | (delta _root_.Impl.admitHR; (try simp only [Impl.admitCheckedFR_eq, Spec.featuresR_eq]); (try rfl); done)
  | (delta _root_.Impl.admitHR _root_.Impl.admitH; (try simp only [Impl.admitCheckedFR_eq, Spec.featuresR_eq]); (try rfl); done)
  | (delta _root_.Impl.admitHR _root_.Impl.admitHR._f _root_.Impl.admitH _root_.Impl.admitH._f; (try simp only [Impl.admitCheckedFR_eq, Spec.featuresR_eq]); (try rfl); done)
  | (delta _root_.Impl.admitHR _root_.Impl.admitHR._unary _root_.Impl.admitH _root_.Impl.admitH._unary; (try simp only [Impl.admitCheckedFR_eq, Spec.featuresR_eq]); (try rfl); done)

def chargeHR (h : Handle) (q : ChargeQuery) : Obs :=
  match h.billing with
  | some bl => Billing.chargeCheckedR h.basis bl q
  | none => .noBilling

theorem chargeHR_eq : @_root_.Impl.chargeHR = @_root_.Impl.chargeH := by
  first
  | (delta _root_.Impl.chargeHR; (try simp only [Spec.Billing.chargeCheckedR_eq]); (try rfl); done)
  | (delta _root_.Impl.chargeHR _root_.Impl.chargeH; (try simp only [Spec.Billing.chargeCheckedR_eq]); (try rfl); done)
  | (delta _root_.Impl.chargeHR _root_.Impl.chargeHR._f _root_.Impl.chargeH _root_.Impl.chargeH._f; (try simp only [Spec.Billing.chargeCheckedR_eq]); (try rfl); done)
  | (delta _root_.Impl.chargeHR _root_.Impl.chargeHR._unary _root_.Impl.chargeH _root_.Impl.chargeH._unary; (try simp only [Spec.Billing.chargeCheckedR_eq]); (try rfl); done)

def ledgerStepHR (h : Handle) (s : LedgerCfg) (L : Ledger) (e : LedgerEvent) : Obs :=
  match h.billing with
  | some bl =>
    match Ledger.malformed s L e with
    | some err => .ledgerError err
    | none => let (L', ws, hs, hd) := Ledger.stepR bl s L e; .ledgerStepped L' ws hs hd
  | none => .noBilling

theorem ledgerStepHR_eq : @_root_.Impl.ledgerStepHR = @_root_.Impl.ledgerStepH := by
  first
  | (delta _root_.Impl.ledgerStepHR; (try simp only [Spec.Ledger.stepR_eq]); (try rfl); done)
  | (delta _root_.Impl.ledgerStepHR _root_.Impl.ledgerStepH; (try simp only [Spec.Ledger.stepR_eq]); (try rfl); done)
  | (delta _root_.Impl.ledgerStepHR _root_.Impl.ledgerStepHR._f _root_.Impl.ledgerStepH _root_.Impl.ledgerStepH._f; (try simp only [Spec.Ledger.stepR_eq]); (try rfl); done)
  | (delta _root_.Impl.ledgerStepHR _root_.Impl.ledgerStepHR._unary _root_.Impl.ledgerStepH _root_.Impl.ledgerStepH._unary; (try simp only [Spec.Ledger.stepR_eq]); (try rfl); done)

def usageViewHR (h : Handle) (u : UserRef) (cs : List Counter) (bal : Option Amount) (now : Nat) : Obs :=
  match h.billing with
  | some bl =>
    match Billing.who bl u with
    | .error _ => .unknownBillingUser u
    | .ok wh =>
      if !wh.windowed now then .unknownBillingUser u else
      let ws := Ledger.uses wh cs now
      .usageViewed wh.user.id ws (Ledger.tightestR ws)
        (if wh.plan.prepaid then some (bal.getD Ledger.zero) else none)
  | none => .noBilling

theorem usageViewHR_eq : @_root_.Impl.usageViewHR = @_root_.Impl.usageViewH := by
  first
  | (delta _root_.Impl.usageViewHR; (try simp only [Spec.Ledger.tightestR_eq]); (try rfl); done)
  | (delta _root_.Impl.usageViewHR _root_.Impl.usageViewH; (try simp only [Spec.Ledger.tightestR_eq]); (try rfl); done)
  | (delta _root_.Impl.usageViewHR _root_.Impl.usageViewHR._f _root_.Impl.usageViewH _root_.Impl.usageViewH._f; (try simp only [Spec.Ledger.tightestR_eq]); (try rfl); done)
  | (delta _root_.Impl.usageViewHR _root_.Impl.usageViewHR._unary _root_.Impl.usageViewH _root_.Impl.usageViewH._unary; (try simp only [Spec.Ledger.tightestR_eq]); (try rfl); done)

def usageHR (h : Handle) (d : String) (r : NativeResponse) : Obs :=
  match h.basis.info d with
  | none => .usageError (.unknownDeployment d)
  | some (_, p, m) =>
    match Spec.Usage.ofResponseR p.module r with
    | .error e => .usageError e
    | .ok u => let (cost, t) := m.price.cost u; .usage u cost t

theorem usageHR_eq : @_root_.Impl.usageHR = @_root_.Impl.usageH := by
  first
  | (delta _root_.Impl.usageHR; (try simp only [Spec.Usage.ofResponseR_eq]); (try rfl); done)
  | (delta _root_.Impl.usageHR _root_.Impl.usageH; (try simp only [Spec.Usage.ofResponseR_eq]); (try rfl); done)
  | (delta _root_.Impl.usageHR _root_.Impl.usageHR._f _root_.Impl.usageH _root_.Impl.usageH._f; (try simp only [Spec.Usage.ofResponseR_eq]); (try rfl); done)
  | (delta _root_.Impl.usageHR _root_.Impl.usageHR._unary _root_.Impl.usageH _root_.Impl.usageH._unary; (try simp only [Spec.Usage.ofResponseR_eq]); (try rfl); done)

end Impl
