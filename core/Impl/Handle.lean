import Spec
import Impl.Router
import Impl.BillingCheck
import Impl.Billing
import Impl.Ledger
import Impl.Usage
import Impl.Explain
/-
The checked handle: `load` checks the config (in the basis) with `Impl.checkFast` and the billing
section with `Impl.BillingCheck.checkFastB`, then makes the handle as `Spec.Handle.make`. Each
command through a handle is its plain command (Impl/Router.lean, Impl/Billing.lean,
Impl/Ledger.lean, Impl/Usage.lean, Impl/Explain.lean) given the handle's config and billing section,
with the checks `load` already ran skipped: a handle `load` gave (`Handle.Made`) has a config whose
basis passes its check, a billing section that passes its check against that basis, and
`h.basis = h.config.basis` (`made_basis`, `made_check`, `made_checkB`), so each command goes
straight to the checked part of its plain command on `h.basis`.

Contract: `load_eq` for every config and billing section; `routeH_eq`, `admitH_eq`, `chargeH_eq`,
`ledgerStepH_eq`, `usageViewH_eq`, `usageH_eq`, `explainH_eq`: each what `Spec.answer` shows for its
command, for every handle `load` gave; `chargeH_unestimated`: through any handle, `chargeH` never
answers a record marked estimated.
-/
namespace Impl
open Spec

/-- The `load` command (`Spec.Handle.loadObs`). -/
def load (c : Config) (b : Option Billing) : Obs :=
  let cb := c.basis
  match checkFast cb with
  | some e => .invalidConfig e
  | none =>
    match b with
    | none => .loaded (Handle.make c none)
    | some bs =>
      match BillingCheck.checkFastB cb bs with
      | some e => .invalidBilling e
      | none => .loaded (Handle.make c (some bs))

theorem load_eq (c : Config) (b : Option Billing) : load c b = Handle.loadObs c b := by
  simp only [load, Handle.loadObs, checkFast_eq, BillingCheck.checkFastB_eq]
  cases (Config.basis c).check with
  | some e => rfl
  | none =>
    cases b with
    | none => rfl
    | some bs => cases Billing.check c.basis bs <;> rfl

/-- What `load` answering a handle says: the basis passes its check, the billing section (if any)
passes its check against the basis, and the handle is `Handle.make` of them. -/
theorem loaded_facts {c : Config} {b : Option Billing} {h : Handle} (e : Handle.loadObs c b = .loaded h) :
    c.basis.check = none ∧ (∀ bl, b = some bl → Billing.check c.basis bl = none) ∧
      Handle.make c b = h := by
  unfold Handle.loadObs at e
  cases hc : (Config.basis c).check with
  | some x => simp only [hc] at e; cases e
  | none =>
    simp only [hc] at e
    cases b with
    | none =>
      injection e with e
      exact ⟨rfl, (fun _ hb => nomatch hb), e⟩
    | some bs =>
      cases hk : Billing.check c.basis bs with
      | some x => simp only [hk] at e; cases e
      | none =>
        simp only [hk] at e
        injection e with e
        exact ⟨rfl, (fun bl hb => by cases hb; exact hk), e⟩

theorem made_check {h : Handle} (hm : h.Made) : h.config.basis.check = none := (loaded_facts hm).1

theorem made_basis {h : Handle} (hm : h.Made) : h.basis = h.config.basis :=
  (congrArg Handle.basis (loaded_facts hm).2.2).symm

theorem made_checkB {h : Handle} {bl : Billing} (hm : h.Made) (hb : h.billing = some bl) :
    Billing.check h.config.basis bl = none := (loaded_facts hm).2.1 bl hb

/-- `route` through a handle: the decision on the handle's basis, no check. -/
def routeH (h : Handle) (q : RouteAsk) : Obs :=
  .routed (decideF noBudget { q.query h.config with config := h.basis, random := q.random % 4294967296 })

theorem routeH_eq (h : Handle) (hm : h.Made) (q : RouteAsk) :
    routeH h q = routeObs { q.query h.config with config := h.config.basis, random := q.random % 4294967296 } := by
  simp only [routeH, routeObs, made_basis hm, made_check hm, decideF_eq, Spec.decide]

/-- `Billing.admitChecked`'s last part with the router's fast decision `decideF`. -/
def admitMoneyF (c0 : Config) (q : RouteQuery) (bq : BillingQuery) (w : Billing.Who)
    (feat : Json → Features := features) : Obs :=
  let refuse := fun (r : BillingRefusal) => Obs.billingRefused r r.reply
  if w.rpm.any (· ≤ bq.requests) then refuse (.rpmReached (w.rpm.getD 0) (q.now + 60)) else
  if w.tpm.any (· ≤ bq.tokens) then refuse (.tpmReached (w.tpm.getD 0) (q.now + 60)) else
  if !w.windowed q.now then refuse (.unknownUser w.user.id) else
  let ws := w.statuses bq.counters q.now
  let rb := Billing.routeHas c0 q.request Billing.readsBudget
  let B := fun sc l t => rb && Billing.budgetOf ws sc l t
  let d := decideF B q feat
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

theorem admitMoneyF_eq (c0 : Config) (q : RouteQuery) (bq : BillingQuery) (w : Billing.Who)
    (feat : Json → Features) :
    admitMoneyF c0 q bq w feat = Billing.admitChecked.admitMoney c0 q bq w feat := by
  unfold admitMoneyF; rw [decideF_eq]; rfl

def admitRestF (c0 : Config) (q : RouteQuery) (bq : BillingQuery) (w : Billing.Who)
    (feat : Json → Features := features) : Obs :=
  let refuse := fun (r : BillingRefusal) => Obs.billingRefused r r.reply
  match q.request.getStr "model", w.keyRoutes with
  | some r, some rs => if !rs.contains r then refuse (.routeNotInKey r) else admitMoneyF c0 q bq w feat
  | _, _ => admitMoneyF c0 q bq w feat

theorem admitRestF_eq (c0 : Config) (q : RouteQuery) (bq : BillingQuery) (w : Billing.Who)
    (feat : Json → Features) :
    admitRestF c0 q bq w feat = Billing.admitChecked.admitRest c0 q bq w feat := by
  unfold admitRestF; simp only [admitMoneyF_eq]; rfl

/-- `Billing.admitChecked` with the router's fast decision. -/
def admitCheckedF (c0 : Config) (q : RouteQuery) (bq : BillingQuery) (feat : Json → Features := features) : Obs :=
  let b := bq.billing
  let refuse := fun (r : BillingRefusal) => Obs.billingRefused r r.reply
  match Billing.who b bq.user with
  | .error r => refuse r
  | .ok w =>
    let route := q.request.getStr "model"
    if w.user.frozen then refuse (.frozen .user w.user.id) else
    match w.account.filter (·.frozen) with
    | some a => refuse (.frozen .account a.id)
    | none =>
    match route, w.plan.routes with
    | some r, some rs => if !rs.contains r then refuse (.routeNotInPlan r w.plan.name) else admitRestF c0 q bq w feat
    | _, _ => admitRestF c0 q bq w feat

theorem admitCheckedF_eq (c0 : Config) (q : RouteQuery) (bq : BillingQuery) (feat : Json → Features) :
    admitCheckedF c0 q bq feat = Billing.admitChecked c0 q bq feat := by
  unfold admitCheckedF; simp only [admitRestF_eq]; rfl

/-- `admit` through a handle: `Billing.admitChecked` on the handle's basis. -/
def admitH (h : Handle) (q : RouteAsk) (b : BillingAsk) : Obs :=
  match h.billing with
  | some bl =>
    let q0 := q.query h.config
    admitCheckedF h.config { q0 with config := h.basis, random := q0.random % 4294967296 } (b.query bl)
  | none => .noBilling

theorem admitH_eq (h : Handle) (hm : h.Made) (q : RouteAsk) (b : BillingAsk) :
    admitH h q b = (match h.billing with
      | some bl => Billing.admitObs (q.query h.config) (b.query bl)
      | none => .noBilling) := by
  unfold admitH
  cases hb : h.billing with
  | none => rfl
  | some bl =>
    simp only [admitCheckedF_eq, Billing.admitObs, made_basis hm]
    have e1 := made_check hm
    have e2 := made_checkB hm hb
    simp only [RouteAsk.query, BillingAsk.query] at e1 e2 ⊢
    rw [e1, e2]

/-- `charge` through a handle: `Billing.chargeChecked` on the handle's basis. -/
def chargeH (h : Handle) (q : ChargeQuery) : Obs :=
  match h.billing with
  | some bl => Billing.chargeChecked h.basis bl q
  | none => .noBilling

theorem chargeH_eq (h : Handle) (hm : h.Made) (q : ChargeQuery) :
    chargeH h q = (match h.billing with
      | some bl => Billing.chargeObs h.config bl q
      | none => .noBilling) := by
  unfold chargeH
  cases hb : h.billing with
  | none => rfl
  | some bl =>
    simp only [Billing.chargeObs, made_basis hm, made_check hm, made_checkB hm hb]

theorem reach_err (c : Config) (b : Billing) (user : UserRef) (d : String) (time : Nat) (o : Obs)
    (h : Billing.reach c b user d time = .error o) : ∀ r, o ≠ .charged r := by
  intro r
  unfold Billing.reach at h
  split at h
  · cases h; intro h'; cases h'
  · cases h; intro h'; cases h'
  · cases h; intro h'; cases h'
  · split at h
    · cases h; intro h'; cases h'
    · split at h
      · cases h; intro h'; cases h'
      · cases h

theorem recordOf_charged (c : Config) (b : Billing) (user : UserRef) (route d rid : String) (time : Nat)
    (labels : List (String × String))
    (meter : Module → ModelCfg → Except UsageError (Metered × Bool × Estimated)) (r : ChargeRecord)
    (h : Billing.recordOf c b user route d rid time labels meter = .charged r) :
    ∃ mod m x emb, meter mod m = .ok (x, emb, r.estimated) := by
  unfold Billing.recordOf at h
  split at h
  · rename_i o ho
    exact absurd h (reach_err _ _ _ _ _ _ ho r)
  · split at h
    · cases h
    · rename_i x emb est hx
      cases h
      exact ⟨_, _, x, emb, hx⟩

theorem chargeChecked_unestimated (c : Config) (b : Billing) (q : ChargeQuery) (r : ChargeRecord)
    (h : Billing.chargeChecked c b q = .charged r) : r.estimated = ⟨false, false⟩ := by
  obtain ⟨mod, m, x, emb, hx⟩ := recordOf_charged _ _ _ _ _ _ _ _ _ r h
  cases hm : Billing.metered mod q.response with
  | error e => rw [hm] at hx; cases hx
  | ok y =>
    rw [hm] at hx
    simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at hx
    exact hx.2.2.symm

/-- `chargeH` never answers a record marked estimated, through any handle (`Spec.Unestimated`). -/
theorem chargeH_unestimated (h : Handle) (q : ChargeQuery) (r : ChargeRecord)
    (hc : chargeH h q = .charged r) : r.estimated = ⟨false, false⟩ := by
  unfold chargeH at hc
  cases hb : h.billing with
  | none => rw [hb] at hc; cases hc
  | some bl => rw [hb] at hc; exact chargeChecked_unestimated _ _ _ r hc

/-- `ledgerStep` through a handle: the step itself. -/
def ledgerStepH (h : Handle) (s : LedgerCfg) (L : Ledger) (e : LedgerEvent) : Obs :=
  match h.billing with
  | some bl =>
    match Ledger.malformed s L e with
    | some err => .ledgerError err
    | none => let (L', ws, hs, hd) := Ledger.step bl s L e; .ledgerStepped L' ws hs hd
  | none => .noBilling

theorem ledgerStepH_eq (h : Handle) (hm : h.Made) (s : LedgerCfg) (L : Ledger) (e : LedgerEvent) :
    ledgerStepH h s L e = (match h.billing with
      | some bl => Ledger.stepObs h.config bl s L e
      | none => .noBilling) := by
  unfold ledgerStepH
  cases hb : h.billing with
  | none => rfl
  | some bl =>
    simp only [Ledger.stepObs, made_check hm, made_checkB hm hb]
    rfl

/-- `usageView` through a handle: the view itself. -/
def usageViewH (h : Handle) (u : UserRef) (cs : List Counter) (bal : Option Amount) (now : Nat) : Obs :=
  match h.billing with
  | some bl =>
    match Billing.who bl u with
    | .error _ => .unknownBillingUser u
    | .ok wh =>
      if !wh.windowed now then .unknownBillingUser u else
      let ws := Ledger.uses wh cs now
      .usageViewed wh.user.id ws (Ledger.tightest ws)
        (if wh.plan.prepaid then some (bal.getD Ledger.zero) else none)
  | none => .noBilling

theorem usageViewH_eq (h : Handle) (hm : h.Made) (u : UserRef) (cs : List Counter) (bal : Option Amount) (now : Nat) :
    usageViewH h u cs bal now = (match h.billing with
      | some bl => Ledger.viewObs h.config bl u cs bal now
      | none => .noBilling) := by
  unfold usageViewH
  cases hb : h.billing with
  | none => rfl
  | some bl =>
    simp only [Ledger.viewObs, made_check hm, made_checkB hm hb]
    rfl

/-- `usage` through a handle: on the handle's basis, no check. -/
def usageH (h : Handle) (d : String) (r : NativeResponse) : Obs :=
  match h.basis.info d with
  | none => .usageError (.unknownDeployment d)
  | some (_, p, m) =>
    match Spec.Usage.ofResponse p.module r with
    | .error e => .usageError e
    | .ok u => let (cost, t) := m.price.cost u; .usage u cost t

theorem usageH_eq (h : Handle) (hm : h.Made) (d : String) (r : NativeResponse) :
    usageH h d r = usageObs h.config.basis d r := by
  unfold usageH usageObs
  rw [made_basis hm, made_check hm]; rfl

/-- `explain` through a handle: on the handle's basis, no check. -/
def explainH (h : Handle) (r : String) (props : List Property) : Obs :=
  match h.basis.route? r with
  | none => .noSuchRoute r
  | some rc =>
    let paths := Spec.explainPaths h.basis rc
    .explained paths (props.map (Spec.checkProperty h.basis paths))

theorem explainH_eq (h : Handle) (hm : h.Made) (r : String) (props : List Property) :
    explainH h r props = explainObs h.config.basis r props := by
  unfold explainH explainObs
  rw [made_basis hm, made_check hm]; rfl

end Impl
