import Spec
import Impl.Router
import Impl.BillingCheck
/-
The ledger state rules: the two ledger commands as the specification says them (Spec/Ledger.lean),
the config checked with `Impl.checkFast` (Impl/Router.lean), the billing section with
`Impl.BillingCheck.checkFastB` (hash sets, Impl/BillingCheck.lean). The step itself and the usage
view are `Spec.Ledger.step` and `Spec.Ledger.uses` / `Spec.Ledger.tightest`.

Contract: `ledgerStep_eq`, `usageView_eq`.
-/
namespace Impl
open Spec

/-- The `ledgerStep` command (`Spec.Ledger.stepObs`). -/
def ledgerStep (c : Config) (b : Billing) (s : LedgerCfg) (L : Ledger) (e : LedgerEvent) : Obs :=
  let c := c.basis
  match checkFast c with
  | some err => .invalidConfig err
  | none =>
    match BillingCheck.checkFastB c b with
    | some err => .invalidBilling err
    | none =>
      match Ledger.malformed s L e with
      | some err => .ledgerError err
      | none => let (L', ws, hs, h) := Ledger.step b s L e; .ledgerStepped L' ws hs h

theorem ledgerStep_eq (c : Config) (b : Billing) (s : LedgerCfg) (L : Ledger) (e : LedgerEvent) :
    ledgerStep c b s L e = Ledger.stepObs c b s L e := by
  simp only [ledgerStep, Ledger.stepObs, checkFast_eq, BillingCheck.checkFastB_eq]
  cases (Config.basis c).check <;> rfl

/-- The `usageView` command (`Spec.Ledger.viewObs`). -/
def usageView (c : Config) (b : Billing) (u : UserRef) (cs : List Counter) (bal : Option Amount)
    (now : Nat) : Obs :=
  let c := c.basis
  match checkFast c with
  | some err => .invalidConfig err
  | none =>
    match BillingCheck.checkFastB c b with
    | some err => .invalidBilling err
    | none =>
      match Billing.who b u with
      | .error _ => .unknownBillingUser u
      | .ok wh =>
        if !wh.windowed now then .unknownBillingUser u else
        let ws := Ledger.uses wh cs now
        .usageViewed wh.user.id ws (Ledger.tightest ws)
          (if wh.plan.prepaid then some (bal.getD Ledger.zero) else none)

theorem usageView_eq (c : Config) (b : Billing) (u : UserRef) (cs : List Counter)
    (bal : Option Amount) (now : Nat) : usageView c b u cs bal now = Ledger.viewObs c b u cs bal now := by
  simp only [usageView, Ledger.viewObs, checkFast_eq, BillingCheck.checkFastB_eq]
  cases (Config.basis c).check <;> rfl

end Impl
