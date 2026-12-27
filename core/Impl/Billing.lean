import Spec
import Impl.Router
import Impl.BillingCheck
/-
Billing: the four billing commands as the specification says them (Spec/Billing.lean), the config
checked with `Impl.checkFast` (Impl/Router.lean), the billing section with
`Impl.BillingCheck.checkFastB` (hash sets, Impl/BillingCheck.lean). The router's decision under the
budget oracle is `Spec.decideB` itself.

Contract: `admit_eq`, `charge_eq`, `convert_eq`, `windowOf_eq`.
-/
namespace Impl
open Spec

/-- The `admit` command (`Spec.Billing.admitObs`). -/
def admit (q : RouteQuery) (bq : BillingQuery) (feat : Json → Features := features) : Obs :=
  let c := q.config
  let q := { q with config := q.config.basis, random := q.random % 4294967296 }
  match checkFast q.config with
  | some e => .invalidConfig e
  | none =>
    match BillingCheck.checkFastB q.config bq.billing with
    | some e => .invalidBilling e
    | none => Billing.admitChecked c q bq feat

theorem admit_eq (q : RouteQuery) (bq : BillingQuery) (feat : Json → Features := features) :
    admit q bq feat = Billing.admitObs q bq feat := by
  simp only [admit, Billing.admitObs, checkFast_eq, BillingCheck.checkFastB_eq]
  cases (Config.basis q.config).check <;> rfl

/-- The `charge` command (`Spec.Billing.chargeObs`). -/
def charge (c : Config) (b : Billing) (q : ChargeQuery) : Obs :=
  let c := c.basis
  match checkFast c with
  | some e => .invalidConfig e
  | none =>
    match BillingCheck.checkFastB c b with
    | some e => .invalidBilling e
    | none => Billing.chargeChecked c b q

theorem charge_eq (c : Config) (b : Billing) (q : ChargeQuery) : charge c b q = Billing.chargeObs c b q := by
  simp only [charge, Billing.chargeObs, checkFast_eq, BillingCheck.checkFastB_eq]
  cases (Config.basis c).check <;> rfl

/-- The `convert` command. -/
def convert (u : BillingUnit) (x : Ratio) (d : Direction) : Obs :=
  if x.den = 0 then .ledgerError (.zeroDenominator "amount") else
  match Billing.convert u x d with
  | some y => .converted y
  | none => .notConvertible u

theorem convert_eq (u : BillingUnit) (x : Ratio) (d : Direction) :
    convert u x d = (if x.den = 0 then .ledgerError (.zeroDenominator "amount") else
      match Billing.convert u x d with
      | some y => .converted y
      | none => .notConvertible u) := rfl

/-- The `windowOf` command. -/
def windowOf (k : WindowKind) (a n : Nat) : Obs :=
  match Billing.windowOf k a n with
  | some (s, e) => .window s e
  | none => .noWindow

theorem windowOf_eq (k : WindowKind) (a n : Nat) :
    windowOf k a n = (match Billing.windowOf k a n with
      | some (s, e) => .window s e
      | none => .noWindow) := rfl

end Impl
