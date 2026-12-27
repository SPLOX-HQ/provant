import Spec
import Impl.Router
import Impl.BillingCheck
/-
Stream reports and the charge of an answer: the specification's own functions (Spec/Answer.lean),
the config checked with `Impl.checkFast` and the billing section with
`Impl.BillingCheck.checkFastB`, as `charge` checks them (Impl/Billing.lean).

Contract: `streamReport_eq` (what a stream state reports), `chargeAnswer_eq` (the `chargeAnswer` command),
`chargeAnswerH_eq` (`chargeAnswerH`, for every handle).
-/
namespace Impl
open Spec

/-- The `streamReport` command's report (`Spec.Answer.report`). -/
def streamReport (st : StreamState) : StreamReport := Answer.report st

theorem streamReport_eq (st : StreamState) : streamReport st = Answer.report st := rfl

/-- The `chargeAnswer` command (`Spec.Answer.chargeAnswerObs`). -/
def chargeAnswer (c : Config) (b : Billing) (q : AnswerQuery) : Obs :=
  let c := c.basis
  match checkFast c with
  | some e => .invalidConfig e
  | none =>
    match BillingCheck.checkFastB c b with
    | some e => .invalidBilling e
    | none => Billing.recordOf c b q.user q.route q.deployment q.requestId q.time q.labels (Answer.meteredAnswer q)

theorem chargeAnswer_eq (c : Config) (b : Billing) (q : AnswerQuery) :
    chargeAnswer c b q = Answer.chargeAnswerObs c b q := by
  simp only [chargeAnswer, Answer.chargeAnswerObs, checkFast_eq, BillingCheck.checkFastB_eq]
  cases (Config.basis c).check <;> rfl

/-- The `chargeAnswerH` command: the record of what `meteredAnswer` meters on the handle's basis. -/
def chargeAnswerH (h : Handle) (q : AnswerQuery) : Obs :=
  match h.billing with
  | some bl => Billing.recordOf h.basis bl q.user q.route q.deployment q.requestId q.time q.labels
      (Answer.meteredAnswer q)
  | none => .noBilling

theorem chargeAnswerH_eq (h : Handle) (q : AnswerQuery) :
    chargeAnswerH h q = (match h.billing with
      | some bl => Billing.recordOf h.basis bl q.user q.route q.deployment q.requestId q.time q.labels
          (Answer.meteredAnswer q)
      | none => .noBilling) := rfl

end Impl
