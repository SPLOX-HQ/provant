import Spec.Billing
/-
Meter values: an exact amount made a whole number of a meter's unit, the remainder carried to the
next amount of the same customer and meter. In words: docs/SPEC.md, section "Meter values".
-/
namespace Spec.Meter

/-- The `meterValue` command. An amount, then a carry, of denominator 0 is refused by name. The
amount in USD is converted to the unit (`convert ... toUnit`; a unit without USD value is
`notConvertible`) and the carry added, exactly: `t`. With `floor`, the value is the largest whole
number not above `t`, and the carry left is `t` minus it, in lowest terms (in `[0, 1)`). -/
def meterObs (amount : Ratio) (u : BillingUnit) (carry : Ratio) : Rounding → Obs
  | .floor =>
    if amount.den = 0 then .ledgerError (.zeroDenominator "amount")
    else if carry.den = 0 then .ledgerError (.zeroDenominator "carry")
    else match Billing.convert u amount .toUnit with
      | none => .notConvertible u
      | some x =>
        let t := Ratio.add x carry
        .meterValue (t.num / t.den) (Ratio.norm ⟨t.num % t.den, t.den⟩)

end Spec.Meter
