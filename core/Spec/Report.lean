import Spec.Billing
/-
The report: ledger rows of a period `[start, stop)` grouped by a key read from each row, each group's
sums and the sums of the whole period, exact. In words: docs/SPEC.md, section "Report".
-/
namespace Spec

namespace Report

/-- `x` put into a list sorted by `lt`, unless it is there already. -/
def insertUniq {α : Type} [DecidableEq α] (lt : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if x = y then y :: ys else if lt x y then x :: y :: ys else y :: insertUniq lt x ys

/-- The distinct elements of a list in ascending order of `lt`. -/
def sortUniq {α : Type} [DecidableEq α] (lt : α → α → Bool) (xs : List α) : List α :=
  xs.foldr (insertUniq lt) []

/-! ## Group keys -/

def pad2 (n : Nat) : String := if n < 10 then "0" ++ toString n else toString n

def pad4 (n : Nat) : String :=
  if n < 10 then "000" ++ toString n
  else if n < 100 then "00" ++ toString n
  else if n < 1000 then "0" ++ toString n
  else toString n

/-- The UTC calendar day of a moment (Unix seconds), `YYYY-MM-DD` (`Billing.civilFromDays`). -/
def dayOf (t : Nat) : String :=
  let z := t / 86400 + 719468
  let era := z / 146097
  let doe := z - era * 146097
  let yoe := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
  let doy := doe - (365 * yoe + yoe / 4 - yoe / 100)
  let mp := (5 * doy + 2) / 153
  let d := doy - (153 * mp + 2) / 5 + 1
  let m := if mp < 10 then mp + 3 else mp - 9
  let y := yoe + era * 400 + (if m ≤ 2 then 1 else 0)
  pad4 y ++ "-" ++ pad2 m ++ "-" ++ pad2 d

/-- The key of a row under a grouping; none: the row lacks the field (no account, no such label). -/
def keyOf (g : Grouping) (r : LedgerRecord) : Option String :=
  match g with
  | .user => some r.record.user
  | .account => r.record.account
  | .plan => some r.record.plan
  | .model => some r.record.model
  | .route => some r.record.route
  | .deployment => some r.record.deployment
  | .day => some (dayOf r.time)
  | .label k => (r.record.labels.find? (fun p => p.1 == k)).map (fun p => p.2)

/-- Key order: none first, then `String`'s `<`. -/
def keyLt : Option String → Option String → Bool
  | none, some _ => true
  | some a, some b => Decidable.decide (a < b)
  | _, _ => false

/-! ## Units -/

/-- A unit with its credits rate in lowest terms: the unit a charge entry is shown in. -/
def unitOf : BillingUnit → BillingUnit
  | .credits r => .credits r.norm
  | u => u

/-- Two units are the same unit: credits when their rates are the same number. -/
def sameUnit : BillingUnit → BillingUnit → Bool
  | .usd, .usd => true
  | .credits a, .credits b => a.num * b.den == b.num * a.den
  | .tokens, .tokens => true
  | .requests, .requests => true
  | _, _ => false

def unitRank : BillingUnit → Nat
  | .usd => 0
  | .credits _ => 1
  | .tokens => 2
  | .requests => 3

/-- Unit order: `usd`, `credits` by ascending rate, `tokens`, `requests`. -/
def unitLt : BillingUnit → BillingUnit → Bool
  | .credits a, .credits b => Ratio.lt a b
  | u, v => Decidable.decide (unitRank u < unitRank v)

/-! ## Sums -/

/-- The exact sum (not reduced). -/
def rsum (xs : List Ratio) : Ratio := xs.foldr Ratio.add Ratio.zero

def addTokens (a b : UsageRecord) : UsageRecord :=
  ⟨a.input + b.input, a.cacheRead + b.cacheRead, a.cacheWrite + b.cacheWrite, a.output + b.output,
    a.reasoning + b.reasoning⟩

def tokSum (rows : List LedgerRecord) : UsageRecord :=
  rows.foldr (fun r acc => addTokens r.record.metered.tokens acc) ⟨0, 0, 0, 0, 0⟩

/-- The sums of rows: their number, their token counts field by field, their cost in USD (lowest
terms), and per unit present (`unitOf`, in unit order) the sum of the charges of the rows in that
unit (lowest terms). -/
def sums (rows : List LedgerRecord) : ReportSums :=
  { requests := rows.length
    tokens := tokSum rows
    cost := (rsum (rows.map (·.record.cost))).norm
    charges := (sortUniq unitLt (rows.map fun r => unitOf r.record.unit)).map fun u =>
      ⟨u, (rsum ((rows.filter fun r => sameUnit r.record.unit u).map (·.record.charge))).norm⟩ }

/-! ## The command -/

/-- The first defect of a row (`i`: its index among all rows given): a cost, a charge or a credits
rate of denominator 0. -/
def defect (i : Nat) (r : LedgerRecord) : Option LedgerError :=
  let p := "rows[" ++ toString i ++ "].record."
  if r.record.cost.den = 0 then some (.zeroDenominator (p ++ "cost"))
  else if r.record.charge.den = 0 then some (.zeroDenominator (p ++ "charge"))
  else match r.record.unit with
    | .credits x => if x.den = 0 then some (.zeroDenominator (p ++ "unit")) else none
    | _ => none

/-- The first defect among the rows, in row order. -/
def firstDefect : Nat → List LedgerRecord → Option LedgerError
  | _, [] => none
  | i, r :: rs => (defect i r).or (firstDefect (i + 1) rs)

/-- Whether a row is in the period `[start, stop)`. -/
def inPeriod (start stop : Nat) (r : LedgerRecord) : Bool := Decidable.decide (start ≤ r.time ∧ r.time < stop)

/-- The `report` command: every row given checked; then the rows of the period, one group per key
present among them in key order, each with the sums of exactly its rows, and the sums of all of
them. -/
def reportObs (rows : List LedgerRecord) (start stop : Nat) (g : Grouping) : Obs :=
  match firstDefect 0 rows with
  | some e => .ledgerError e
  | none =>
    let rs := rows.filter (inPeriod start stop)
    .reported ((sortUniq keyLt (rs.map (keyOf g))).map fun k =>
        ⟨k, sums (rs.filter fun r => keyOf g r == k)⟩)
      (sums rs)

end Report

end Spec
