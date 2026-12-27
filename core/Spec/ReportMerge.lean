import Spec.Report
/-
The merge of partial reports: report answers, given back as data, added into one report answer,
exactly. In words: docs/SPEC.md, section "Report merge".
-/
namespace Spec

namespace Report

/-! ## Adding sums -/

/-- Sums added: requests added, token counts added field by field, cost added exactly (lowest
terms), and per unit present among all charge entries (`unitOf`, in unit order, two credits units
one unit when their rates are the same number) the charges of the entries in that unit added
(lowest terms). No sums: the zero sums. -/
def addSums (ss : List ReportSums) : ReportSums :=
  let cs := ss.flatMap (·.charges)
  { requests := (ss.map (·.requests)).foldr Nat.add 0
    tokens := ss.foldr (fun s acc => addTokens s.tokens acc) ⟨0, 0, 0, 0, 0⟩
    cost := (rsum (ss.map (·.cost))).norm
    charges := (sortUniq unitLt (cs.map fun c => unitOf c.unit)).map fun u =>
      ⟨u, (rsum ((cs.filter fun c => sameUnit c.unit u).map (·.charge))).norm⟩ }

/-! ## Defects: an amount of denominator 0 -/

/-- A credits rate of denominator 0. -/
def unitZero : BillingUnit → Bool
  | .credits r => r.den == 0
  | _ => false

/-- The path of the first defect among charge entries (`j`: the entry's index), each its charge
then its credits rate; `pre` the path of the sums. -/
def chargesZero (pre : String) : Nat → List UnitCharge → Option String
  | _, [] => none
  | j, c :: cs =>
    if c.charge.den = 0 then some (pre ++ ".charges[" ++ toString j ++ "].charge")
    else if unitZero c.unit then some (pre ++ ".charges[" ++ toString j ++ "].unit")
    else chargesZero pre (j + 1) cs

/-- The path of the first defect of a sums at path `pre`: its cost, then its charge entries. -/
def sumsZero (pre : String) (s : ReportSums) : Option String :=
  if s.cost.den = 0 then some (pre ++ ".cost") else chargesZero pre 0 s.charges

/-- The path of the first defect among the groups of part `i` (`j`: the group's index). -/
def groupsZero (i : Nat) : Nat → List ReportGroup → Option String
  | _, [] => none
  | j, g :: gs =>
    match sumsZero ("parts[" ++ toString i ++ "].groups[" ++ toString j ++ "].sums") g.sums with
    | some p => some p
    | none => groupsZero i (j + 1) gs

/-- The path of the first defect among the parts (`i`: the part's index): its groups in order,
then its total. -/
def partsZero : Nat → List ReportPart → Option String
  | _, [] => none
  | i, p :: ps =>
    match groupsZero i 0 p.groups with
    | some e => some e
    | none =>
      match sumsZero ("parts[" ++ toString i ++ "].total") p.total with
      | some e => some e
      | none => partsZero (i + 1) ps

/-! ## The command -/

/-- The `reportMerge` command: every amount given checked; then one group per key present in any
group of any part, in key order, its sums those of every group of that key in every part added;
the total the parts' totals added. -/
def mergeObs (parts : List ReportPart) : Obs :=
  match partsZero 0 parts with
  | some p => .ledgerError (.zeroDenominator p)
  | none =>
    let gs := parts.flatMap (·.groups)
    .reported ((sortUniq keyLt (gs.map (·.key))).map fun k =>
        ⟨k, addSums ((gs.filter fun g => g.key == k).map (·.sums))⟩)
      (addSums (parts.map (·.total)))

end Report

end Spec
