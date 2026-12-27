import Spec.Settle
/-
The `settle` and `receipt` commands. Settle.correct checks these functions against Spec.Settle.
-/
namespace Impl.Settle
open Spec.PriceBooks Spec.Settle

def refused (status : Nat) : Bool := 400 ≤ status && status ≤ 499 && status != 408

def within (u max : Buckets) : Bool :=
  u.input ≤ max.input && u.cacheRead ≤ max.cacheRead && u.cacheWrite ≤ max.cacheWrite &&
  u.output ≤ max.output && u.reasoning ≤ max.reasoning

/-- The first reason not to debit an answer, if there is one. -/
def why (p : Policy) (a : Answer) : Option Reason :=
  if a.rejected then some .projectionRejected
  else if a.left && a.stream == some .cut then some .clientLeft
  else if a.stream == some .cut || a.stream == some .tooLarge then some .incompleteStream
  else if a.estimated then some .estimatedUsage
  else if p == .reserved && !a.hold.any (fun h => h.amount ≤ h.held) then some .exceedsReservation
  else if !a.ceiling.any (within a.tokens) then some .usageOutsideContract
  else none

/-- The client left before the usage was known: under `postpaid` nothing is held, so nothing is open. -/
def stopped : Policy → Verdict
  | .postpaid => .cancel (some .clientLeft)
  | .reserved => .review .clientLeft

def verdict (p : Policy) : Attempt → Verdict
  | .unsent => .cancel none
  | .failed status left =>
    if status.any refused then .cancel none else if left then stopped p else .review .indeterminate
  | .answered a =>
    match why p a with
    | none => .commit
    | some .clientLeft => stopped p
    | some r => .review r

/-- The `receipt` command: what a wallet's answer confirms. -/
def receipt (op : Operation) (id : String) (books : List String) (a : Ack) : Receipt :=
  if op = .reserve ∧ (a.status = 402 ∨ a.status = 403) then .denied a.status
  else match if a.status = 200 then a.body else none with
    | none => .unconfirmed
    | some ms =>
      if ms.lookup "id" ≠ some id then .unconfirmed
      else if op ≠ .reserve then if ms.length = 1 then .confirmed "" else .unconfirmed
      else match ms.lookup "book" with
        | some b => if ms.length = 2 ∧ b ∈ books then .confirmed b else .unconfirmed
        | none => .unconfirmed

end Impl.Settle
