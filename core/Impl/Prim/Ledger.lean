import Spec
/-
Impl.Prim.Ledger: `Spec.Ledger.tightest` as a right fold (`List.foldr`, which the compiler runs as
a loop over an array) instead of one stack frame per window.
Contract: `tightestR_eq : @tightestR = @tightest`.
-/
namespace Spec.Ledger

def tightestR (ws : List WindowUse) : Option WindowUse :=
  ws.foldr (fun w r => match r with
    | some v => if tighter v w then some v else some w
    | none => some w) none

theorem tightestR_eq : @tightestR = @tightest := by
  funext ws
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [tightest, ← ih]
    rfl

end Spec.Ledger
