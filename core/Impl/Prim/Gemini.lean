import Impl.Mirror.Gemini
/-
Impl.Prim.Gemini: `Spec.Gemini.parts` by loops: the results made so far are pushed onto an Array.
Contract: `fR_eq : @fR = @f` for each.
-/
namespace Spec.Gemini
open Json

def partsA (x : Ctx) (k : Nat) (acc : Array GPart) : Bool → List (Nat × Part) → Except Reject (Array GPart)
  | _, [] => pure acc
  | seen, (j, y) :: ys => do
    let a ← partR x k j (!seen && isCall y) y
    partsA x k (acc ++ a.toArray) (seen || isCall y) ys

theorem partsA_eq (x : Ctx) (k : Nat) : ∀ (l : List (Nat × Part)) (acc : Array GPart) (seen : Bool),
    partsA x k acc seen l = (parts x k seen l).map (fun r => acc ++ r.toArray)
  | [], acc, seen => by simp [partsA, parts, pure, Except.pure, Except.map]
  | (j, y) :: ys, acc, seen => by
    rw [partsA, parts]
    simp only [partR_eq]
    simp only [bind, Except.bind, pure, Except.pure]
    cases part x k j (!seen && isCall y) y with
    | error e => simp [Except.map]
    | ok a =>
      simp only []
      rw [partsA_eq x k ys]
      cases parts x k (seen || isCall y) ys <;> simp [Except.map]

def partsR (x : Ctx) (k : Nat) (seen : Bool) (l : List (Nat × Part)) : Except Reject (List GPart) :=
  (partsA x k #[] seen l).map Array.toList

theorem partsR_eq : @partsR = @parts := by
  funext x k seen l
  rw [partsR, partsA_eq]
  cases parts x k seen l <;> simp [Except.map]

end Spec.Gemini
