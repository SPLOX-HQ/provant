import Spec
/-
Impl.Prim.Report: `Spec.Report.insertUniq` by a loop: the elements passed on the way to the place
of the new one are kept reversed and put back in front of it at the end (`List.reverseAux`, a
loop). The specification's recursion keeps one stack frame per element passed, too deep for a report
with many groups.
Contract: `insertUniqR_eq : @insertUniqR = @insertUniq`.
-/
namespace Spec.Report

def insertUniqA {α : Type} [DecidableEq α] (lt : α → α → Bool) (x : α) (pre : List α) : List α → List α
  | [] => pre.reverseAux [x]
  | y :: ys =>
    if x = y then pre.reverseAux (y :: ys)
    else if lt x y then pre.reverseAux (x :: y :: ys)
    else insertUniqA lt x (y :: pre) ys

theorem insertUniqA_eq {α : Type} [DecidableEq α] (lt : α → α → Bool) (x : α) : ∀ (pre l : List α),
    insertUniqA lt x pre l = pre.reverseAux (insertUniq lt x l)
  | pre, [] => rfl
  | pre, y :: ys => by
    simp only [insertUniqA, insertUniq]
    split
    · rfl
    · split
      · rfl
      · rw [insertUniqA_eq lt x (y :: pre) ys]; rfl

def insertUniqR {α : Type} [DecidableEq α] (lt : α → α → Bool) (x : α) (l : List α) : List α :=
  insertUniqA lt x [] l

theorem insertUniqR_eq : @insertUniqR = @insertUniq := by
  funext α _ lt x l
  rw [insertUniqR, insertUniqA_eq]
  rfl

end Spec.Report
