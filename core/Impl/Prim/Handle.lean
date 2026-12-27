import Spec
/-
Impl.Prim.Handle: `Spec.Handle.insertRow` by a loop: the rows passed on the way to the place of the
new one are kept reversed and put back in front of it at the end (`List.reverseAux`, a loop). The
specification's recursion keeps one stack frame per row passed, too deep in `load` for a
configuration with many providers, models, deployments, keys or prices.
Contract: `insertRowR_eq : @insertRowR = @insertRow`.
-/
namespace Spec.Handle

def insertRowA {α : Type} (p : String × α) (pre : List (String × α)) : List (String × α) → List (String × α)
  | [] => pre.reverseAux [p]
  | q :: qs =>
    if p.1 < q.1 then pre.reverseAux (p :: q :: qs)
    else if p.1 = q.1 then pre.reverseAux (q :: qs)
    else insertRowA p (q :: pre) qs

theorem insertRowA_eq {α : Type} (p : String × α) : ∀ (pre l : List (String × α)),
    insertRowA p pre l = pre.reverseAux (insertRow p l)
  | pre, [] => rfl
  | pre, q :: qs => by
    simp only [insertRowA, insertRow]
    split
    · rfl
    · split
      · rfl
      · rw [insertRowA_eq p (q :: pre) qs]; rfl

def insertRowR {α : Type} (p : String × α) (l : List (String × α)) : List (String × α) :=
  insertRowA p [] l

theorem insertRowR_eq : @insertRowR = @insertRow := by
  funext α p l
  rw [insertRowR, insertRowA_eq]
  rfl

end Spec.Handle
