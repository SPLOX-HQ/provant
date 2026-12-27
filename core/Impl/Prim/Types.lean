import Spec
/-
Impl.Prim.Types: the R versions of functions of Lean's own library that the specification calls and
that recurse, at run time, as deep as the list they are given: `List.zip` and `List.sum`, by loops.

Contract: `List.zipR_eq : @List.zipR = @List.zip`, `List.sumR_eq : @List.sumR = @List.sum`.
-/
namespace List

def zipA {α β : Type} (acc : Array (α × β)) : List α → List β → Array (α × β)
  | a :: as, b :: bs => zipA (acc.push (a, b)) as bs
  | _, _ => acc

theorem zipA_toList {α β : Type} : ∀ (acc : Array (α × β)) (as : List α) (bs : List β),
    (zipA acc as bs).toList = acc.toList ++ as.zip bs
  | acc, a :: as, b :: bs => by rw [zipA, zipA_toList]; simp
  | acc, [], bs => by simp [zipA]
  | acc, _ :: _, [] => by simp [zipA]

def zipR {α β : Type} (as : List α) (bs : List β) : List (α × β) := (zipA #[] as bs).toList

theorem zipR_eq : @zipR = @zip := by
  funext α β as bs; simp [zipR, zipA_toList]

def sumR {α : Type} [Add α] [Zero α] (l : List α) : α := l.reverse.foldl (fun acc a => a + acc) 0

theorem sumR_eq : @sumR = @sum := by
  funext α _ _ l
  rw [sumR, List.foldl_reverse, List.sum]

end List
