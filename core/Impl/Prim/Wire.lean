import Spec
/-
Impl.Prim.Wire: `Spec.indexed` and `Spec.assignIds` by loops.

Contract: `indexedR_eq : @indexedR = @indexed`, `assignIdsR_eq : @assignIdsR = @assignIds`.
-/
namespace Spec

def indexedA {α : Type} (acc : Array (Nat × α)) : List α → Nat → Array (Nat × α)
  | [], _ => acc
  | a :: t, k => indexedA (acc.push (k, a)) t (k + 1)

theorem indexedA_toList {α : Type} : ∀ (acc : Array (Nat × α)) (l : List α) (k : Nat),
    (indexedA acc l k).toList = acc.toList ++ indexed l k
  | acc, [], k => by simp [indexedA, indexed]
  | acc, a :: t, k => by rw [indexedA, indexedA_toList]; simp [indexed]

def indexedR {α : Type} (l : List α) (k : Nat := 0) : List (Nat × α) := (indexedA #[] l k).toList

theorem indexedR_eq : @indexedR = @indexed := by
  funext α l k; simp [indexedR, indexedA_toList]

def assignIdsA (idOk : String → Bool) (acc : Array (String × String)) :
    (names : List String) → (n : Nat) → List String → Array (String × String)
  | _, _, [] => acc
  | names, n, b :: bs =>
    if idOk b && !names.contains b then assignIdsA idOk (acc.push (b, b)) (b :: names) n bs
    else
      let (x, n') := nextFree names names.length n
      assignIdsA idOk (acc.push (b, x)) (x :: names) n' bs

theorem assignIdsA_toList (idOk : String → Bool) : ∀ (acc : Array (String × String)) (names : List String)
    (n : Nat) (bs : List String),
    (assignIdsA idOk acc names n bs).toList = acc.toList ++ assignIds idOk names n bs
  | acc, names, n, [] => by simp [assignIdsA, assignIds]
  | acc, names, n, b :: bs => by
    simp only [assignIdsA, assignIds]
    split
    · rw [assignIdsA_toList]; simp
    · rw [assignIdsA_toList]; simp

def assignIdsR (idOk : String → Bool) (names : List String) (n : Nat) (bs : List String) :
    List (String × String) := (assignIdsA idOk #[] names n bs).toList

theorem assignIdsR_eq : @assignIdsR = @assignIds := by
  funext idOk names n bs; simp [assignIdsR, assignIdsA_toList]

end Spec
