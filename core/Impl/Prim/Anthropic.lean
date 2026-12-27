import Spec
/-
Impl.Prim.Anthropic: `Spec.Anthropic.updateAt` by a loop: the elements passed on the way to the index
are kept reversed and put back in front of the changed one at the end (`List.reverseAux`, a loop).
The specification's recursion keeps one stack frame per block before the index, too deep for a
stream of many content blocks.
Contract: `updateAtR_eq : @updateAtR = @updateAt`.

`updArr ok f dflt` is `updateAt f` on an array, for an `f` that fails exactly where `ok` is false:
`ok` reads the element, then `Array.modify` takes it out of the array while `f` changes it, so that
neither is copied. (`Array.modifyM` in `Option` does not: the compiler sets the array only in the
branch where `f` succeeded, after `f` ran, so the element is still in the array, shared, while `f`
changes it.) `updArr_toArray`: on `l.toArray` it is `updateAt f` on `l`, made an array
(`updateAt_eq_set`: `updateAt` is `List.set` of the changed element, none out of the list;
`modify_toArray_lt`).
-/
namespace Spec.Anthropic

def updateAtA {α : Type} (f : α → Option α) (pre : List α) : List α → Nat → Option (List α)
  | [], _ => none
  | a :: t, 0 => (f a).map fun b => pre.reverseAux (b :: t)
  | a :: t, n + 1 => updateAtA f (a :: pre) t n

theorem updateAtA_eq {α : Type} (f : α → Option α) : ∀ (pre l : List α) (n : Nat),
    updateAtA f pre l n = (updateAt f l n).map (pre.reverseAux ·)
  | pre, [], n => by simp [updateAtA, updateAt]
  | pre, a :: t, 0 => by cases h : f a <;> simp [updateAtA, updateAt, h]
  | pre, a :: t, n + 1 => by
    rw [updateAtA, updateAtA_eq f (a :: pre) t n, updateAt]
    cases updateAt f t n <;> simp [List.reverseAux]

def updateAtR {α : Type} (f : α → Option α) (l : List α) (n : Nat) : Option (List α) :=
  updateAtA f [] l n

theorem updateAtR_eq : @updateAtR = @updateAt := by
  funext α f l n
  rw [updateAtR, updateAtA_eq]
  cases updateAt f l n <;> simp [List.reverseAux]

theorem updateAt_eq_set {α : Type} (f : α → Option α) : ∀ (l : List α) (i : Nat),
    updateAt f l i = if h : i < l.length then (f l[i]).map (l.set i ·) else none
  | [], i => by simp [updateAt]
  | a :: t, 0 => by simp [updateAt]
  | a :: t, n + 1 => by
    rw [updateAt, updateAt_eq_set f t n]
    by_cases h : n < t.length
    · simp [h, Option.map_map, Function.comp_def]
    · simp [h]

theorem modify_toArray_lt {α : Type} (g : α → α) (l : List α) (i : Nat) (h : i < l.length) :
    l.toArray.modify i g = (l.set i (g l[i])).toArray := by
  rw [List.modify_toArray]
  congr 1
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    rw [List.getElem_modify, List.getElem_set]
    split <;> rename_i hij
    · subst hij; rfl
    · rfl

/-- `updateAt f` on an array, for an `f` that fails exactly where `ok` is false: `ok` reads the
element at `i`, then `Array.modify` takes it out of the array while `f` changes it, so that it is
not shared (`dflt` is never used: `f` succeeds there). None when `i` is out of the array or `ok`
is false. -/
def updArr {α : Type} (ok : α → Bool) (f : α → Option α) (dflt : α) (xs : Array α) (i : Nat) :
    Option (Array α) :=
  if h : i < xs.size then
    if ok xs[i] then some (xs.modify i fun b => (f b).getD dflt) else none
  else none

theorem updArr_toArray {α : Type} (ok : α → Bool) (f : α → Option α) (dflt : α)
    (hok : ∀ b, ok b = (f b).isSome) (l : List α) (i : Nat) :
    updArr ok f dflt l.toArray i = (updateAt f l i).map List.toArray := by
  rw [updateAt_eq_set]
  unfold updArr
  by_cases h : i < l.length
  · have h' : i < l.toArray.size := by simp [h]
    simp only [h', h, dite_true, List.getElem_toArray, hok]
    cases hf : f l[i] with
    | none => simp
    | some v =>
      simp only [Option.isSome_some, ite_true, Option.map_some]
      rw [modify_toArray_lt _ _ _ h, hf]
      rfl
  · have h' : ¬ (i < l.toArray.size) := by simp [h]
    simp only [h', h, dite_false]
    rfl

end Spec.Anthropic
