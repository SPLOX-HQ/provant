import Spec
/-
Impl.Prim.Sha256: `Spec.Sha256.groups` (the 64-byte blocks of a message) as a loop that pushes the
groups made so far onto an Array: the specification's recursion keeps one stack frame per block of
the message.
Contract: `groupsR_eq : @groupsR = @groups`.
-/
namespace Spec.Sha256

def groupsA (n : Nat) (acc : Array (List Nat)) : (fuel : Nat) → List Nat → Array (List Nat)
  | 0, _ => acc
  | f + 1, l => if l = [] then acc else groupsA n (acc.push (l.take n)) f (l.drop n)

theorem groupsA_eq (n : Nat) : ∀ (f : Nat) (l : List Nat) (acc : Array (List Nat)),
    (groupsA n acc f l).toList = acc.toList ++ groups n f l
  | 0, l, acc => by simp [groupsA, groups]
  | f + 1, l, acc => by
    rw [groupsA, groups]
    split
    · simp
    · rw [groupsA_eq n f]; simp

def groupsR (n f : Nat) (l : List Nat) : List (List Nat) := (groupsA n #[] f l).toList

theorem groupsR_eq : @groupsR = @groups := by
  funext n f l
  rw [groupsR, groupsA_eq]
  simp

end Spec.Sha256
