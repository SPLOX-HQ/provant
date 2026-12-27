import Spec
import Impl.Num
/-
Impl.Prim.Errors: `Spec.durationNs` by a loop: the sum of the terms read so far is carried (the
specification adds each term to the sum of the rest, one stack frame per term), and the digits of a
term are read by halves (`Impl.Num.val`, not the one-digit-at-a-time `Read.digitsVal`, quadratic in
their number).
Contract: `durationNsR_eq : @durationNsR = @durationNs`.
-/
namespace Spec

def durationNsA (acc : Nat) : (fuel : Nat) → List Char → Option Nat
  | _, [] => some acc
  | 0, _ :: _ => none
  | n + 1, c :: cs =>
    match (c :: cs).span Read.isDigit with
    | (int, r) =>
      match Read.fraction r with
      | none => none
      | some (frac, r) =>
        if int = [] then none else
        match durationUnit r with
        | none => none
        | some (u, r) =>
          let num := Impl.Num.val (int ++ frac) * u
          let den := 10 ^ frac.length
          durationNsA (acc + (num + den - 1) / den) n r

theorem durationNsA_eq : ∀ (n : Nat) (cs : List Char) (acc : Nat),
    durationNsA acc n cs = (durationNs n cs).map (acc + ·)
  | 0, [], acc => by simp [durationNsA, durationNs]
  | n + 1, [], acc => by simp [durationNsA, durationNs]
  | 0, c :: cs, acc => rfl
  | n + 1, c :: cs, acc => by
    rw [durationNsA, durationNs]
    case x_2 => intro h; cases h
    generalize (c :: cs).span Read.isDigit = p
    obtain ⟨int, r⟩ := p
    simp only [bind, Option.bind]
    cases Read.fraction r with
    | none => rfl
    | some x =>
      obtain ⟨frac, r'⟩ := x
      simp only []
      by_cases hi : int = []
      · simp [hi]
      · simp only [hi, ite_false]
        cases durationUnit r' with
        | none => rfl
        | some y =>
          obtain ⟨u, r''⟩ := y
          simp only []
          rw [durationNsA_eq n r'', Impl.Num.val_eq]
          cases durationNs n r'' <;> simp [pure, Nat.add_assoc]

def durationNsR (fuel : Nat) (cs : List Char) : Option Nat := durationNsA 0 fuel cs

theorem durationNsR_eq : @durationNsR = @durationNs := by
  funext fuel cs
  rw [durationNsR, durationNsA_eq]
  cases durationNs fuel cs <;> simp

end Spec
