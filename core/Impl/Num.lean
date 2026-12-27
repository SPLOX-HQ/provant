import Spec
/-
Impl.Num: decimal digits and natural numbers converted by halves.

`Spec.Read.digitsVal` folds the digits one at a time (each step multiplies the whole number read so
far by ten: quadratic in the number of digits) and `Nat.toDigits 10` divides by ten once per digit
(quadratic too). Here both work by halves: the value of the digits is the value of the first half
shifted by the length of the second plus the value of the second (`digitsVal_append`), and the
digits of a number with `k` digits are the digits of its quotient and of its remainder by `10 ^ b`,
`b = k / 2` (`digitsN_add`); with the big-number multiplication and division of the runtime that is
far below quadratic. Short inputs keep the plain functions.

Contract: `val_eq` (`val ds = Spec.Read.digitsVal ds`), `toDigits10_eq`
(`toDigits10 n = Nat.toDigits 10 n`), `numText_eq` (`numText m e = Spec.Json.numText m e`).
-/
namespace Impl.Num

/-- `Spec.Read.digitsVal` by halves. -/
def val (ds : List Char) : Nat :=
  if ds.length ≤ 32 then Spec.Read.digitsVal ds
  else
    let k := ds.length / 2
    val (ds.take k) * 10 ^ (ds.length - k) + val (ds.drop k)
termination_by ds.length
decreasing_by
  · simp only [List.length_take]; omega
  · simp only [List.length_drop]; omega

theorem foldl_shift (b : List Char) : ∀ x : Nat,
    b.foldl (fun n d => 10 * n + (d.toNat - '0'.toNat)) x =
      x * 10 ^ b.length + b.foldl (fun n d => 10 * n + (d.toNat - '0'.toNat)) 0 := by
  induction b with
  | nil => intro x; simp
  | cons d t ih =>
    intro x
    simp only [List.foldl_cons, List.length_cons]
    rw [ih (10 * x + _), ih (10 * 0 + _)]
    rw [Nat.pow_succ]
    simp only [Nat.mul_zero, Nat.zero_add, Nat.add_mul]
    rw [Nat.mul_comm 10 x, Nat.mul_assoc, Nat.mul_comm 10]
    omega

theorem digitsVal_append (a b : List Char) :
    Spec.Read.digitsVal (a ++ b) = Spec.Read.digitsVal a * 10 ^ b.length + Spec.Read.digitsVal b := by
  unfold Spec.Read.digitsVal
  rw [List.foldl_append, foldl_shift]

theorem val_eq (ds : List Char) : val ds = Spec.Read.digitsVal ds := by
  rw [val]
  split
  · rfl
  · simp only []
    rw [val_eq (ds.take (ds.length / 2)), val_eq (ds.drop (ds.length / 2))]
    have hl : (ds.drop (ds.length / 2)).length = ds.length - ds.length / 2 := List.length_drop ..
    rw [← hl, ← digitsVal_append, List.take_append_drop]
termination_by ds.length
decreasing_by
  · simp only [List.length_take]; omega
  · simp only [List.length_drop]; omega

/-- The `k` last decimal digits of `n`, with leading zeros. -/
def digitsN : Nat → Nat → List Char
  | 0, _ => []
  | k + 1, n => digitsN k (n / 10) ++ [Nat.digitChar (n % 10)]

theorem digitsN_add (a : Nat) : ∀ (b n : Nat),
    digitsN (a + b) n = digitsN a (n / 10 ^ b) ++ digitsN b (n % 10 ^ b) := by
  intro b
  induction b with
  | zero => intro n; simp [digitsN]
  | succ b ih =>
    intro n
    rw [← Nat.add_assoc, digitsN, ih, digitsN, Nat.div_div_eq_div_mul, List.append_assoc]
    congr 2
    · rw [Nat.pow_succ, Nat.mul_comm]
    · congr 1
      rw [Nat.pow_succ, Nat.mul_comm (10 ^ b) 10, Nat.mod_mul_right_div_self]
    · congr 2
      rw [Nat.pow_succ, Nat.mod_mul_left_mod]

/-- `digitsN` by halves. -/
def dc (k n : Nat) : List Char :=
  if k ≤ 16 then digitsN k n
  else
    let b := k / 2
    dc (k - b) (n / 10 ^ b) ++ dc b (n % 10 ^ b)
termination_by k
decreasing_by all_goals omega

theorem dc_eq (k n : Nat) : dc k n = digitsN k n := by
  rw [dc]
  split
  · rfl
  · simp only []
    rw [dc_eq (k - k / 2), dc_eq (k / 2), ← digitsN_add]
    congr 1
    omega
termination_by k
decreasing_by all_goals omega

theorem toDigits_digitsN : ∀ (k n : Nat), (k = 0 ∨ 10 ^ k ≤ n) → n < 10 ^ (k + 1) →
    Nat.toDigits 10 n = digitsN (k + 1) n
  | 0, n, _, h2 => by
    simp only [Nat.zero_add, Nat.pow_one] at h2
    rw [Nat.toDigits_of_lt_base h2, digitsN, digitsN, Nat.mod_eq_of_lt h2]
    rfl
  | k + 1, n, h1, h2 => by
    have h1' : 10 ^ (k + 1) ≤ n := by
      rcases h1 with h | h
      · exact absurd h (by omega)
      · exact h
    have hp : 10 ≤ 10 ^ (k + 1) := by
      rw [Nat.pow_succ]
      have : 1 ≤ 10 ^ k := Nat.pow_pos (by omega)
      omega
    rw [Nat.toDigits_eq_if (by omega), if_neg (by omega), digitsN]
    congr 1
    apply toDigits_digitsN k (n / 10)
    · right
      rw [Nat.le_div_iff_mul_le (by omega), ← Nat.pow_succ]
      exact h1'
    · rw [Nat.div_lt_iff_lt_mul (by omega), ← Nat.pow_succ]
      exact h2

/-- A guess of the number of digits of `n` less one, from its number of bits, corrected upward and
downward by a few steps. Any value is correct for `toDigits10`; a good one makes it fast. -/
def digitsGuess (n : Nat) : Nat :=
  let g := Nat.log2 n * 30102 / 100000
  let up := (List.range 8).foldl (fun g _ => if 10 ^ (g + 1) ≤ n then g + 1 else g) g
  (List.range 8).foldl (fun g _ => if 0 < g ∧ n < 10 ^ g then g - 1 else g) up

/-- `Nat.toDigits 10 n`, by halves when `n` is long. -/
def toDigits10 (n : Nat) : List Char :=
  if n < 10 ^ 16 then Nat.toDigits 10 n
  else
    let k := digitsGuess n
    if (k = 0 ∨ 10 ^ k ≤ n) ∧ n < 10 ^ (k + 1) then dc (k + 1) n else Nat.toDigits 10 n

theorem toDigits10_eq (n : Nat) : toDigits10 n = Nat.toDigits 10 n := by
  rw [toDigits10]
  split
  · rfl
  · simp only []
    split
    · rename_i h
      rw [dc_eq, toDigits_digitsN _ _ h.1 h.2]
    · rfl

/-- `Spec.Json.numText` with `toDigits10`. -/
def numText (m : Int) (e : Nat) : List Char :=
  let ds := toDigits10 m.natAbs
  let ds := List.replicate (e + 1 - ds.length) '0' ++ ds
  (if m < 0 then ['-'] else [])
    ++ (if e = 0 then ds else ds.take (ds.length - e) ++ '.' :: ds.drop (ds.length - e))

theorem numText_eq (m : Int) (e : Nat) : numText m e = Spec.Json.numText m e := by
  rw [numText, toDigits10_eq]; rfl

end Impl.Num
