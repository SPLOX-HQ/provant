import Impl.PriceBooks
/-
The arithmetic contract characterizes the actual list returned by the command, not just a
reference evaluator. Monotonicity justifies using the same calculation for a reservation quote.
-/
namespace PriceBooks
open Spec.PriceBooks

theorem ceiling (raw : Nat) : Ceiling raw (Impl.ceilMillion raw) := by
  intro limit
  unfold Impl.ceilMillion
  omega

theorem ceiling_iff (raw n : Nat) : Ceiling raw n ↔ n = Impl.ceilMillion raw := by
  constructor
  · intro h
    apply Nat.le_antisymm
    · exact (h _).mpr ((ceiling raw _).mp (Nat.le_refl _))
    · exact (ceiling raw _).mpr ((h _).mp (Nat.le_refl _))
  · rintro rfl; exact ceiling raw

theorem amount_iff (u : Buckets) (b : Book) (n : Nat) :
    Amount u b n ↔ n = Impl.bookAmount u b := by
  rcases b with ⟨r, mode⟩
  cases mode <;> simp [Amount, ceiling_iff, Impl.bookAmount]

theorem prices_iff (u : Buckets) (bs : List Book) (ns : List Nat) :
    Prices u bs ns ↔ ns = Impl.priceBooks u bs := by
  constructor
  · rintro ⟨len, valid⟩
    apply List.ext_getElem?
    intro i
    rw [Impl.priceBooks, List.getElem?_map]
    cases h : bs[i]? with
    | none =>
      have hi := List.getElem?_eq_none_iff.mp h
      exact List.getElem?_eq_none (by omega)
    | some b =>
      obtain ⟨n, hn, ha⟩ := valid i b h
      rw [hn, (amount_iff u b n).mp ha]
      rfl
  · rintro rfl
    refine ⟨List.length_map _, ?_⟩
    intro i b h
    exact ⟨Impl.bookAmount u b, by simp [Impl.priceBooks, h], (amount_iff u b _).mpr rfl⟩

theorem ceil_mono {x y : Nat} (h : x ≤ y) : Impl.ceilMillion x ≤ Impl.ceilMillion y :=
  (ceiling x _).mpr (Nat.le_trans h ((ceiling y _).mp (Nat.le_refl _)))

theorem quote_bound (u limit : Buckets) (b : Book) (h : Within u limit) :
    Impl.bookAmount u b ≤ Impl.bookAmount limit b := by
  rcases h with ⟨hi, hc, hw, ho, ht⟩
  have i := Nat.mul_le_mul_right b.rates.input hi
  have c := Nat.mul_le_mul_right b.rates.cacheRead hc
  have w := Nat.mul_le_mul_right b.rates.cacheWrite hw
  have o := Nat.mul_le_mul_right b.rates.output ho
  have t := Nat.mul_le_mul_right b.rates.reasoning ht
  unfold Impl.bookAmount
  cases b.round with
  | total => apply ceil_mono; omega
  | outputBucket =>
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (ceil_mono i) (ceil_mono c))
      (ceil_mono w)) (ceil_mono (Nat.add_le_add o t))
  | bucket =>
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add (ceil_mono i) (ceil_mono c)) (ceil_mono w)) (ceil_mono o)) (ceil_mono t)

end PriceBooks
