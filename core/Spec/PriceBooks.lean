/-
Sale prices, separate from provider cost. Both the actual usage and the reservation quote use
this contract. All five counts are disjoint inputs; the caller identifies books by position.
-/
namespace Spec.PriceBooks

structure Buckets where
  input : Nat
  cacheRead : Nat
  cacheWrite : Nat
  output : Nat
  reasoning : Nat
  deriving DecidableEq

inductive Rounding where
  | bucket
  | outputBucket
  | total
  deriving DecidableEq

structure Book where
  rates : Buckets
  round : Rounding
  deriving DecidableEq

/-- `units` is the least whole amount covering `raw` millionths of a book unit. -/
def Ceiling (raw units : Nat) : Prop :=
  ∀ limit : Nat, units ≤ limit ↔ raw ≤ limit * 1000000

/-- Round once after summing, or add five independently rounded amounts. No division in the spec. -/
def Amount (u : Buckets) (b : Book) (n : Nat) : Prop :=
  let r := b.rates
  match b.round with
  | .total => Ceiling (u.input * r.input + u.cacheRead * r.cacheRead + u.cacheWrite * r.cacheWrite +
                        u.output * r.output + u.reasoning * r.reasoning) n
  | .outputBucket => ∃ a c w o : Nat,
      Ceiling (u.input * r.input) a ∧ Ceiling (u.cacheRead * r.cacheRead) c ∧
      Ceiling (u.cacheWrite * r.cacheWrite) w ∧
      Ceiling (u.output * r.output + u.reasoning * r.reasoning) o ∧ n = a + c + w + o
  | .bucket => ∃ a c w o t : Nat,
      Ceiling (u.input * r.input) a ∧ Ceiling (u.cacheRead * r.cacheRead) c ∧
      Ceiling (u.cacheWrite * r.cacheWrite) w ∧ Ceiling (u.output * r.output) o ∧
      Ceiling (u.reasoning * r.reasoning) t ∧ n = a + c + w + o + t

/-- One amount per book, in order (including repetitions). -/
def Prices (u : Buckets) (books : List Book) (amounts : List Nat) : Prop :=
  amounts.length = books.length ∧ ∀ (i : Nat) b, books[i]? = some b →
    ∃ n, amounts[i]? = some n ∧ Amount u b n

/-- The usage lies within the per-bucket upper bounds used for the quote. -/
def Within (u max : Buckets) : Prop :=
  u.input ≤ max.input ∧ u.cacheRead ≤ max.cacheRead ∧ u.cacheWrite ≤ max.cacheWrite ∧
  u.output ≤ max.output ∧ u.reasoning ≤ max.reasoning

end Spec.PriceBooks
