import Spec.PriceBooks
/-
The `price_books` command. No floating point, machine-word bound or intermediate conversion.
PriceBooks.correct checks this function against Spec.PriceBooks.Prices.
-/
namespace Impl
open Spec.PriceBooks

def ceilMillion (n : Nat) : Nat := (n + 999999) / 1000000

def bookAmount (u : Buckets) (b : Book) : Nat :=
  let i := u.input * b.rates.input
  let c := u.cacheRead * b.rates.cacheRead
  let w := u.cacheWrite * b.rates.cacheWrite
  let o := u.output * b.rates.output
  let t := u.reasoning * b.rates.reasoning
  match b.round with
  | .bucket => ceilMillion i + ceilMillion c + ceilMillion w + ceilMillion o + ceilMillion t
  | .outputBucket => ceilMillion i + ceilMillion c + ceilMillion w + ceilMillion (o + t)
  | .total => ceilMillion (i + c + w + o + t)

def priceBooks (u : Buckets) (books : List Book) : List Nat :=
  books.map (bookAmount u)

end Impl
