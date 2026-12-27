import PriceBooks
/- Synthetic regression cases for the abstract settlement transitions, checked by make proofs. -/
namespace PriceBooks.Tests
open Settlement Spec.PriceBooks

private def counts : Buckets := ⟨1, 1, 1, 1, 1⟩
private def offer : Offer := ⟨"v1", [⟨counts, .bucket⟩, ⟨counts, .total⟩], 1, counts⟩
private def bill : Bill := ⟨"v1", 1, counts, [5, 1]⟩
private def hold : Hold := ⟨offer, 1⟩
private def execute := run (step Impl.priceBooks) .fresh

-- Only the selected amount is debited. A lost acknowledgement and retries add no effects.
example : execute [.reserve offer 1, .commit bill, .commit bill, .release, .reserve offer 1] =
    (.paid hold bill, [.hold hold, .debit bill 1]) := by rfl

-- Replacing the version, changing the selected book and changing an amount all fail closed.
example : execute [.reserve offer 1, .reserve {offer with version := "v2"} 3,
    .commit {bill with version := "v2"}, .commit {bill with selected := 0},
    .commit {bill with amounts := [5, 0]}] = (.held hold, [.hold hold]) := by rfl

example : execute [.release, .reserve offer 1, .commit bill] = (.released none, []) := by rfl

example : execute [.reserve offer 0, .reserve {offer with selected := 2} 7] = (.fresh, []) := by rfl

-- Actual price is 2 against a hold of 1. No clipping, no debit and no automatic release.
example : execute [.reserve offer 1,
    .commit {bill with usage := {counts with input := 1000001}, amounts := [6, 2]},
    .commit bill, .release] = (.review hold, [.hold hold]) := by rfl

end PriceBooks.Tests

namespace PriceBooks.Postpaid.Tests
open Spec.PriceBooks

private def units : Buckets := ⟨1, 1, 1, 1, 1⟩
private def p : Intent := ⟨⟨"payer", "model"⟩, "v1", [⟨units, .bucket⟩, ⟨units, .total⟩]⟩
private def other : Intent := {p with version := "v2"}
private def actual : Evidence := .measured ⟨3, 1, 1, 2, 1⟩
private def bill : Bill := ⟨p, units, [5, 1]⟩
private def full : Choice := ⟨1, none⟩
private def clamped : Receipt := ⟨bill, 0, 5, 2⟩
private def execute := run (step Impl.priceBooks) .fresh
private def start : List Op := [.intent (some p.binding) p, .dispatch p]

-- Neither untrusted input nor a commit before dispatch can authorize this id.
example : execute [.intent none p, .intent (some ⟨"other", "model"⟩) p,
    .intent (some ⟨"payer", "other"⟩) p, .intent (some p.binding) {p with books := []},
    .dispatch p, .observe actual, .commit bill full] = (.fresh, []) := by rfl

example : execute [.intent (some p.binding) p, .intent (some other.binding) other,
    .dispatch other, .observe actual, .commit bill full] = (.pinned p, []) := by rfl

-- Reject even equal-priced changes to the counts and changes to the unselected amount.
example : execute (start ++ [.observe actual, .commit {bill with intent := other} full,
    .commit {bill with intent := {p with books := p.books.reverse}} full,
    .commit {bill with usage := {units with input := 2}} full,
    .commit {bill with amounts := [4, 1]} full, .commit bill ⟨2, none⟩]) = (.ready bill, []) := by rfl

-- Same offer, different receiver decisions. The original amount is never clipped in the bill.
example : execute (start ++ [.observe actual, .commit bill full]) =
    (.paid ⟨bill, 1, 1, 1⟩, [⟨bill, 1, 1, 1⟩]) := by rfl

example : execute ((start ++ [.observe actual]) ++ [.commit bill ⟨0, some 2⟩, .commit bill full,
    .commit {bill with intent := other} full]) = (.paid clamped, [clamped]) := by
  have priced : execute (start ++ [.observe actual]) = (.ready bill, []) := by rfl
  unfold execute run at *
  rw [List.foldl_append, priced]
  rfl

-- A zero balance still gives a single recorded settlement, not another chance to post.
example : step Impl.priceBooks (.ready bill) (.commit bill ⟨0, some 0⟩) =
    let r : Receipt := ⟨bill, 0, 5, 0⟩
    ⟨.paid r, .ack r, [r]⟩ := by rfl

example : step Impl.priceBooks (.paid clamped) (.commit bill full) =
    ⟨.paid clamped, .ack clamped, []⟩ := by rfl

example : step Impl.priceBooks (.paid clamped) (.commit {bill with amounts := [5, 2]} full) =
    ⟨.paid clamped, .rejected, []⟩ := by rfl

-- Review is terminal even if a measured result and a matching bill arrive later.
private def finish (e : Evidence) :=
  execute (start ++ [.observe e, .observe actual, .commit bill full])

example : finish .unknown = (.review p, []) := by rfl
example : finish (.estimated units) = (.review p, []) := by rfl
example : finish .ambiguous = (.review p, []) := by rfl
example : finish (.measured ⟨1, 1, 1, 2, 1⟩) = (.review p, []) := by rfl
example : finish (.measured ⟨3, 1, 1, 1, 2⟩) = (.review p, []) := by rfl

end PriceBooks.Postpaid.Tests
