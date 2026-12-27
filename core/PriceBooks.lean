import PriceBooks.Safety
import PriceBooks.PostpaidSafety
/-
Separate gates for price_books. The command itself is pure arithmetic. Reserved and postpaid
settlement are abstract per-request models consuming that calculation, not implementations of
external storage. See PriceBooks/Postpaid.lean for the postpaid trust boundary.
-/
namespace PriceBooks
open Spec.PriceBooks Settlement

structure Correct (spec : Buckets → List Book → List Nat → Prop) (ceil : Nat → Nat)
    (price : Calculator) (transition : Calculator → Step) : Prop where
  rounding : ∀ raw, Ceiling raw (ceil raw)
  calculation : ∀ u bs ns, spec u bs ns ↔ ns = price u bs
  settlement : Fulfills price (transition price)
  pinned : Pinned (transition price)
  held : ∀ h ops, AfterHold h (run (transition price) (.held h) ops)
  history : ∀ ops, Safe ops (run (transition price) .fresh ops)
  tombstone : ∀ ops, run (transition price) .fresh (.release :: ops) = (.released none, [])
  paid : ∀ h c ops, run (transition price) (.paid h c) ops = (.paid h c, [])
  released : ∀ h ops, run (transition price) (.released h) ops = (.released h, [])
  review : ∀ h ops, run (transition price) (.review h) ops = (.review h, [])

theorem correct : Correct Spec.PriceBooks.Prices Impl.ceilMillion Impl.priceBooks Settlement.step :=
  ⟨ceiling, prices_iff, fulfills, pinned, after_hold, safe, tombstone,
    paid_final _, released_final _, review_final _⟩

end PriceBooks

namespace PriceBooks.Postpaid
open Spec.PriceBooks
open Settlement (Calculator)

/-- No reservation or affordability premise. A receipt records the exact book amount separately
from any clamp on the wallet debit. Replays compare the bill, not fresh local receiver inputs. -/
structure Correct (spec : Pricing) (price : Calculator) (transition : Calculator → Step) : Prop where
  authorize : ∀ auth p, transition price .fresh (.intent auth p) =
    if auth = some p.binding ∧ p.books ≠ [] then ⟨.pinned p, .accepted, []⟩
    else ⟨.fresh, .rejected, []⟩
  dispatch : ∀ s op, (transition price s op).reply = .dispatched ↔
    ∃ p, s = .pinned p ∧ op = .dispatch p
  pinned : ∀ s p ops, s.pin = some p → (run (transition price) s ops).1.pin = some p
  measured : ∀ p e u, Measured e u → transition price (.sent p) (.observe e) =
    ⟨.ready (invoice price p u), .accepted, []⟩
  review : ∀ p e ops, (¬ ∃ u, Measured e u) →
    run (transition price) (.sent p) (.observe e :: ops) = (.review p, [])
  fulfills : Fulfills spec (transition price)
  reject : ∀ b d c, spec b.usage b.intent.books b.amounts →
    d ≠ b ∨ b.intent.books[c.index]? = none →
    transition price (.ready b) (.commit d c) = ⟨.ready b, .rejected, []⟩
  retry : ∀ r d c, transition price (.paid r) (.commit d c) =
    ⟨.paid r, if d = r.bill then .ack r else .rejected, []⟩
  paid : ∀ r ops, run (transition price) (.paid r) ops = (.paid r, [])
  history : ∀ ops, History spec ops (run (transition price) .fresh ops)
  debit : ∀ ops r, r ∈ (run (transition price) .fresh ops).2 → Justified price ops r
  atMostOne : ∀ ops, (run (transition price) .fresh ops).2.length ≤ 1

theorem correct : Correct Spec.PriceBooks.Prices Impl.priceBooks Postpaid.step :=
  ⟨fun _ _ => rfl, dispatch, pinned, measured, review, fulfills, reject, fun _ _ _ => rfl,
    paid_final, history, debit, atMostOne⟩

end PriceBooks.Postpaid
