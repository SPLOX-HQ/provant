import Impl.Settle
/-
The gate of the `settle` and `receipt` commands: the functions that run, Impl.Settle.verdict and
Impl.Settle.receipt, against Spec.Settle.
The facts the host reports and what it does with the verdict are outside the proof.
-/
namespace Settle
open Spec.PriceBooks Spec.Settle

structure Correct (safe : Policy → Answer → Prop) (unserved stopped : Attempt → Prop)
    (why : Policy → Answer → Reason → Prop) (verdict : Policy → Attempt → Verdict)
    (receipt : Operation → String → List String → Ack → Receipt) : Prop where
  /-- A debit requires every condition, and nothing more. -/
  commit : ∀ p t, verdict p t = .commit ↔ ∃ a, t = .answered a ∧ safe p a
  /-- Closed without a debit exactly when no provider worked on the call, -/
  cancel : ∀ p t, verdict p t = .cancel none ↔ unserved t
  /-- or when, with nothing held, its client left before the usage was known: the only reason there is. -/
  left : ∀ p t r, verdict p t = .cancel (some r) ↔
    r = .clientLeft ∧ p = .postpaid ∧ stopped t ∧ ¬unserved t
  /-- There is no fourth outcome, and no review without a reason. -/
  review : ∀ p t, (¬∃ a, t = .answered a ∧ safe p a) → ¬(unserved t ∨ p = .postpaid ∧ stopped t) →
    ∃ r, verdict p t = .review r ∧ r.name ≠ ""
  /-- Sent, neither rejected nor priced nor left by its client: no debit and no release. -/
  ambiguous : ∀ p s, (∀ n, s = some n → n < 400 ∨ n = 408 ∨ 500 ≤ n) →
    verdict p (.failed s false) = .review .indeterminate
  /-- The reason for an answer, by precedence. -/
  reason : ∀ p a r, verdict p (.answered a) = .review r ↔ why p a r ∧ ¬(p = .postpaid ∧ r = .clientLeft)
  /-- One unsafe fact prevents a debit, whatever the others are. -/
  never : ∀ p a, a.rejected = true ∨ a.stream = some .cut ∨ a.stream = some .tooLarge ∨
      a.estimated = true ∨ (∀ c, a.ceiling = some c → ¬Within a.tokens c) ∨
      (p = .reserved ∧ ∀ h, a.hold = some h → h.held < h.amount) →
    verdict p (.answered a) ≠ .commit

  /-- An operation is done exactly when the wallet confirms it for this very call. -/
  confirmed : ∀ op id books a book, receipt op id books a = .confirmed book ↔ Confirms op id books a book
  /-- Only a reservation is refused, by a status that says so. -/
  denied : ∀ op id books a s, receipt op id books a = .denied s ↔ op = .reserve ∧ a.status = s ∧ (s = 402 ∨ s = 403)

private theorem failed_iff (s : Option Nat) (left : Bool) :
    s.any Impl.Settle.refused = true ↔ Unserved (.failed s left) := by
  simp [Unserved, Refused, Impl.Settle.refused, Option.any_eq_true, and_assoc]

private theorem parted_iff (a : Answer) : (a.left && a.stream == some .cut) = true ↔ Parted a := by
  simp [Parted]

private theorem ended_whole {a : Answer} (h : Ended a) : ¬Parted a := by
  rintro ⟨-, h'⟩; rcases h with h | h <;> simp [h] at h'

private theorem ended_iff (a : Answer) :
    (a.stream == some .cut || a.stream == some .tooLarge) = false ↔ Ended a := by
  rcases h : a.stream with _ | _ | _ | _ <;> simp [Ended, h]

private theorem covered_iff (a : Answer) :
    a.hold.any (fun h => decide (h.amount ≤ h.held)) = true ↔ Covered a := by
  simp [Covered, Option.any_eq_true]

private theorem contained_iff (a : Answer) :
    a.ceiling.any (Impl.Settle.within a.tokens) = true ↔ Contained a := by
  simp [Contained, Option.any_eq_true, Impl.Settle.within, Within, and_assoc]

private theorem why_iff (p : Policy) (a : Answer) (r : Reason) :
    Impl.Settle.why p a = some r ↔ Why p a r := by
  have := ended_iff a
  have := covered_iff a
  have := contained_iff a
  have := parted_iff a
  have := @ended_whole a
  unfold Impl.Settle.why
  repeat' split
  all_goals cases r <;> simp_all [Why]

private theorem safe_iff (p : Policy) (a : Answer) : Impl.Settle.why p a = none ↔ Safe p a := by
  have := ended_iff a
  have := covered_iff a
  have := contained_iff a
  have := parted_iff a
  have := @ended_whole a
  unfold Impl.Settle.why
  repeat' split
  all_goals simp_all [Safe]

private theorem confirmed_iff (op : Operation) (id : String) (books : List String) (a : Ack) (book : String) :
    Impl.Settle.receipt op id books a = .confirmed book ↔ Confirms op id books a book := by
  unfold Impl.Settle.receipt Confirms
  by_cases s : a.status = 200
  · cases hb : a.body with
    | none => simp [s]
    | some ms =>
      by_cases i : ms.lookup "id" = some id
      · by_cases r : op = .reserve
        · cases b : ms.lookup "book" with
          | none => simp [s, i, r, b]
          | some x =>
            simp only [s, i, r, b, ne_eq, not_true_eq_false, ↓reduceIte, Option.some.injEq, true_and,
              exists_eq_left', Nat.reduceEqDiff, or_self, and_false]
            by_cases h : ms.length = 2 ∧ x ∈ books
            · simp only [h, and_self, ↓reduceIte, Receipt.confirmed.injEq, true_and]
              constructor
              · rintro rfl; exact ⟨rfl, h.2⟩
              · rintro ⟨rfl, -⟩; rfl
            · simp only [h, ↓reduceIte, reduceCtorEq, false_iff]
              rintro ⟨l, rfl, m⟩; exact h ⟨l, m⟩
        · by_cases l : ms.length = 1
          · simp [s, i, r, l, eq_comm]
          · simp [s, i, r, l]
      · simp [s, i]
  · simp only [s, ↓reduceIte, false_and, iff_false]
    split <;> simp

private theorem denied_iff (op : Operation) (id : String) (books : List String) (a : Ack) (s : Nat) :
    Impl.Settle.receipt op id books a = .denied s ↔ op = .reserve ∧ a.status = s ∧ (s = 402 ∨ s = 403) := by
  unfold Impl.Settle.receipt
  split
  · next h =>
    simp only [Receipt.denied.injEq]
    constructor
    · rintro rfl; exact ⟨h.1, rfl, h.2⟩
    · rintro ⟨-, h, -⟩; exact h
  · next h =>
    constructor
    · intro e; repeat' split at e
      all_goals cases e
    · rintro ⟨rfl, rfl, x⟩; exact absurd ⟨rfl, x⟩ h

theorem correct : Correct Safe Unserved Stopped Why Impl.Settle.verdict Impl.Settle.receipt := by
  have commit (p t) : Impl.Settle.verdict p t = .commit ↔ ∃ a, t = .answered a ∧ Safe p a := by
    cases t with
    | unsent => simp [Impl.Settle.verdict]
    | failed s left =>
      simp only [Impl.Settle.verdict]
      cases p <;> (repeat' split) <;> simp [Impl.Settle.stopped]
    | answered a =>
      simp only [Impl.Settle.verdict, Attempt.answered.injEq, exists_eq_left', ← safe_iff]
      cases p <;> split <;> simp_all [Impl.Settle.stopped]
  have cancel (p t) : Impl.Settle.verdict p t = .cancel none ↔ Unserved t := by
    cases t with
    | unsent => simp [Impl.Settle.verdict, Unserved]
    | failed s left =>
      rw [← failed_iff]; simp only [Impl.Settle.verdict]
      cases p <;> (repeat' split) <;> simp_all [Impl.Settle.stopped]
    | answered a =>
      simp only [Impl.Settle.verdict, Unserved]
      cases p <;> split <;> simp [Impl.Settle.stopped]
  have left (p t r) : Impl.Settle.verdict p t = .cancel (some r) ↔
      r = .clientLeft ∧ p = .postpaid ∧ Stopped t ∧ ¬Unserved t := by
    cases t with
    | unsent => simp [Impl.Settle.verdict, Unserved]
    | failed s left =>
      rw [← failed_iff]
      by_cases h : s.any Impl.Settle.refused = true <;> cases p <;> cases left <;> cases r <;>
        simp [Impl.Settle.verdict, Impl.Settle.stopped, Stopped, h]
    | answered a =>
      have w := why_iff p a .clientLeft
      simp only [Why] at w
      simp only [Impl.Settle.verdict, Unserved, Stopped, Attempt.answered.injEq, exists_eq_left', ← w]
      cases e : Impl.Settle.why p a with
      | none => simp
      | some x => cases x <;> cases p <;> cases r <;> simp [Impl.Settle.stopped]
  refine ⟨commit, cancel, left, fun p t debit close => ?_, fun p s h => ?_, fun p a r => ?_, fun p a h => ?_,
    confirmed_iff, denied_iff⟩
  · rw [← commit] at debit
    cases h : Impl.Settle.verdict p t with
    | commit => exact absurd h debit
    | cancel why =>
      cases why with
      | none => exact absurd (.inl ((cancel p t).mp h)) close
      | some r => exact absurd (.inr ⟨((left p t r).mp h).2.1, ((left p t r).mp h).2.2.1⟩) close
    | review r => exact ⟨r, rfl, by cases r <;> decide⟩
  · have : ¬Unserved (.failed s false) := by
      rintro (h' | ⟨n, l, h', r⟩) <;> cases h'
      have := h n rfl; unfold Refused at r; omega
    rw [← failed_iff] at this
    simp [Impl.Settle.verdict, this]
  · rw [← why_iff, Impl.Settle.verdict]
    cases e : Impl.Settle.why p a with
    | none => simp
    | some x => cases x <;> cases p <;> cases r <;> simp [Impl.Settle.stopped]
  · rw [Ne, commit]
    rintro ⟨_, h', projected, ended, measured, covered, c, hc, within⟩
    cases h'
    rcases h with h | h | h | h | h | ⟨h, h'⟩
    · simp_all
    · simp_all [Ended]
    · simp_all [Ended]
    · simp_all
    · exact h c hc within
    · obtain ⟨x, hx, le⟩ := covered h
      exact absurd le (Nat.not_le.mpr (h' x hx))

end Settle
