import Limits.Wait
import Limits.Fields
import Limits.Bounds
/-
The gate of the `retry_after_h`, `fields` and `bounds` commands: the functions that run, Impl/Limits/*,
against Spec.Limits and, for a deployment that rests, the health rule of the router
(`Know.unhealthy`). The facts the host reports and what it does with the answers are outside the proof.
-/
namespace Limits
open Spec Spec.Limits Impl.Limits
open Spec.PriceBooks (Within)

structure Correct : Prop where
  -- The wait
  positive : ∀ f n, wait f = some n → 1 ≤ n
  /-- An attempt's wait is the least that does not end before what the provider asked for. -/
  attempt : ∀ status header now n, wait (.attempt status header now) = some n ↔
    status ≠ 200 ∧ n < never ∧ ∃ a, asks header = some a ∧ a.Met now n
  /-- A limit's is the time until it frees. -/
  refusal : ∀ status resets now n, wait (.refusal status resets now) = some n ↔
    status = 429 ∧ ∃ t, resets = some t ∧ n = max 1 (t - now)
  /-- Of the attempts answered 429, the shortest wait. -/
  asked : ∀ attempts c health now n, wait (.route 429 attempts c health now) = some n ↔
    n ≠ 0 ∧ (429, n) ∈ attempts ∧ ∀ m, m ≠ 0 → (429, m) ∈ attempts → n ≤ m
  /-- No target qualifies: a wait is told exactly when a deployment rests. -/
  rested : ∀ K attempts, wait (.route 503 attempts K.config K.health K.now) = none ↔ ∀ d, ¬Rests K d
  /-- It is at most the cooldown, and until its end all that rest still do. -/
  rest : ∀ K attempts n, wait (.route 503 attempts K.config K.health K.now) = some n →
    n ≤ longest K.config.health ∧ ∀ m, m < n → ∀ d, Rests K d → Rests (later K m) d
  /-- When it is not cut to the cooldown, the health rule then passes one of those that rest over for
  nothing, or for the rate of its last minute alone. -/
  back : ∀ K attempts n, wait (.route 503 attempts K.config K.health K.now) = some n →
    n < longest K.config.health → ∃ d, Rests K d ∧ (later K n).unhealthy d ∈ [none, some .overRpm, some .overTpm]
  /-- Any other status tells no wait. -/
  silent : ∀ status attempts c health now, status ≠ 429 → status ≠ 503 →
    wait (.route status attempts c health now) = none
  -- The supplied values
  fits : ∀ u s, Impl.Limits.fits u s = true ↔ Fits u s
  /-- A request is accepted exactly when nothing it supplies is wrong. -/
  accepted : ∀ r, check r = none ↔ ∀ b k, ¬Wrong r b k
  /-- Then each label, user and id in it may be stored. -/
  supplied : ∀ r, check r = none →
    (∀ ls, r.metadata = .given ls → ∀ l ∈ ls, LabelName l.1 ∧ Field l.2) ∧
    (∀ u, r.user = .given u → Field u) ∧
    ∀ h ∈ r.headers, (∀ n, labelOf h.1 = some n → LabelName n ∧ Stored h.2) ∧
      ∀ name ∈ ["X-User-Id", "X-Request-Id", "Idempotency-Key"], h.1.toLower = name.toLower → Stored h.2
  /-- A refusal tells what is wrong, and nothing looked for before it is. -/
  refused : ∀ r b, check r = some b → ∃ k, Wrong r b k ∧ ∀ j, j < k → ∀ c, ¬Wrong r c j
  -- The bounds, for any reader of the body
  missing : ∀ read c, reserve read c = .missing ↔
    ¬∃ i o, c.context = some i ∧ Counts i ∧ c.output = some o ∧ Counts o
  /-- Never above the ceiling of the model. -/
  within : ∀ read i o more body b, reserve read ⟨some i, some o, more, body, none⟩ = .hold b →
    Within b (ceiling i o)
  /-- Below it, the input bound covers every byte of the body and what the contract adds. -/
  covers : ∀ read i o more body b, reserve read ⟨some i, some o, more, body, none⟩ = .hold b → b.input < i →
    ∃ n, more = some n ∧ b.input = body.utf8ByteSize + n ∧ b.cacheRead = b.input ∧ b.cacheWrite = b.input
  /-- And the output bound is the limit in the body. -/
  limit : ∀ read i o more body b, reserve read ⟨some i, some o, more, body, none⟩ = .hold b → b.output < o →
    b.reasoning = b.output ∧ ∃ ms, read body = some (.obj ms) ∧
      ∃ m ∈ ms.toList, m.1 ∈ limits ∧ m.2.nat? = some b.output
  /-- A body with any other member than those listed is held for the ceiling. -/
  outside : ∀ read i o more body b, reserve read ⟨some i, some o, more, body, none⟩ = .hold b →
    (∀ ms, read body = some (.obj ms) → ∃ m ∈ ms.toList, m.1 ∉ listed) → b = ceiling i o
  /-- And so is one that is not inline text alone. -/
  inline : ∀ read i o more body b, reserve read ⟨some i, some o, more, body, none⟩ = .hold b →
    b ≠ ceiling i o → ∃ j, read body = some j ∧ Inline j
  /-- A hold is used again exactly when it covers the bound of the new attempt. -/
  again : ∀ read (c : Reserved) b h, reserve read { c with held := none } = .hold b →
    (reserve read { c with held := some h } = .reuse ↔ Within b h) ∧
    (reserve read { c with held := some h } = .conflict ↔ ¬Within b h)

private theorem counts_iff (n : Nat) : counts n = true ↔ Counts n := by simp [counts, Counts]

private theorem reserved {read : String → Option Json} {i o : Nat} {more : Option Nat} {body : String}
    {b : PriceBooks.Buckets} (h : reserve read ⟨some i, some o, more, body, none⟩ = .hold b) :
    b = bound read i o more body := by
  simp only [reserve] at h
  split at h
  · rename_i x y hx hy
    cases (Option.filter_eq_some_iff.mp hx).1
    cases (Option.filter_eq_some_iff.mp hy).1
    cases h
    rfl
  · cases h

theorem correct : Correct where
  attempt := attempt_iff
  asked := asked_iff
  rested K _ := rest_none K
  fits := fits_iff
  accepted := accepted
  supplied := supplied
  refused := refused
  positive f n h := by
    match f with
    | .attempt s x now =>
      obtain ⟨-, -, a, -, met⟩ := (attempt_iff s x now n).mp h
      cases a <;> exact met.1
    | .refusal s r now =>
      simp only [wait, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at h
      obtain ⟨-, t, -, rfl⟩ := h
      omega
    | .route s as c health now =>
      by_cases h1 : s = 429
      · subst h1; exact Nat.pos_of_ne_zero ((asked_iff as c health now n).mp h).1
      · simp only [wait, h1, ↓reduceIte, Option.ite_none_right_eq_some] at h
        exact rest_pos h.2
  refusal := by
    intro s r now n
    simp only [wait, Option.ite_none_right_eq_some, Option.map_eq_some_iff, @eq_comm _ n]
  rest K as n h := ⟨(rest_some K n h).1, (rest_some K n h).2.1⟩
  back K as n h lt := by
    obtain ⟨d, hr, hn⟩ := (rest_some K n h).2.2 lt
    refine ⟨d, hr, ?_⟩
    cases e : (later K n).unhealthy d with
    | none => simp
    | some r => rcases returned hn e with rfl | rfl <;> simp
  silent s as c health now h1 h2 := by simp [wait, h1, h2]
  missing read c := by
    unfold reserve
    split
    · rename_i i o hi ho
      rw [Option.filter_eq_some_iff, counts_iff] at hi ho
      dsimp only
      split
      · simp only [reduceCtorEq, false_iff, Classical.not_not]
        exact ⟨i, o, hi.1, hi.2, ho.1, ho.2⟩
      · split <;> simp only [reduceCtorEq, false_iff, Classical.not_not] <;>
          exact ⟨i, o, hi.1, hi.2, ho.1, ho.2⟩
    · rename_i none
      simp only [true_iff]
      rintro ⟨i, o, hi, ci, ho, co⟩
      exact none i o (by simp [hi, counts_iff, ci]) (by simp [ho, counts_iff, co])
  within read i o more body b h := reserved h ▸ bound_within read i o more body
  covers read i o more body b h lt := by
    cases reserved h
    rcases bound_cases read i o more body with e | ⟨n, j, ms, rfl, -, -, e⟩ <;> rw [e] at lt ⊢
    · simp [ceiling] at lt
    · refine ⟨n, rfl, ?_, rfl, rfl⟩
      simp only [ceiling] at lt ⊢
      omega
  limit read i o more body b h lt := by
    cases reserved h
    rcases bound_cases read i o more body with e | ⟨n, j, ms, rfl, hj, hm, e⟩ <;> rw [e] at lt ⊢
    · simp [ceiling] at lt
    · refine ⟨rfl, ?_⟩
      obtain ⟨⟨⟨w, rfl, hw⟩, -⟩, -⟩ := inside_spec hm
      simp only [ceiling] at lt ⊢
      cases f : ms.findSome? fun m => if limits.contains m.1 then limitOf m.2 else none with
      | none => rw [f] at lt; simp at lt
      | some x =>
        obtain ⟨m, mem, hx⟩ := List.exists_of_findSome?_eq_some f
        rw [Option.ite_none_right_eq_some] at hx
        rw [f] at lt
        refine ⟨w, hj, m, hw ▸ mem, by simpa using hx.1, ?_⟩
        rw [limitOf_nat hx.2]
        simp only [Option.getD_some] at lt ⊢
        congr 1; omega
  outside read i o more body b h out := by
    cases reserved h
    rcases bound_cases read i o more body with e | ⟨n, j, ms, rfl, hj, hm, -⟩
    · exact e
    · obtain ⟨⟨⟨w, rfl, hw⟩, names, -⟩, -⟩ := inside_spec hm
      obtain ⟨m, mem, bad⟩ := out w hj
      exact absurd (names m (hw ▸ mem)) bad
  inline read i o more body b h ne := by
    cases reserved h
    rcases bound_cases read i o more body with e | ⟨n, j, ms, rfl, hj, hm, -⟩
    · exact absurd e ne
    · exact ⟨j, hj, inside_ok hm⟩
  again read c b x h := by
    have within : ∀ u m, Impl.Settle.within u m = true ↔ Within u m := by
      simp [Impl.Settle.within, Within, and_assoc]
    unfold reserve at h ⊢
    dsimp only at h ⊢
    split at h
    · cases h
      rw [← within]
      split <;> simp_all
    · cases h

end Limits
