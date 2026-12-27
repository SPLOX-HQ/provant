import Impl.Limits.Bounds
import Settle
/-
The bounds of a reserved call against the ceiling of its model and the text of its body.
-/
namespace Limits
open Spec Spec.Limits Impl.Limits
open Spec.PriceBooks (Buckets Within)

theorem only_iff (names : List String) (j : Json) (ms : List (String × Json)) :
    only names j = some ms ↔ Only names j ms ∧ ms.length ≤ names.length := by
  unfold only Only
  split
  · rename_i o
    simp only [Json.Members.toListR_eq, Option.ite_none_right_eq_some, Option.some.injEq, Json.obj.injEq,
      exists_eq_left']
    constructor
    · rintro ⟨⟨a, b, c⟩, rfl⟩; exact ⟨⟨rfl, b, c⟩, a⟩
    · rintro ⟨⟨rfl, b, c⟩, a⟩; exact ⟨⟨a, b, c⟩, rfl⟩
  · rename_i h
    simp only [reduceCtorEq, false_iff]
    rintro ⟨⟨⟨o, rfl, -⟩, -⟩, -⟩
    exact h o rfl

theorem member_mem {k : String} {ms : List (String × Json)} {v : Json} (h : member k ms = some v) :
    (k, v) ∈ ms := by
  obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
  have := List.find?_some hm
  simp only [beq_iff_eq] at this
  exact this ▸ List.mem_of_find?_eq_some hm

/-- With no name twice, `member` finds the one there is. -/
theorem mem_member {k : String} : ∀ {ms : List (String × Json)} {v : Json}, (ms.map (·.1)).Nodup →
    (k, v) ∈ ms → member k ms = some v
  | [], _, _, h => by cases h
  | m :: ms, v, nodup, h => by
    simp only [List.map_cons, List.nodup_cons] at nodup
    rcases List.mem_cons.mp h with rfl | h
    · simp [member]
    · have : m.1 ≠ k := fun e => nodup.1 (List.mem_map.mpr ⟨_, h, e.symm⟩)
      have ih := mem_member nodup.2 h
      unfold member at ih ⊢
      rw [List.find?_cons_of_neg (by simpa using this)]
      exact ih

theorem isString_iff (j : Json) : isString j = true ↔ ∃ s, j = .str s := by
  cases j <;> simp [isString, Json.str?]

theorem str_iff (j : Json) (s : String) : j.str? = some s ↔ j = .str s := by
  cases j <;> simp [Json.str?]

theorem each_iff (p : Json → Bool) (j : Json) :
    each p j = true ↔ ∃ is, j = .arr is ∧ is.toList ≠ [] ∧ ∀ x ∈ is.toList, p x = true := by
  cases j <;> simp [each, Json.Items.toListR_eq]

theorem part_ok {j : Json} (h : part j = true) : Spec.Limits.Part j := by
  obtain ⟨ms, hm, h⟩ := (Option.any_eq_true _ _).mp h
  simp only [Bool.and_eq_true, Option.any_eq_true, Option.bind_eq_some_iff, List.contains_iff_mem] at h
  obtain ⟨⟨v, hv, sv⟩, t, ⟨w, hw, tw⟩, ht⟩ := h
  obtain ⟨s, rfl⟩ := (isString_iff v).mp sv
  cases (str_iff w t).mp tw
  exact ⟨ms, ((only_iff _ _ _).mp hm).1, ⟨s, member_mem hv⟩, t, member_mem hw, ht⟩

theorem message_ok {j : Json} (h : message j = true) : Spec.Limits.Message j := by
  obtain ⟨ms, hm, h⟩ := (Option.any_eq_true _ _).mp h
  simp only [Bool.and_eq_true, Option.any_eq_true, Option.bind_eq_some_iff, List.contains_iff_mem,
    Bool.or_eq_true] at h
  obtain ⟨⟨typed, r, ⟨w, hw, rw'⟩, hr⟩, c, hc, content⟩ := h
  have only' := ((only_iff _ _ _).mp hm).1
  cases (str_iff w r).mp rw'
  refine ⟨ms, only', fun v hv => ?_, ⟨r, hr, member_mem hw⟩, c, member_mem hc, ?_⟩
  · rw [mem_member only'.2.2 hv] at typed
    simpa [str_iff] using typed
  · rcases content with s | s
    · exact .inl ((isString_iff c).mp s)
    · obtain ⟨is, e, ne, all⟩ := (each_iff _ _).mp s
      exact .inr ⟨is, e, ne, fun p hp => part_ok (all p hp)⟩

theorem inside_spec {j : Json} {ms : List (String × Json)} (h : inside j = some ms) :
    Only listed j ms ∧ (∀ m ∈ ms, inlined m = true) ∧ (∃ m ∈ ms, m.1 ∈ prompts) := by
  unfold inside at h
  rw [Option.filter_eq_some_iff] at h
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨hm, ⟨all, one⟩, -⟩ := h
  refine ⟨((only_iff _ _ _).mp hm).1, all, ?_⟩
  obtain ⟨m, hm, hp⟩ := List.countP_pos_iff.mp (by omega : 0 < ms.countP (prompts.contains ·.1))
  exact ⟨m, hm, by simpa using hp⟩

theorem inside_ok {j : Json} {ms : List (String × Json)} (h : inside j = some ms) : Inline j := by
  obtain ⟨only', all, prompt⟩ := inside_spec h
  refine ⟨ms, only', prompt, fun m hm hp => ?_, fun m hm hi => ?_, fun m hm hs => ?_⟩
  · have := all m hm
    unfold inlined at this
    rw [ite_eq_left (by simpa using hp), Bool.or_eq_true] at this
    rcases this with s | s
    · exact .inl ((isString_iff _).mp s)
    · obtain ⟨is, e, ne, all⟩ := (each_iff _ _).mp s
      exact .inr ⟨is, e, ne, fun p hp => message_ok (all p hp)⟩
  · have := all m hm
    unfold inlined at this
    have no : prompts.contains m.1 = false ∧ limits.contains m.1 = false := by
      simp only [Spec.Limits.instructions, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with e | e <;> simp [e, prompts, limits]
    rw [no.1, no.2, ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true,
      ite_eq_left (by simpa using hi)] at this
    exact (isString_iff _).mp this
  · have := all m hm
    simp only [inlined, hs, prompts, limits, Spec.Limits.instructions] at this
    revert this
    cases m.2 <;> simp [Json.bool?]

theorem limitOf_nat {j : Json} {n : Nat} (h : limitOf j = some n) : j.nat? = some n := by
  unfold limitOf at h
  split at h
  · rw [Option.ite_none_right_eq_some] at h
    obtain ⟨⟨pos, -⟩, h⟩ := h
    cases h
    simp [Json.nat?, Nat.mod_one, Int.le_of_lt pos]
  · cases h

theorem bound_cases (read : String → Option Json) (i o : Nat) (overhead : Option Nat) (body : String) :
    bound read i o overhead body = ceiling i o ∨
    ∃ more j ms, overhead = some more ∧ read body = some j ∧ inside j = some ms ∧
      bound read i o overhead body = ceiling (min (body.utf8ByteSize + more) i)
        (min ((ms.findSome? fun m => if limits.contains m.1 then limitOf m.2 else none).getD o) o) := by
  unfold bound
  split
  · exact .inl rfl
  · rename_i more
    split
    · exact .inl rfl
    · rename_i ms h
      obtain ⟨j, hj, hm⟩ := Option.bind_eq_some_iff.mp h
      exact .inr ⟨more, j, ms, rfl, hj, hm, rfl⟩

theorem bound_within (read : String → Option Json) (i o : Nat) (overhead : Option Nat) (body : String) :
    Within (bound read i o overhead body) (ceiling i o) := by
  rcases bound_cases read i o overhead body with h | ⟨more, j, ms, -, -, -, h⟩ <;> rw [h]
  · simp [Within, ceiling]
  · simp only [Within, ceiling]; omega

end Limits
