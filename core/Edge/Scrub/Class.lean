import Edge.Scrub.Text
/-
The class Impl/Edge/Scrub.lean gives a provider's failure, by its status and its text or by what the
core read inside a 200 answer. Edge/Scrub.lean states the laws.
-/
namespace Edge.Scrub
open Spec Spec.Edge Impl.Edge Impl.Edge.Scrub

theorem classes (st : Nat) (b : String) : ∃ c : ErrorClass, classify st b = c.name := by
  unfold classify
  repeat' split
  all_goals first
    | exact ⟨.quotaExceeded, rfl⟩ | exact ⟨.rateLimited, rfl⟩ | exact ⟨.serverError, rfl⟩ | exact ⟨.overloaded, rfl⟩
    | exact ⟨.timeout, rfl⟩ | exact ⟨.authentication, rfl⟩ | exact ⟨.permission, rfl⟩ | exact ⟨.notFound, rfl⟩
    | exact ⟨.requestTooLarge, rfl⟩ | exact ⟨.contextLengthExceeded, rfl⟩ | exact ⟨.invalidRequest, rfl⟩

/-- A status that says what failed: no text of the answer changes its class. -/
def Telling (st : Nat) : Prop := st ∈ [0, 401, 402, 403, 404, 408, 413] ∨ (300 ≤ st ∧ st < 400) ∨ 500 ≤ st

theorem alone (st : Nat) (b b' : String) (h : Telling st) : classify st b = classify st b' := by
  have h429 : st ≠ 429 := by
    rintro rfl
    rcases h with h | h | h
    · simp at h
    · omega
    · omega
  unfold classify
  rw [ite_eq_right h429, ite_eq_right h429]
  by_cases h500 : 500 ≤ st
  · simp only [h500, ite_true]
  · rcases h with h | h | h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · rw [ite_eq_left h, ite_eq_left h]
    · exact absurd h h500

/-- The text has `w` in it, in letters of either case. -/
def Mentions (b w : String) : Prop := ∃ x y, b.toList.map Scrub.lower = x ++ w.toList ++ y

theorem mentions_iff (b : String) (ws : List String) : mentions b ws = true ↔ ∃ w ∈ ws, Mentions b w := by
  simp only [mentions, List.any_eq_true, has_iff, Mentions]

theorem quota (b : String) : classify 429 b =
    if mentions b ["quota", "credit"] then "quota_exceeded" else "rate_limited" := rfl

theorem quota_iff (b : String) : (classify 429 b = "quota_exceeded" ↔ Mentions b "quota" ∨ Mentions b "credit") ∧
    (classify 429 b = "quota_exceeded" ∨ classify 429 b = "rate_limited") := by
  rw [quota]
  constructor
  · rw [show (Mentions b "quota" ∨ Mentions b "credit") ↔ mentions b ["quota", "credit"] = true by simp [mentions_iff]]
    split <;> simp_all
  · split <;> simp

theorem health_iff (st : Nat) (c : String) : healthFailure st c = true ↔
    st = 0 ∨ st = 408 ∨ st = 429 ∨ 500 ≤ st ∨ (st = 200 ∧ c ∈
      ["rate_limited", "quota_exceeded", "overloaded", "server_error", "timeout", "stream_interrupted"]) := by
  unfold healthFailure
  split
  · next h => simp [h]
  · next h =>
    split
    · next h' => subst h'; rw [List.contains_iff_mem]; simp
    · next h' => simp [h, h']

theorem provider_message (r : Redact) (body : Option Json) :
    providerMessage r body = "" ∨ ∃ m, providerMessage r body = scrubMessage r 500 m := by
  unfold providerMessage
  exact iteInduction (motive := fun x => x = "" ∨ ∃ m, x = scrubMessage r 500 m) (fun _ => .inl rfl)
    (fun _ => .inr ⟨_, rfl⟩)

theorem core_coded (e : Members) : (coreFailure e = "" ↔ getStr "origin" (inner "provant" e) ≠ "gateway") ∧
    (coreFailure e ≠ "" → failMessage (coreFailure e) ≠ "") := by
  unfold coreFailure
  simp only
  split
  · next h => simp [h]
  · next h =>
    refine ⟨?_, ?_⟩
    · repeat' split
      all_goals simp_all
    · intro _
      repeat' split
      all_goals decide

theorem inBand_status (e : Members) :
    (inBandFailure e).1 = 200 ∨ (400 ≤ (inBandFailure e).1 ∧ (inBandFailure e).1 < 600) := by
  unfold inBandFailure
  simp only
  split
  · exact .inl rfl
  · split
    · exact .inl rfl
    · next n _ =>
      split
      · exact .inl rfl
      · split <;> exact .inr (by simp only; omega)

/-- A provider that names a type or a code of its own keeps the class the core gave its error. -/
theorem inBand_named (e : Members) (h : absent "type" (inner "provant" e) = false ∨ absent "code" e = false) :
    (inBandFailure e).2 = getStr "type" e ∨ inBandFailure e = (200, "server_error") := by
  unfold inBandFailure
  simp only
  split
  · exact .inr rfl
  · split
    · exact .inl rfl
    · split
      · exact .inl rfl
      · rcases h with h | h <;> simp [h]

end Edge.Scrub
