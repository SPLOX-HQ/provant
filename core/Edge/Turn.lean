import Impl.Edge.Stream
/-
Edge.Turn: what a client reads of a conversation the gateway keeps, and what is stored of it
(Impl/Edge/Turn.lean).
-/
namespace Edge.Turn
open Spec Spec.Edge Impl.Edge

mutual
/-- No private state of a model where a conversation holds its parts. -/
inductive Clean : Json → Prop where
  | obj {ms} : CleanMembers ms → Clean (.obj ms)
  | arr {is} : CleanItems is → Clean (.arr is)
  | other {j} : (∀ ms, j ≠ .obj ms) → (∀ is, j ≠ .arr is) → Clean j
inductive CleanMembers : Json.Members → Prop where
  | nil : CleanMembers .nil
  | cons {k v t} : k ∉ privateKeys → (k ∈ carriers → Clean v) → CleanMembers t → CleanMembers (.cons k v t)
inductive CleanItems : Json.Items → Prop where
  | nil : CleanItems .nil
  | cons {j t} : Clean j → CleanItems t → CleanItems (.cons j t)
end

mutual
/-- What is left of a value has none of it. -/
theorem strip_clean : ∀ j, Clean (strip j)
  | .obj ms => .obj (stripMembers_clean _ ms)
  | .arr is => .arr (stripItems_clean is)
  | .null => .other (by simp [strip]) (by simp [strip])
  | .bool _ => .other (by simp [strip]) (by simp [strip])
  | .num _ _ => .other (by simp [strip]) (by simp [strip])
  | .numLit _ => .other (by simp [strip]) (by simp [strip])
  | .str _ => .other (by simp [strip]) (by simp [strip])
theorem stripMembers_clean : ∀ (echo : Bool) (ms : Json.Members), CleanMembers (stripMembers echo ms)
  | _, .nil => .nil
  | echo, .cons k v t => by
    simp only [stripMembers]
    split
    · exact stripMembers_clean echo t
    · next h =>
      simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq, not_or] at h
      refine .cons h.1 (fun hc => ?_) (stripMembers_clean echo t)
      simp only [List.contains_eq_mem, hc, decide_true, ite_true]
      exact strip_clean v
theorem stripItems_clean : ∀ is : Json.Items, CleanItems (stripItems is)
  | .nil => .nil
  | .cons j t => by
    simp only [stripItems]
    split
    · exact stripItems_clean t
    · exact .cons (strip_clean j) (stripItems_clean t)
end

/-- A turn is stored only of an answer that came whole. -/
theorem saved_whole {s : Impl.Edge.Stream} {t : Saved} (h : s.saved = some t) : s.over = some .clean := by
  simp only [Impl.Edge.Stream.saved] at h
  split at h
  · assumption
  · simp at h

/-- What is stored of an answer: its seals name the account of the conversation, and the state stands
beside the message when the client sends the whole transcript back, in it otherwise. -/
theorem save_sealed {k : Keep} {block : Option Json} {ms : Members} {t : Saved} (h : save k block ms = some (some t)) :
    k.id ≠ "" ∧ (∃ p is, within "provant" ms = some p ∧ Impl.Edge.get "parts" p = some (.arr is) ∧
      sealedFor k is.toList = true) ∧
    (k.replay = true → t.answer = ms.filter (·.1 ≠ "provant") ∧ t.block = block ∧ block ≠ none) ∧
    (k.replay = false → t.answer = ms ∧ t.block = none) := by
  simp only [save, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨p, hp, h⟩ := h
  split at h
  · next is hi =>
    simp only [Option.bind_some] at h
    split at h
    · simp at h
    · split at h
      · simp at h
      · next hid =>
        split at h
        · simp at h
        · next hs =>
          refine ⟨hid, ⟨p, is, hp, hi, by simpa using hs⟩, ?_⟩
          split at h
          · next hr =>
            simp only [Option.map_eq_some_iff, Option.some.injEq] at h
            obtain ⟨b, hb, rfl⟩ := h
            exact ⟨fun _ => ⟨rfl, hb.symm, by simp [hb]⟩, fun hf => by simp [hr] at hf⟩
          · next hr =>
            simp only [Option.some.injEq] at h
            subst h
            exact ⟨fun ht => absurd ht hr, fun _ => ⟨rfl, rfl⟩⟩
  · simp at h

end Edge.Turn
