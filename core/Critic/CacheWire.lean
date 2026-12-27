import Critic.CachePlacement

/-! Invariants of the Messages encoder. A successful encoding factors through the validated request,
after authentication and conversion of each original indexed turn. -/
namespace Critic.CachePlacement
open Spec Spec.Anthropic
set_option maxHeartbeats 1000000

/-- A contiguous group made of users and ordinary instructions. -/
def inGroup (m : Message) : Prop := m.role = .user ∨ m.role = .system none

/-- The order just before equal-role blocks coalesce: users first, then precisely
all pending instructions and the group's instructions, before the next assistant.
An empty suffix means end of history. -/
theorem group_end (group pending rest : List Message)
    (g : ∀ a ∈ group, inGroup a)
    (boundary : ∀ a ∈ rest.head?, a.role = .assistant) :
    slide movable passUser pending (group ++ rest) =
      group.filter (fun m => m.role == .user) ++ pending.reverse ++ group.filter movable ++
        slide movable passUser [] rest := by
  induction group generalizing pending with
  | nil =>
    cases rest with
    | nil => simp [slide]
    | cons h t =>
      have ha := boundary h (by simp)
      simp [slide, movable, passUser, ha]
  | cons h t ih =>
    have gt : ∀ a ∈ t, inGroup a := fun a ha => g a (by simp [ha])
    have noClear : ((t ++ rest).head?.any (·.role == .system (some .nextUserMessage))) = false := by
      cases t with
      | nil =>
        cases rest with
        | nil => rfl
        | cons a r => simp [boundary a (by simp)]
      | cons a r => rcases gt a (by simp) with hu | hu <;> simp [hu]
    rcases g h (by simp) with hu | hs
    · have hpass : passUser h (t ++ rest) = true := by unfold passUser; rw [noClear, hu]; rfl
      rw [List.cons_append, slide, ite_eq_right (by simp [movable, hu]), ite_eq_left hpass, ih _ gt]
      simp [movable, hu]
    · have hhold : movable h = true := by simp [movable, hs]
      rw [List.cons_append, slide, ite_eq_left hhold, ih _ gt]
      simp [movable, hs]

/-- Native system protocols preserve all indexed ordinary turns (including tool pairs)
in order, and all instructions relative to assistants and ordinary user turns. -/
def nativeTrace (instructions : Bool) (x : Nat × Turn) : List (Nat × Turn) :=
  if instructions then
    if x.2.role == .user && x.2.parts.any (·.common.isToolResult) then [] else [x]
  else if x.2.role.isSystem then [] else [x]

theorem native_order (ts : List (Nat × Turn)) (s : Bool) :
    (nativeTurns ts).flatMap (nativeTrace s) = ts.flatMap (nativeTrace s) := by
  unfold nativeTurns
  rw [slide_trace _ _ (nativeTrace s) _ [] ts (by simp)]
  · simp
  · intro a b t ha hb
    cases s
    · left; simp [nativeTrace, ha]
    · right; simp [nativeTrace, hb]

private theorem bind_ok {α β : Type} {a : Except Reject α} {f : α → Except Reject β} {y : β}
    (ok : (a >>= f) = .ok y) : ∃ v, a = .ok v ∧ f v = .ok y := by
  cases a with
  | error e => cases ok
  | ok v => exact ⟨v, rfl, ok⟩

/-- The selected request is valid before adding a marker. Every preserved block,
including signatures, appears in its original role and assistant-bounded trace. -/
theorem encode_projection {x : Ctx} {out : NativeRequest}
    (ok : Anthropic.encode x = .ok out) :
    ∃ (ms : List Message) (r : Request), (x.turns.mapM fun (k, t) => message x k t) = .ok ms ∧
      r.messages = place (ms.filter (!·.content.isEmpty)) ∧
      (∀ s, r.messages.flatMap (trace s) = (ms.filter (!·.content.isEmpty)).flatMap (trace s)) ∧
      systemPlaced none r.messages = true ∧ resultsTogether false r.messages = true ∧
      Valid r r.json = true ∧ out = autoCache x.p.module (envelope (host x.p.module) r) := by
  unfold Anthropic.encode at ok
  split at ok
  · cases ok
  obtain ⟨sys, _, ok⟩ := bind_ok ok
  dsimp only at ok
  split at ok
  · cases ok
  split at ok
  · cases ok
  obtain ⟨ms, hms, ok⟩ := bind_ok ok
  split at ok
  · cases ok
  rename_i h
  simp at h
  split at ok
  · rename_i valid
    cases ok
    exact ⟨ms, _, hms, rfl, fun s => place_trace s _, h.1, h.2, valid, rfl⟩
  · cases ok

/-- Direct Messages only. A successful emission has one to four markers; an explicit
marker prevents every change, even to path and headers. Otherwise exactly one new
key is added and the entire remaining object is identical. -/
theorem direct_wire {x : Ctx} {out : NativeRequest}
    (direct : x.p.module = .anthropic .anthropic) (ok : Anthropic.encode x = .ok out) :
    1 ≤ Json.countKey "cache_control" out.body ∧ Json.countKey "cache_control" out.body ≤ 4 ∧
    ∃ r : Request, Valid r r.json = true ∧
      ((Json.countKey "cache_control" r.json ≠ 0 ∧ out = envelope .anthropic r) ∨
       (Json.countKey "cache_control" r.json = 0 ∧ out = { envelope .anthropic r with
          body := .obj (.cons "cache_control" ephemeral (Json.Members.ofList r.members)) })) := by
  obtain ⟨_, r, _, _, _, _, _, valid, eq⟩ := encode_projection ok
  rw [direct] at eq
  change out = autoCache (.anthropic .anthropic) (envelope .anthropic r) at eq
  have bound : Json.countKey "cache_control" r.json ≤ 4 := by
    simp only [Valid, Bool.and_eq_true, decide_eq_true_eq] at valid
    exact valid.2
  subst out
  have le := cache_budget (.anthropic .anthropic) (envelope .anthropic r) bound
  refine ⟨?_, le, r, valid, ?_⟩
  · by_cases z : Json.countKey "cache_control" r.json = 0
    · rw [(cache_one (envelope .anthropic r) (Json.Members.ofList r.members) rfl z).2]; exact Nat.le_refl 1
    · rw [cache_unchanged _ _ (.inr z)]
      change 1 ≤ Json.countKey "cache_control" r.json
      omega
  · by_cases z : Json.countKey "cache_control" r.json = 0
    · exact .inr ⟨z, (cache_one (envelope .anthropic r) _ rfl z).1⟩
    · exact .inl ⟨z, cache_unchanged _ _ (.inr z)⟩

/-- On any other host no marker is added: the output is the validated request in its envelope. -/
theorem other_wire {x : Ctx} {out : NativeRequest}
    (other : x.p.module ≠ .anthropic .anthropic) (ok : Anthropic.encode x = .ok out) :
    ∃ r : Request, Valid r r.json = true ∧ out = envelope (host x.p.module) r := by
  obtain ⟨_, r, _, _, _, _, _, valid, eq⟩ := encode_projection ok
  rw [cache_unchanged _ _ (.inl other)] at eq
  exact ⟨r, valid, eq⟩

/-! ## DeepSeek's endpoint -/

/-- A message with a tool call has a thinking block. -/
def Thought (m : Message) : Prop :=
  m.content.any (isToolUse ·.1) = true → m.content.any (isThinking ·.1) = true

theorem withThinking_thought (role : Role) (bs : List (Block × Bool)) :
    Thought ⟨role, withThinking (.anthropic .deepseek) bs⟩ := by
  intro call
  simp only [withThinking] at call ⊢
  split
  · simp [isThinking]
  · rename_i h
    rw [ite_eq_right h] at call
    simp only [Bool.and_eq_true, Bool.not_eq_true', not_and, Bool.not_eq_false] at h
    exact h ⟨by decide, call⟩

theorem slide_mem {α : Type} (hold : α → Bool) (pass : α → List α → Bool) {a : α} (ms : List α) :
    ∀ pending, a ∈ slide hold pass pending ms → a ∈ pending ∨ a ∈ ms := by
  induction ms with
  | nil => intro pending h; exact .inl (by simpa [slide] using h)
  | cons b tail ih =>
    intro pending h
    rw [slide] at h
    split at h
    · rcases ih _ h with h | h
      · rcases List.mem_cons.mp h with h | h
        · exact .inr (by simp [h])
        · exact .inl h
      · exact .inr (by simp [h])
    · split at h
      · rcases List.mem_cons.mp h with h | h
        · exact .inr (by simp [h])
        · rcases ih _ h with h | h
          · exact .inl h
          · exact .inr (by simp [h])
      · rcases List.mem_append.mp h with h | h
        · exact .inl (by simpa using h)
        · rcases List.mem_cons.mp h with h | h
          · exact .inr (by simp [h])
          · rcases ih _ h with h | h
            · cases h
            · exact .inr (by simp [h])

theorem join_thought (m : Message) (ms : List Message) (hm : Thought m)
    (h : ∀ a ∈ ms, Thought a) : ∀ a ∈ joinSystem m ms, Thought a := by
  cases ms with
  | nil => intro a ha; simp [joinSystem] at ha; exact ha ▸ hm
  | cons n ns =>
    intro a ha
    rw [joinSystem] at ha
    split at ha
    · rcases List.mem_cons.mp ha with e | ha
      · subst e
        intro call
        simp only [List.any_append, Bool.or_eq_true] at call ⊢
        exact call.imp hm (h n (by simp))
      · exact h a (by simp [ha])
    · rcases List.mem_cons.mp ha with e | ha
      · exact e ▸ hm
      · exact h a ha

theorem place_thought (ms : List Message) (h : ∀ a ∈ ms, Thought a) :
    ∀ a ∈ place ms, Thought a := by
  have all : ∀ a ∈ slide movable passUser [] ms, Thought a := fun a ha =>
    (slide_mem _ _ ms [] ha).elim (fun n => by cases n) (h a)
  unfold place
  generalize slide movable passUser [] ms = l at all
  induction l with
  | nil => intro a ha; cases ha
  | cons m t ih =>
    exact join_thought m _ (all m (by simp)) (ih fun a ha => all a (by simp [ha]))

private theorem mapM_mem {α β : Type} (f : α → Except Reject β) (l : List α) :
    ∀ out, l.mapM f = .ok out → ∀ b ∈ out, ∃ a ∈ l, f a = .ok b := by
  induction l with
  | nil => intro out h b hb; cases h; cases hb
  | cons a t ih =>
    intro out h b hb
    rw [List.mapM_cons] at h
    obtain ⟨v, hv, h⟩ := bind_ok h
    obtain ⟨vs, hvs, h⟩ := bind_ok h
    cases h
    rcases List.mem_cons.mp hb with e | hb
    · exact ⟨a, by simp, e ▸ hv⟩
    · obtain ⟨c, hc, e⟩ := ih vs hvs b hb
      exact ⟨c, by simp [hc], e⟩

/-- Whatever models answered the turns before, DeepSeek's endpoint gets no message with a tool call
and without a thinking block. -/
theorem deepseek_thinking {x : Ctx} {out : NativeRequest}
    (d : x.p.module = .anthropic .deepseek) (ok : Anthropic.encode x = .ok out) :
    ∃ r : Request, out = envelope .deepseek r ∧ ∀ m ∈ r.messages, Thought m := by
  obtain ⟨ms, r, hms, hr, _, _, _, _, eq⟩ := encode_projection ok
  rw [cache_unchanged _ _ (.inl (by rw [d]; decide)), d] at eq
  refine ⟨r, eq, ?_⟩
  rw [hr]
  refine place_thought _ fun m hm => ?_
  obtain ⟨⟨k, t⟩, _, e⟩ := mapM_mem _ _ ms hms m (List.mem_filter.mp hm).1
  simp only [message] at e
  obtain ⟨c, _, e⟩ := bind_ok e
  cases e
  rw [d]
  exact withThinking_thought _ _

end Critic.CachePlacement
