import Spec
import Critic.Claims

/-! The laws MidSystemProjection and DirectCache, which `Critic.holds` takes from here. The trace
lemmas after them apply to arbitrary prepared Messages histories, including signed blocks and tool
results. -/
namespace Critic.CachePlacement
open Spec Spec.Anthropic
set_option maxHeartbeats 0
set_option maxRecDepth 10000

private theorem checkChat {p : Profile} {j : Json} {f : Obs → Bool}
    (ok : f (answer (.chat p j)) = true) : Answers Spec.spec (.chat p j) f := by
  intro o h
  rw [h.1 (fun _ he => by cases he)]
  exact ok

theorem midSystemProjection : MidSystemProjection Spec.spec := by
  unfold MidSystemProjection
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply checkChat <;> decide +kernel

theorem directCache : DirectCache Spec.spec := by
  unfold DirectCache
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply checkChat <;> decide +kernel

/-- A trace can observe either side of the interchange. No other entries may cross. -/
theorem slide_trace {α β : Type} (hold : α → Bool) (pass : α → List α → Bool)
    (f : α → List β)
    (sep : ∀ a b t, hold a = true → pass b t = true → f a = [] ∨ f b = [])
    (pending xs : List α) (all : ∀ a ∈ pending, hold a = true) :
    (slide hold pass pending xs).flatMap f = pending.reverse.flatMap f ++ xs.flatMap f := by
  induction xs generalizing pending with
  | nil => simp [slide]
  | cons b t ih =>
    rw [slide]
    split
    · rename_i h
      rw [ih _ (by simp [h]; exact all)]
      simp
    · split
      · rename_i hp
        rw [List.flatMap_cons, ih _ all, List.flatMap_cons]
        by_cases emp : f b = []
        · simp [emp]
        have e : pending.reverse.flatMap f = [] := by
          apply List.flatMap_eq_nil_iff.mpr
          intro a ha
          exact (sep a b t (all a (List.mem_reverse.mp ha)) hp).resolve_right emp
        simp [e]
      · simp [ih [] (by simp)]

/-- When observing systems, retain the assistant boundaries and every system block,
including its cache flag. When observing users, keep all non-moving messages intact
(in particular tool results and the exact positions of every `clear_at`). -/
def trace (systems : Bool) (m : Message) : List Message :=
  if movable m then
    if systems then m.content.map (fun b => ⟨.system none, [b]⟩) else []
  else if systems && m.role == .user then [] else [m]

theorem join_trace (s : Bool) (m : Message) (ms : List Message) :
    (joinSystem m ms).flatMap (trace s) = trace s m ++ ms.flatMap (trace s) := by
  cases ms with
  | nil => simp [joinSystem]
  | cons n ns =>
    rw [joinSystem]
    split
    · rename_i h
      simp only [Bool.and_eq_true] at h
      obtain ⟨hm, hn⟩ := h
      have he : movable ⟨.system none, m.content ++ n.content⟩ = true := rfl
      cases s <;> simp [trace, he, hm, hn]
    · rfl

theorem place_trace (s : Bool) (ms : List Message) :
    (place ms).flatMap (trace s) = ms.flatMap (trace s) := by
  have fold (l : List Message) : (l.foldr joinSystem []).flatMap (trace s) = l.flatMap (trace s) := by
    induction l with
    | nil => rfl
    | cons h t ih => rw [List.foldr_cons, join_trace, ih, List.flatMap_cons]
  unfold place
  rw [fold, slide_trace movable passUser (trace s) _ [] ms (by simp)]
  · simp
  · intro a b t ha hb
    simp only [passUser, Bool.and_eq_true] at hb
    have hb' := hb.1
    have nb : movable b = false := by
      have eq := of_decide_eq_true (show decide (b.role = .user) = true from hb')
      simp [movable, eq]
    cases s <;> simp [trace, ha, nb, hb']

/-- A request for another host, or one that carries a marker already, stays exactly the same: path,
headers and body. -/
theorem cache_unchanged (m : Module) (r : NativeRequest)
    (h : m ≠ .anthropic .anthropic ∨ Json.countKey "cache_control" r.body ≠ 0) :
    autoCache m r = r := by
  unfold autoCache
  split
  · rename_i ok
    exact False.elim (h.elim (· ok.1) (· ok.2))
  · rfl

theorem cache_one (r : NativeRequest) (ms : Json.Members) (obj : r.body = .obj ms)
    (zero : Json.countKey "cache_control" r.body = 0) :
    autoCache (.anthropic .anthropic) r = { r with body := .obj (.cons "cache_control" ephemeral ms) } ∧
    Json.countKey "cache_control" (autoCache (.anthropic .anthropic) r).body = 1 := by
  have h : autoCache (.anthropic .anthropic) r = { r with body := .obj (.cons "cache_control" ephemeral ms) } := by
    unfold autoCache
    rw [if_pos ⟨rfl, zero⟩, obj]
    rfl
  refine ⟨h, ?_⟩
  rw [h]
  rw [obj] at zero
  change 1 + Json.countKey "cache_control" (.obj ms) = 1
  rw [zero]

theorem cache_budget (m : Module) (r : NativeRequest) (bound : Json.countKey "cache_control" r.body ≤ 4) :
    Json.countKey "cache_control" (autoCache m r).body ≤ 4 := by
  by_cases h : m ≠ .anthropic .anthropic ∨ Json.countKey "cache_control" r.body ≠ 0
  · rwa [cache_unchanged _ _ h]
  have hm : m = .anthropic .anthropic := Classical.byContradiction fun ne => h (.inl ne)
  have hz : Json.countKey "cache_control" r.body = 0 := Classical.byContradiction fun ne => h (.inr ne)
  rw [hm]
  cases e : r.body with
  | obj ms => rw [(cache_one r ms e hz).2]; decide
  | _ => unfold autoCache; rw [if_pos ⟨rfl, hz⟩, e]; exact bound

end Critic.CachePlacement
