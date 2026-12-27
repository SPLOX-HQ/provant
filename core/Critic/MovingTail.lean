import Critic.Turns

/-! The projection of a moving request tail. As in Critic/Turns.lean, non-collision of digests of
edited inputs is a premise, not a theorem about SHA-256. -/
namespace Critic.MovingTail
open Spec Spec.RequestTail

variable (p : Profile) (u : Option String) (c : Conversation) (k : Nat) (t xTail : Turn)
  (x : Part) (ids : String → String)

abbrev view := project p u c ids (alternative c) indexed (preparePart p u c) (prepare p u c)

theorem default_exact (off : p.requestTail = false) : view p u c ids = prepare p u c ids := by
  simp [view, project, enabled, off]

theorem managed (d : DeploymentCfg) (pc : ProviderCfg) (m : ModelCfg) (a : String)
    (ha : d.accountScope = some a) : (profileOf d pc m).requestTail = false := by
  simp [profileOf, ha]

theorem no_tail (h : last? c.turns.toArray = none) : view p u c ids = prepare p u c ids := by
  simp [view, project, h]

def alt : Thunk (Option String) := Thunk.mk fun _ =>
  if candidate c.turns.toArray k then some ((alternative c xTail).lookup k) else none

def allow (s : Sealed) : Bool :=
  accepts p u (prefixHash c k) s.tag ||
    (same p u s.tag && (alt c k xTail).get == some s.tag.prefixHash)

private theorem renameSeal (y : Option Part) :
    (y.map (renamePart ids)).bind Part.sealed = y.bind Part.sealed := by
  cases y with
  | none => rfl
  | some z => cases h : z.common <;> simp [renamePart, h]

/-- The sealed value, payload and original tag included, after recovery and renaming. -/
theorem part :
    ((recover p u (alt c k xTail) x (preparePart p u c k t x)).map (renamePart ids)).bind
      Part.sealed = x.sealed.filter (allow p u c k xTail) := by
  have h := Turns.projected p u c k t x ids
  rw [renameSeal] at h ⊢
  unfold recover
  rw [h]
  cases hs : x.sealed with
  | none => simpa [hs] using h
  | some s =>
    rw [hs] at h
    cases ha : accepts p u (prefixHash c k) s.tag <;>
      simp only [Option.filter_some, allow, ha, Bool.false_eq_true, ite_false, ite_true,
        Bool.false_or, Bool.true_or, Option.isSome_none, Option.isSome_some] at h ⊢
    · split <;> simp only [Option.bind_some, hs, h]
    · exact h

/-- Full successful opt-in path: exact list of original seals in original order.
The caller never picks a tail position, index, or turn from a projected history. -/
theorem projected (on : enabled p = true) (ending : last? c.turns.toArray = some xTail) :
    (view p u c ids).flatMap (fun kt => kt.2.parts.filterMap Part.sealed) =
    (indexed c.turns).flatMap (fun kt => kt.2.parts.filterMap fun y =>
      y.sealed.filter (allow p u c kt.1 xTail)) := by
  simp only [view, project, on, Bool.not_true, Bool.false_eq_true, ite_false, ending]
  induction indexed c.turns with
  | nil => rfl
  | cons kt qs ih =>
    obtain ⟨i,z⟩ := kt
    let f := fun y => (recover p u (alt c i xTail) y (preparePart p u c i z y)).map (renamePart ids)
    have hp : (z.parts.filterMap f).filterMap Part.sealed = z.parts.filterMap
        (fun y => y.sealed.filter (allow p u c i xTail)) := by
      simp only [List.filterMap_filterMap, f, part]
    simp only [List.filterMap_cons, List.flatMap_cons, ← hp]
    by_cases h : (z.parts.filterMap f).isEmpty = true
    · have he := List.isEmpty_iff.mp h
      simp only [f, alt] at h he ⊢
      simp only [ite_true, he, List.isEmpty_nil, List.filterMap_nil, List.nil_append, ih]
    · simp only [f, alt] at h ⊢
      simp only [h, Bool.false_eq_true, ite_false, List.flatMap_cons, ih]

theorem exact_first (s : Sealed) (hs : x.sealed = some s)
    (ok : accepts p u (prefixHash c k) s.tag = true) (other : Thunk (Option String)) :
    recover p u other x (preparePart p u c k t x) = some x := by
  simp [recover, preparePart, owned, hs, ok]

/-- Any following suffix is allowed as long as it still ends with the original
eligible instruction and satisfies the user anchors. -/
theorem restored (pre suffix : List Turn) (sys : List Part) (tools : List Tool) (bytes : String)
    (hc : c = ⟨sys, tools, pre ++ t :: suffix⟩) (hk : k = pre.length)
    (eligible : candidate c.turns.toArray k = true) :
    allow p u c k xTail ⟨issuer p ⟨sys, tools, pre ++ [xTail]⟩ u, bytes⟩ = true := by
  have eq : prior c k xTail = ⟨sys, tools, pre ++ [xTail]⟩ := by
    simp [hc, hk, prior]
  simp only [allow, alt, Thunk.get, alternative, eligible, ite_true, eq]
  simp [same, issuer, hk]

theorem ineligible (s : Sealed) (miss : accepts p u (prefixHash c k) s.tag = false)
    (bad : candidate c.turns.toArray k = false) : allow p u c k xTail s = false := by
  simp [allow, miss, alt, Thunk.get, bad]

theorem foreign (s : Sealed) (miss : accepts p u (prefixHash c k) s.tag = false)
    (bad : s.tag.module ≠ p.module ∨ s.tag.issuer ≠ p.issuer ∨ s.tag.account ≠ p.account ∨
           s.tag.model ≠ p.model ∨ s.tag.modelFamily ≠ p.modelFamily ∨ s.tag.endUser ≠ u) :
    allow p u c k xTail s = false := by
  rcases bad with h|h|h|h|h|h <;> simp [allow, miss, same, h]

/-- Includes any change to a user, tool result, tool schema, standing system or
final instruction that changes both compared hashes. -/
theorem edited (s : Sealed) (h : s.tag.prefixHash ≠ prefixHash c k)
    (ha : s.tag.prefixHash ≠ prefixHash (prior c k xTail) (k+1)) :
    allow p u c k xTail s = false := by
  cases hc : candidate c.turns.toArray k <;> simp [allow, accepts, h, alt, Thunk.get, alternative, hc, Ne.symm ha]

/-- An edit to any earlier user (including a tool-result turn) remains in both
preimages. This uses only non-collision on the two concrete comparisons. -/
theorem user_or_tool_edit (pre post rest : List Turn) (old new : List Part) (s : Sealed)
    (changed : Digest.turn ⟨.user, old⟩ ≠ Digest.turn ⟨.user, new⟩)
    (hc : c.turns = (pre ++ ⟨.user, new⟩ :: post) ++ rest)
    (hk : k = (pre ++ ⟨.user, new⟩ :: post).length)
    (issued : s.tag.prefixHash = prefixHash
      { c with turns := (pre ++ ⟨.user, old⟩ :: post) ++ [xTail] } (k+1))
    (noCollision : ∀ extra : List Turn, extra = [] ∨ extra = [xTail] →
      Digest.turn ⟨.user, old⟩ ≠ Digest.turn ⟨.user, new⟩ →
      prefixHash { c with turns := (pre ++ ⟨.user, old⟩ :: post) ++ [xTail] } (k+1) ≠
      prefixHash { c with turns := (pre ++ ⟨.user, new⟩ :: post) ++ extra } (k + extra.length)) :
    allow p u c k xTail s = false := by
  have take : c.turns.take k = pre ++ ⟨.user, new⟩ :: post := by rw [hc, hk, List.take_left]
  apply edited
  · rw [issued]
    have he : prefixHash c k = prefixHash { c with turns := pre ++ ⟨.user, new⟩ :: post } k := by
      simp only [prefixHash, prefixDigest, take]; rw [hk, List.take_length]
    rw [he]
    simpa using noCollision [] (.inl rfl) changed
  · rw [issued]
    simpa only [prior, take, List.length_singleton] using noCollision [xTail] (.inr rfl) changed

private def q (s : String) : Turn := ⟨.user, [⟨.text s, none, false⟩]⟩
private def result (s : String) : Turn := ⟨.user, [⟨.toolResult "id" [.text s] false, none, false⟩]⟩
private def a : Turn := ⟨.assistant, []⟩
private def sys : Turn := ⟨.system none, [⟨.text "tail", none, false⟩]⟩

example : candidate #[q "q",a,result "ok",a,q "v",sys] 1 = true ∧
          candidate #[q "q",a,result "ok",a,q "v",sys] 3 = true ∧
          candidate #[q "q",a,a,q "v",sys] 2 = false ∧
          candidate #[q "q",a,sys] 1 = false ∧
          last? #[q "q",a,q "v",sys] = some sys ∧ last? #[q "q",sys,sys] = none ∧
          last? #[q "q",{sys with role := .system (some .nextUserMessage)}] = none ∧
          last? #[q "q",{sys with parts := [⟨.text "tail", none, true⟩]}] = none ∧
          last? #[q "q",{sys with parts := [⟨.text "", none, false⟩]}] = none := by decide

end Critic.MovingTail
