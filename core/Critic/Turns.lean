import Spec

/-! Prefix stability and projection of authenticated history. No claim about the authenticity
of a JSON value, the storage transaction or collision resistance. -/
namespace Critic.Turns
open Spec

/-- The suffix consists of canonical turns, not a wire projection. -/
def extend (c : Conversation) (ts : List Turn) : Conversation :=
  { c with turns := c.turns ++ ts }

theorem stable (c : Conversation) (ts : List Turn) {k : Nat} (hk : k ≤ c.turns.length) :
    prefixHash (extend c ts) k = prefixHash c k := by
  simp [prefixHash, prefixDigest, extend, List.take_append_of_le_length hk]

theorem stable_part (c : Conversation) (ts : List Turn) {k : Nat} (hk : k ≤ c.turns.length)
    (p : Profile) (u : Option String) (t : Turn) (x : Part) :
    preparePart p u (extend c ts) k t x = preparePart p u c k t x := by
  simp only [preparePart, owned, stable c ts hk]

/-- Filtering or rendering common data can never manufacture an opaque block. -/
theorem foreign_none (p : Profile) (s : String) (b : Bool) :
    (foreignPart p s b).bind Part.sealed = none := by
  unfold foreignPart
  split
  · rfl
  · split <;> rfl

theorem projected (p : Profile) (u : Option String) (c : Conversation) (k : Nat) (t : Turn)
    (x : Part) (ids : String → String) :
    ((preparePart p u c k t x).map (renamePart ids)).bind Part.sealed =
      x.sealed.filter (fun s => accepts p u (prefixHash c k) s.tag) := by
  have ren (z : Option Part) : (z.map (renamePart ids)).bind Part.sealed = z.bind Part.sealed := by
    cases z with
    | none => rfl
    | some y => cases h : y.common <;> simp [renamePart, h]
  rw [ren]
  have no (h : owned p u c k x = none) : (preparePart p u c k t x).bind Part.sealed = none := by
    simp only [preparePart, h]
    cases x.common <;> simp only [foreign_none] <;> first | rfl | (split <;> rfl)
  cases hs : x.sealed with
  | none => exact no (by simp [owned, hs])
  | some s =>
    by_cases ha : accepts p u (prefixHash c k) s.tag = true
    · simp [Option.filter_some, preparePart, owned, hs, ha]
    · simpa [Option.filter_some, ha] using no (by simp [owned, hs, ha])

/-- Exactly the eligible seals, in order, even after call id renaming and dropping empty turns. -/
theorem prepared (p : Profile) (u : Option String) (c : Conversation) (ids : String → String) :
    (prepare p u c ids).flatMap (fun kt => kt.2.parts.filterMap Part.sealed) =
    (indexed c.turns).flatMap (fun kt => kt.2.parts.filterMap fun x =>
      x.sealed.filter fun s => accepts p u (prefixHash c kt.1) s.tag) := by
  unfold prepare
  induction indexed c.turns with
  | nil => rfl
  | cons kt qs ih =>
    obtain ⟨k,t⟩ := kt
    let f := fun x => (preparePart p u c k t x).map (renamePart ids)
    have hp : (t.parts.filterMap f).filterMap Part.sealed = t.parts.filterMap
        (fun x => x.sealed.filter fun s => accepts p u (prefixHash c k) s.tag) := by
      simp only [List.filterMap_filterMap, f, projected]
    simp only [List.filterMap_cons, List.flatMap_cons, ← hp]
    by_cases h : (t.parts.filterMap f).isEmpty = true
    · have he := List.isEmpty_iff.mp h
      simp only [f] at h he ⊢
      simp only [ite_true, he, List.isEmpty_nil, List.filterMap_nil, List.nil_append, ih]
    · simp only [f] at h ⊢
      simp only [h, Bool.false_eq_true, ite_false, List.flatMap_cons, ih]

theorem self (p : Profile) (c : Conversation) (u : Option String) :
    accepts p u (prefixHash c c.turns.length) (issuer p c u) = true := by
  cases h : p.modelRule <;> simp [accepts, issuer, modelReads, h]

theorem rejected {p : Profile} {u : Option String} {h : String} {t : Tag}
    (bad : t.module ≠ p.module ∨ t.issuer ≠ p.issuer ∨
      (p.accountBound = true ∧ t.account ≠ p.account) ∨ modelReads p t = false ∨
      t.prefixHash ≠ h ∨ (p.module.bindsEndUser = true ∧ t.endUser ≠ u)) :
    accepts p u h t = false := by
  rcases bad with e | e | ⟨a,e⟩ | e | e | ⟨a,e⟩ <;> simp_all [accepts]

/-- A and B have already appended their original answers. The next A and B projections
use both original positions. Neither needs a payload reconstructed from the other's view. -/
theorem switch_back (a b : Profile) (u : Option String) (c : Conversation)
    (x y : Part) (ta tb : Turn) (between later : List Turn) (sa sb : Sealed)
    (hx : x.sealed = some sa) (hy : y.sealed = some sb)
    (ha : sa.tag = issuer a c u)
    (hb : sb.tag = issuer b (extend c (ta :: between)) u)
    (different : a.issuer ≠ b.issuer) (ids : String → String) :
    let d := extend c (ta :: between)
    let e := extend d (tb :: later)
    let view := fun p k t z => (preparePart p u e k t z).map (renamePart ids)
    view a c.turns.length ta x = some (renamePart ids x) ∧
    (view b c.turns.length ta x).bind Part.sealed = none ∧
    (view a d.turns.length tb y).bind Part.sealed = none ∧
    view b d.turns.length tb y = some (renamePart ids y) := by
  intro d e view
  have le : c.turns.length ≤ d.turns.length := by simp [d, extend]
  have ca := stable_part c (ta :: between) (Nat.le_refl _) a u ta x
  have cb := stable_part d (tb :: later) (Nat.le_refl _) b u tb y
  dsimp only [view, e]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [stable_part d _ le, ca]
    simp [preparePart, owned, hx, ha, self]
  · rw [projected, hx, Option.filter_some]
    simp [ha, accepts, issuer, different]
  · rw [projected, hy, Option.filter_some]
    simp [hb, accepts, issuer, Ne.symm different]
  · rw [cb]
    simp [preparePart, owned, hy, hb, self, d]

/-- Even deployments using the same issuer, module, family and native model name
cannot accept one another's scoped seals. -/
theorem different_scopes (p q : ProviderCfg) (d f : DeploymentCfg) (m n : ModelCfg)
    (a b : String) (ha : d.accountScope = some a) (hb : f.accountScope = some b)
    (hne : a ≠ b) (c : Conversation) (u v : Option String) (h : String) :
    accepts (Spec.profileOf f q n) v h (issuer (Spec.profileOf d p m) c u) = false := by
  apply rejected
  right; right; left
  simp [Spec.profileOf, issuer, ha, hb, hne]

/-- A scoped deployment with no override pins the exact upstream model. -/
theorem default_exact (p : ProviderCfg) (d : DeploymentCfg) (m : ModelCfg) (scope : String)
    (ha : d.accountScope = some scope) (hr : d.modelRule = none) (t : Tag) (u : Option String)
    (h : String) (changed : t.model ≠ d.name) :
    accepts (Spec.profileOf d p m) u h t = false := by
  apply rejected
  right; right; right; left
  simp [Spec.profileOf, modelReads, ha, hr, changed]

/-- A stale context cannot even contribute a seal to a renamed common part. -/
theorem invalidated (p : Profile) (u : Option String) (c : Conversation) (k : Nat) (t : Turn)
    (x : Part) (s : Sealed) (hs : x.sealed = some s) (ids : String → String)
    (changed : s.tag.prefixHash ≠ prefixHash c k) :
    ((preparePart p u c k t x).map (renamePart ids)).bind Part.sealed = none := by
  rw [projected, hs, Option.filter_some]
  simp [accepts, changed]
end Critic.Turns
