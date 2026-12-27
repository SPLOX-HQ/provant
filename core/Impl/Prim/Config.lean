import Spec
import Std.Data.HashSet.Lemmas
import Impl.Mirror.Config
/-
Impl.Prim.Config: `Spec.Check.dup` (the first name listed a second time) by one pass with a hash
set. The specification decides `List.Nodup` pairwise, a recursion one stack frame per name and
quadratic, and finds the name by `take i` at every place. Here the names seen so far are kept in a
hash set and the first name already in it is the answer.
Also `cyclic` (a route reaches itself): the specification gathers the routes reached level by level
with a recursion one frame per level (`reach`, as many levels as routes); here each level is tested
as it is made, in a tail loop. And `model`: the efforts' names have no duplicate, by the same hash
set loop, instead of `List.Nodup` decided pairwise.
Contracts: `dupR_eq : @dupR = @dup`, `cyclicR_eq : @cyclicR = @cyclic`, `modelR_eq : @modelR = @model`.
-/
namespace Spec.Check

/-- The first name of `l` that is in `seen` or earlier in `l`. -/
def firstDupL : List String → List String → Option String
  | _, [] => none
  | seen, a :: t => if a ∈ seen then some a else firstDupL (seen ++ [a]) t

theorem firstDupL_none : ∀ (seen l : List String),
    firstDupL seen l = none ↔ (l.Nodup ∧ ∀ x ∈ l, x ∉ seen)
  | _, [] => by simp [firstDupL]
  | seen, a :: t => by
    simp only [firstDupL]
    by_cases h : a ∈ seen
    · simp only [h, ite_true, reduceCtorEq, false_iff, not_and, List.nodup_cons]
      intro _ hx
      exact hx a List.mem_cons_self h
    · simp only [h, ite_false]
      rw [firstDupL_none (seen ++ [a]) t]
      constructor
      · rintro ⟨hn, hx⟩
        refine ⟨List.nodup_cons.mpr ⟨fun ha => hx a ha (List.mem_append_right _ (List.mem_singleton_self a)), hn⟩, ?_⟩
        intro x hx'
        rcases List.mem_cons.mp hx' with rfl | hx'
        · exact h
        · exact fun hs => hx x hx' (List.mem_append_left _ hs)
      · rintro ⟨hnd, hx⟩
        obtain ⟨ha, hn⟩ := List.nodup_cons.mp hnd
        refine ⟨hn, fun x hx' hs => ?_⟩
        rcases List.mem_append.mp hs with hs | hs
        · exact hx x (List.mem_cons_of_mem _ hx') hs
        · rw [List.mem_singleton] at hs; subst hs; exact ha hx'

theorem find_zipIdx : ∀ (p l : List String),
    ((l.zipIdx p.length).find? (fun x => ((p ++ l).take x.2).contains x.1)).map (·.1) = firstDupL p l
  | _, [] => by simp [firstDupL]
  | p, a :: t => by
    rw [List.zipIdx_cons, List.find?_cons]
    have htake : (p ++ a :: t).take p.length = p := List.take_left' rfl
    simp only [htake]
    by_cases h : a ∈ p
    · have hc : p.contains a = true := List.contains_iff_mem.mpr h
      simp [hc, firstDupL, h]
    · have hc : p.contains a = false := by
        cases hh : p.contains a
        · rfl
        · exact absurd (List.contains_iff_mem.mp hh) h
      simp only [hc, firstDupL, h, ite_false]
      have := find_zipIdx (p ++ [a]) t
      simp only [List.length_append, List.length_singleton, List.append_assoc, List.singleton_append] at this
      exact this

def dupLoop (seen : Std.HashSet String) : List String → Option String
  | [] => none
  | a :: t => if seen.contains a then some a else dupLoop (seen.insert a) t

theorem dupLoop_eq : ∀ (l : List String) (seen : Std.HashSet String) (s : List String),
    (∀ x, seen.contains x = true ↔ x ∈ s) → dupLoop seen l = firstDupL s l
  | [], _, _, _ => rfl
  | a :: t, seen, s, h => by
    simp only [dupLoop, firstDupL]
    by_cases hc : seen.contains a = true
    · simp [hc, (h a).mp hc]
    · have hm : a ∉ s := fun hm => hc ((h a).mpr hm)
      simp only [hc, hm, Bool.false_eq_true, ite_false]
      apply dupLoop_eq t (seen.insert a) (s ++ [a])
      intro x
      rw [Std.HashSet.contains_insert]
      simp only [Bool.or_eq_true, beq_iff_eq, List.mem_append, List.mem_singleton, h x]
      exact ⟨fun hx => hx.elim (fun e => Or.inr e.symm) Or.inl,
             fun hx => hx.elim Or.inr (fun e => Or.inl e.symm)⟩

def dupR (path : String → String) (names : List String) : Option ConfigError :=
  match dupLoop ∅ names with
  | none => none
  | some n => err (path n) (.duplicateName n)

theorem dupR_eq : @dupR = @dup := by
  funext path names
  have hl : dupLoop ∅ names = firstDupL [] names := dupLoop_eq names ∅ [] (by intro x; simp)
  have hf := find_zipIdx [] names
  simp only [List.length_nil, List.nil_append] at hf
  unfold dupR dup
  rw [hl]
  by_cases hn : names.Nodup
  · have : firstDupL [] names = none := (firstDupL_none [] names).mpr ⟨hn, by simp⟩
    simp [hn, this]
  · simp only [hn, ite_false]
    cases hd : firstDupL [] names with
    | none => exact absurd ((firstDupL_none [] names).mp hd).1 hn
    | some n =>
      rw [hd] at hf
      cases hfind : names.zipIdx.find? (fun x => (names.take x.2).contains x.1) with
      | none => rw [hfind] at hf; cases hf
      | some x =>
        rw [hfind] at hf
        obtain ⟨n', i⟩ := x
        simp only [Option.map_some, Option.some.injEq] at hf
        subst hf
        rfl

/-- `(reach c n rs).contains r`, level by level. -/
def cyclicL (c : Config) (r : String) : Nat → List String → Bool
  | 0, rs => rs.contains r
  | n + 1, rs => rs.contains r || cyclicL c r n (rs.flatMap (routeRefs c))

theorem cyclicL_eq (c : Config) (r : String) : ∀ (n : Nat) (rs : List String),
    cyclicL c r n rs = (reach c n rs).contains r
  | 0, rs => rfl
  | n + 1, rs => by rw [cyclicL, reach, List.contains_append, cyclicL_eq c r n]

def cyclicR (c : Config) (r : String) : Bool := cyclicL c r c.routes.length (routeRefs c r)

theorem cyclicR_eq : @cyclicR = @cyclic := by
  funext c r
  rw [cyclicR, cyclicL_eq]
  rfl

theorem dupLoop_isNone (l : List String) : (dupLoop ∅ l).isNone = true ↔ l.Nodup := by
  rw [dupLoop_eq l ∅ [] (by intro x; simp), Option.isNone_iff_eq_none, firstDupL_none]
  simp

def modelR (m : ModelCfg) : Option ConfigError :=
  let path := "models." ++ m.name
  first [priceR (path ++ ".price") m.price,
    if (dupLoop ∅ (m.efforts.map (·.2))).isNone = true ∧ ¬(m.capabilities.reasoning ∧ m.efforts = []) then none
    else err (path ++ ".efforts") .badEfforts,
    match m.bytesPerToken with
    | some r =>
      if r.den = 0 then err (path ++ ".bytes_per_token") .zeroDenominator
      else if r.num = 0 then err (path ++ ".bytes_per_token") .nonPositiveBytesPerToken else none
    | none => none]

theorem modelR_eq : @modelR = @model := by
  funext m
  have h : ((dupLoop ∅ (m.efforts.map (·.2))).isNone = true ∧ ¬(m.capabilities.reasoning ∧ m.efforts = []))
      = ((m.efforts.map (·.2)).Nodup ∧ ¬(m.capabilities.reasoning ∧ m.efforts = [])) := by
    rw [dupLoop_isNone]
  unfold modelR model
  rw [priceR_eq]
  by_cases hc : (m.efforts.map (·.2)).Nodup ∧ ¬(m.capabilities.reasoning ∧ m.efforts = [])
  · have hc' : (dupLoop ∅ (m.efforts.map (·.2))).isNone = true ∧ ¬(m.capabilities.reasoning ∧ m.efforts = []) := by
      rw [h]; exact hc
    simp only [hc, hc', ite_true]
    cases m.bytesPerToken <;> rfl
  · have hc' : ¬((dupLoop ∅ (m.efforts.map (·.2))).isNone = true ∧ ¬(m.capabilities.reasoning ∧ m.efforts = [])) := by
      rw [h]; exact hc
    simp only [hc, hc', ite_false]
    cases m.bytesPerToken <;> rfl

end Spec.Check
