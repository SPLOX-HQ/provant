import Critic.MovingTail
import Std.Data.String.ToNat

/- The history is an input, never a target-specific view. Each step reads the
current conversation, then keeps it (retry), appends turns, or replaces it. -/
namespace Critic.Transitions
open Spec Spec.RequestTail

structure Target where
  profile : Profile
  user : Option String
  ids : String → String

def observed (c : Conversation) (d : Target) : List Sealed :=
  (MovingTail.view d.profile d.user c d.ids).flatMap (fun x => x.2.parts.filterMap Part.sealed)

def eligible (c : Conversation) (d : Target) (k : Nat) (s : Sealed) : Bool :=
  let p := d.profile
  let exact := accepts p d.user (prefixHash c k) s.tag
  if enabled p then
    match last? c.turns.toArray with
    | none => exact
    | some tail => MovingTail.allow p d.user c k tail s
  else exact

def expected (c : Conversation) (d : Target) : List Sealed :=
  (indexed c.turns).flatMap (fun kt => kt.2.parts.filterMap fun x =>
    x.sealed.filter (fun s => eligible c d kt.1 s))

theorem single (c : Conversation) (d : Target) : observed c d = expected c d := by
  cases h : enabled d.profile with
  | false =>
    simp only [observed, expected, eligible, MovingTail.view, project, h, Bool.not_false,
      ite_true, Bool.false_eq_true, ite_false]
    exact Turns.prepared d.profile d.user c d.ids
  | true =>
    cases ht : last? c.turns.toArray with
    | none =>
      simp only [observed, expected, eligible, MovingTail.no_tail d.profile d.user c d.ids ht, h, ht, ite_true]
      exact Turns.prepared d.profile d.user c d.ids
    | some tail =>
      simp only [observed, expected, eligible, h, ht, ite_true]
      exact MovingTail.projected d.profile d.user c tail d.ids h ht

inductive Change where
  | retry
  | append (extra : List Turn)
  | replace (next : Conversation)

def update (c : Conversation) : Change → Conversation
  | .retry => c
  | .append ts => Turns.extend c ts
  | .replace next => next

abbrev Step := Target × Change

def history (c : Conversation) (steps : List Step) : Conversation :=
  steps.foldl (fun h s => update h s.2) c

def trace (view : Conversation → Target → List Sealed) (c : Conversation) : List Step → List (List Sealed)
  | [] => []
  | (d,change) :: rest => view c d :: trace view (update c change) rest

/-- The order and multiplicity of the eligible originals agree at every step. -/
theorem all_transitions (c : Conversation) (steps : List Step) :
    trace observed c steps = trace expected c steps := by
  induction steps generalizing c with
  | nil => rfl
  | cons s rest ih => cases s; simp only [trace, single, ih]

/-- With the same edits and append deltas, all prior routing choices are irrelevant. -/
theorem route_independent (c : Conversation) (xs ys : List Step) (d : Target)
    (h : xs.map Prod.snd = ys.map Prod.snd) :
    observed (history c xs) d = expected (history c ys) d := by
  have canonical (zs : List Step) : history c zs = (zs.map Prod.snd).foldl update c := by
    simp only [history, List.foldl_map]
  rw [canonical xs, canonical ys, h, single]

/-- Any number of retries and appends leaves the hashes of the prefixes already there unchanged. -/
theorem stable (c : Conversation) (xs : List Step) (k : Nat) (hk : k ≤ c.turns.length)
    (noEdit : ∀ s ∈ xs, s.2 = Change.retry ∨ ∃ ts, s.2 = Change.append ts) :
    prefixHash (history c xs) k = prefixHash c k := by
  induction xs generalizing c with
  | nil => rfl
  | cons s rest ih =>
    have tail := fun x hx => noEdit x (List.mem_cons_of_mem s (show x ∈ rest from hx))
    change prefixHash (history (update c s.2) rest) k = _
    rcases noEdit s (List.mem_cons_self ..) with h | ⟨ts,h⟩
    · rw [h]; exact ih c hk tail
    · rw [h, update, ih _ (by simp [Turns.extend]; omega) tail, Turns.stable c ts hk]

/-! ## The ids of tool calls -/

theorem assignIds_keys (idOk : String → Bool) : ∀ (l names : List String) (n : Nat),
    (assignIds idOk names n l).map (·.1) = l
  | [], _, _ => rfl
  | b :: bs, names, n => by
    unfold assignIds
    split
    · rw [List.map_cons, assignIds_keys idOk bs]
    · simp only [List.map_cons, assignIds_keys idOk bs]

theorem callId_inj {k k' j : Nat} (h : callId k j = callId k' j) : k = k' :=
  Nat.repr_injective ((String.append_right_inj _).mp
    ((String.append_left_inj _).mp ((String.append_left_inj _).mp h)))

/-- When the id found is used, so are all that were tried. -/
theorem fresh_or (used : String → Bool) (j : Nat) : ∀ (f k : Nat),
    used (freshCallId used j f k) = true → ∀ i, i ≤ f → used (callId (k + i) j) = true
  | 0, k, h, i, hi => by cases Nat.le_zero.mp hi; exact h
  | f + 1, k, h, i, hi => by
    unfold freshCallId at h
    split at h
    · rename_i hu
      cases i with
      | zero => exact hu
      | succ i =>
        have := fresh_or used j f (k + 1) h i (Nat.le_of_succ_le_succ hi)
        rwa [show k + (i + 1) = k + 1 + i by omega]
    · rename_i hu; exact absurd h hu

theorem fresh (m : List (String × String)) (j k : Nat) :
    taken m (freshCallId (taken m) j (2 * m.length) k) = false := by
  cases h : taken m (freshCallId (taken m) j (2 * m.length) k) with
  | false => rfl
  | true =>
    have all := fresh_or (taken m) j _ k h
    have nd : ((List.range (2 * m.length + 1)).map fun i => callId (k + i) j).Nodup := by
      rw [List.Nodup, List.pairwise_map]
      exact List.nodup_range.imp fun ne e => ne (by have := callId_inj e; omega)
    have sub : ((List.range (2 * m.length + 1)).map fun i => callId (k + i) j) ⊆
        m.map (·.1) ++ m.map (·.2) := by
      intro s hs
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hs
      have := all i (by have := List.mem_range.mp hi; omega)
      simp only [taken, List.any_eq_true, Bool.or_eq_true, beq_iff_eq] at this
      obtain ⟨e, he, h1 | h2⟩ := this
      · exact List.mem_append_left _ (List.mem_map.mpr ⟨e, he, h1⟩)
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨e, he, h2⟩)
    have := nd.length_le_of_subset sub
    simp only [List.length_map, List.length_range, List.length_append] at this
    omega

/-- The id given to a call is none of the conversation's, for every target. -/
theorem filled_new (c : Conversation) (idOk : String → Bool) (k j : Nat) (id n : String) (a : Json.Members)
    {id' n' : String} {a' : Json.Members}
    (h : fillId (idMap c idOk) k j (.toolCall id n a) = .toolCall id' n' a') : id' ∉ allIds c := by
  have free : taken (idMap c idOk) id' = false := by
    simp only [fillId, Common.toolCall.injEq] at h
    obtain ⟨h, -, -⟩ := h
    subst h
    split
    · exact fresh _ _ _
    · rename_i h; simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at h; exact h.2
  intro mem
  rw [← assignIds_keys idOk (allIds c) [] 0] at mem
  obtain ⟨e, he, h1⟩ := List.mem_map.mp mem
  have : taken (idMap c idOk) id' = true :=
    List.any_eq_true.mpr ⟨e, he, by simp [h1]⟩
  rw [free] at this
  cases this

/-- No tool call of an answer has an id the conversation has already, whichever provider answers and
whatever ids it gives. -/
theorem answer_ids {p : Profile} {c : Conversation} {u : Option String} {y : Reply} {t : Turn}
    {r : StopReason} {us : Usage} (h : finish p c u y = .ok (.turn t r us)) :
    ∀ x ∈ t.parts, ∀ id n a, x.common = .toolCall id n a → id ∉ allIds c := by
  cases y with
  | refused why code => cases h
  | turn t0 r0 us0 =>
    simp only [finish] at h
    split at h
    · cases h
    · cases h
      intro x hx id n a hc
      obtain ⟨jx, -, e⟩ := List.mem_filterMap.mp hx
      unfold finishPart at e
      split at e
      · cases e
      · cases e
        dsimp only at hc
        cases hj : jx.2.common with
        | toolCall i m b => rw [hj] at hc; exact filled_new _ _ _ _ i m b hc
        | _ => rw [hj] at hc; cases hc

/-- The same for the calls of a stream, as they are shown. -/
theorem streamed_ids (p : Profile) (c : Conversation) (j : Nat) (id : String) :
    Stream.clientId p c j id ∉ allIds c := by
  unfold Stream.clientId
  split
  · rename_i h; exact filled_new _ _ _ _ _ _ _ h
  · rename_i h; exact absurd rfl (h _ _ _)

end Critic.Transitions
