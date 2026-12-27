import Impl.Edge.Policy
/-
Edge.Policy: what holds of every policy the gateway loads, whatever the operator wrote
(Impl/Edge/Policy.lean): a file that breaks it is refused.
-/
namespace Edge.Policy
open Spec Spec.Edge Impl.Edge

theorem meet_keeps (f g : Fields) (must : List String) (k : String) :
    (f.meet g).keeps must k = (f.keeps must k && g.keeps must k) := by
  obtain ⟨fa, fd⟩ := f
  obtain ⟨ga, gd⟩ := g
  rw [Bool.eq_iff_iff]
  cases fa <;> cases ga <;>
    simp only [Fields.keeps, Fields.meet, List.contains_eq_mem, List.mem_append, List.mem_filter, Bool.and_eq_true,
      Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] <;> grind

/-- What holds of a loaded policy. `external`: callers are authorized outside the gateway. -/
structure Sound (r : Redact) (external : Bool) (p : Policy) : Prop where
  /-- A hook writes none but the listed options: not the model, the messages, the tools, the stream. -/
  options : ∀ e ∈ p.request, e.key ∈ editable
  /-- A caller's identity comes from its authorization alone. -/
  identity : ∀ e ∈ p.request, (∃ s f, e.change = .identity s f) → external = true
  /-- An answer to a failure is an error, and holds no secret. -/
  errors : ∀ x ∈ p.errors, (400 ≤ x.status ∧ x.status ≤ 599) ∧ publicLiteral r x.body = true
  /-- An event of a stream shows no member a whole answer hides. -/
  narrower : ∀ must k, p.event.fields.keeps must k = true → p.response.fields.keeps must k = true
  /-- What is named by the gateway in an answer is so in a stream. -/
  names : (p.response.model = true → p.event.model = true) ∧ (p.response.id = true → p.event.id = true) ∧
    (p.response.itemIds = true → p.event.itemIds = true)
  /-- An external authorization's view holds whatever the hooks say. -/
  outside : external = true → p.response.model = true ∧
    ∀ must, ∀ k ∈ ["deployment", "provider", "system_fingerprint"], p.response.fields.keeps must k = false

/-- What holds of the hooks of one place of the file. -/
structure Part (r : Redact) (external : Bool) (p : Policy) : Prop where
  options : ∀ e ∈ p.request, e.key ∈ editable
  identity : ∀ e ∈ p.request, (∃ s f, e.change = .identity s f) → external = true
  errors : ∀ x ∈ p.errors, (400 ≤ x.status ∧ x.status ≤ 599) ∧ publicLiteral r x.body = true

theorem mapM_mem {α β : Type} {f : α → Read β} : ∀ {l : List α} {l' : List β}, l.mapM f = .ok l' →
    ∀ y ∈ l', ∃ x ∈ l, f x = .ok y
  | [], l', h, y, hy => by simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h; subst h; simp at hy
  | a :: t, l', h, y, hy => by
    simp only [List.mapM_cons, bind, Except.bind, pure, Except.pure] at h
    split at h
    · simp at h
    · next b hb =>
      split at h
      · simp at h
      · next bs hbs =>
        simp only [Except.ok.injEq] at h
        subst h
        rcases List.mem_cons.mp hy with rfl | hy
        · exact ⟨a, by simp, hb⟩
        · obtain ⟨x, hx, hf⟩ := mapM_mem hbs y hy
          exact ⟨x, by simp [hx], hf⟩

theorem bind_ok {α β : Type} {x : Read α} {f : α → Read β} {b : β} (h : (x >>= f) = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => simp [bind, Except.bind] at h
  | ok a => exact ⟨a, rfl, h⟩

theorem check_ok {b : Bool} {why : String} {u : Unit} (h : check b why = .ok u) : b = true := by
  simp only [check] at h
  split at h
  · assumption
  · simp at h

theorem need_ok {α : Type} {o : Option α} {why : String} {a : α} (h : need why o = .ok a) : o = some a := by
  cases o with
  | none => simp [need] at h
  | some b => simp only [need, Except.ok.injEq] at h; rw [h]

/-! ## The parts -/

theorem edit_sound {r : Redact} {external set : Bool} {key : String} {v : Json} {e : Edit}
    (h : editOf r external set key v = .ok e) :
    e.key ∈ editable ∧ ((∃ s f, e.change = .identity s f) → external = true) := by
  simp only [editOf] at h
  obtain ⟨_, h1, h⟩ := bind_ok h
  have hk : key ∈ editable := by simpa using check_ok h1
  split at h
  · obtain ⟨_, h2, h⟩ := bind_ok h
    have he : external = true := by
      have := check_ok h2
      simp only [Bool.and_eq_true] at this
      exact this.1.1.1
    obtain ⟨_, _, h⟩ := bind_ok h
    split at h <;>
      · obtain ⟨_, _, h⟩ := bind_ok h
        simp only [pure, Except.pure, Except.ok.injEq] at h
        subst h
        exact ⟨hk, fun _ => he⟩
  · obtain ⟨_, _, h⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    refine ⟨hk, fun ⟨s, f, hs⟩ => ?_⟩
    cases set <;> simp at hs

theorem edits_sound {r : Redact} {external : Bool} {j : Json} {es : List Edit} (h : editsOf r external j = .ok es) :
    ∀ e ∈ es, e.key ∈ editable ∧ ((∃ s f, e.change = .identity s f) → external = true) := by
  simp only [editsOf] at h
  obtain ⟨ms, _, h⟩ := bind_ok h
  obtain ⟨removed, _, h⟩ := bind_ok h
  obtain ⟨_, hr, h⟩ := bind_ok h
  obtain ⟨added, ha, h⟩ := bind_ok h
  obtain ⟨set, hs, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have written : ∀ {op : String} {b : Bool} {out : List Edit}, (match get op ms with
      | none => (Except.ok [] : Read (List Edit))
      | some x => do
        let vs ← need "on_request: empty or invalid operation" (members x)
        check (!vs.isEmpty) "on_request: empty or invalid operation"
        vs.mapM fun (m : String × Json) => editOf r external b m.1 m.2) = .ok out →
      ∀ e ∈ out, e.key ∈ editable ∧ ((∃ s f, e.change = .identity s f) → external = true) := by
    intro op b out h e he
    split at h
    · simp only [Except.ok.injEq] at h; subst h; simp at he
    · obtain ⟨_, _, h⟩ := bind_ok h
      obtain ⟨_, _, h⟩ := bind_ok h
      obtain ⟨m, _, hm⟩ := mapM_mem h e he
      exact edit_sound hm
  intro e he
  simp only [List.mem_append, List.mem_map] at he
  rcases he with (⟨k, hk, rfl⟩ | he) | he
  · have := List.all_eq_true.mp (check_ok hr) k hk
    simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at this
    exact ⟨this.1, fun ⟨s, f, hs⟩ => by simp at hs⟩
  · exact written ha e he
  · exact written hs e he

theorem code_error {x : Option Json} (h : codeStatus x ≠ 0) : 400 ≤ codeStatus x ∧ codeStatus x ≤ 599 := by
  simp only [codeStatus] at h ⊢
  split
  · split
    · next h' => simpa [errorStatus] using h'
    · next n hn he => simp [hn, he] at h
  · next hn => simp [hn] at h

theorem rule_sound {r : Redact} {j : Json} {x : Rule} (h : ruleOf r j = .ok x) :
    (400 ≤ x.status ∧ x.status ≤ 599) ∧ publicLiteral r x.body = true := by
  simp only [ruleOf] at h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  split at h <;>
    · obtain ⟨_, _, h⟩ := bind_ok h
      obtain ⟨_, _, h⟩ := bind_ok h
      obtain ⟨_, _, h⟩ := bind_ok h
      obtain ⟨_, hc, h⟩ := bind_ok h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      have hc := check_ok hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact ⟨code_error hc.1.1, hc.2⟩

theorem hooks_part {r : Redact} {external : Bool} {j : Json} {p : Policy} (h : hooksOf r external j = .ok p) :
    Part r external p := by
  simp only [hooksOf] at h
  obtain ⟨ms, _, h⟩ := bind_ok h
  obtain ⟨es, he, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨xs, hx, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have he : ∀ e ∈ es, e.key ∈ editable ∧ ((∃ s f, e.change = .identity s f) → external = true) := by
    simp only [hook] at he
    split at he
    · simp only [Except.ok.injEq] at he; subst he; simp
    · exact edits_sound he
  refine ⟨fun e h => (he e h).1, fun e h => (he e h).2, fun x h => ?_⟩
  simp only [hook] at hx
  split at hx
  · simp only [Except.ok.injEq] at hx; subst hx; simp at h
  · obtain ⟨_, _, hx⟩ := bind_ok hx
    obtain ⟨_, _, hx⟩ := bind_ok hx
    obtain ⟨m, _, hm⟩ := mapM_mem hx x h
    exact rule_sound hm

/-! ## The whole -/

theorem within_part {r : Redact} {external : Bool} {base own : Policy} (h : Part r external base)
    (h' : Part r external own) : Part r external (base.within own) where
  options e he := (List.mem_append.mp he).elim (h.options e) (h'.options e)
  identity e he := (List.mem_append.mp he).elim (h.identity e) (h'.identity e)
  errors x hx := (List.mem_append.mp hx).elim (h'.errors x) (h.errors x)

theorem ready_sound {r : Redact} {external : Bool} {p : Policy} (h : Part r external p) :
    Sound r external (p.ready external) where
  options := h.options
  identity := h.identity
  errors := h.errors
  narrower must k hk := by
    simp only [Policy.ready, View.meet, meet_keeps, Bool.and_eq_true] at hk ⊢
    exact hk.1
  names := by
    simp only [Policy.ready, View.meet, Bool.or_eq_true]
    exact ⟨.inl, .inl, .inl⟩
  outside he := by
    subst he
    simp only [Policy.ready, ite_true, View.meet, Impl.Edge.outside, Bool.true_or, true_and, meet_keeps]
    intro must k hk
    simp only [Fields.keeps, List.contains_eq_mem, hk, decide_true, Bool.not_true, Bool.false_and]

/-- Every route has a policy, and it is sound: a file for which this would not hold does not load. -/
theorem policies_sound {r : Redact} {external : Bool} {routes : List String} {hooks : Json}
    {ps : List (String × Policy)} (h : policies r external routes hooks = .ok ps) :
    ps.map (·.1) = routes ∧ ∀ x ∈ ps, Sound r external x.2 := by
  have part : ∀ {j : Json} {f : String → String} {p : Policy}, (hooksOf r external j).mapError f = .ok p →
      Part r external p := by
    intro j f p h
    cases hh : hooksOf r external j with
    | error e => simp [hh, Except.mapError] at h
    | ok q => simp only [hh, Except.mapError, Except.ok.injEq] at h; exact h ▸ hooks_part hh
  have found : ∀ {own : List (String × Policy)} {name : String} {q : Policy}, own.lookup name = some q →
      ∃ n, (n, q) ∈ own := by
    intro own name q hl
    induction own with
    | nil => simp at hl
    | cons a t ih =>
      obtain ⟨n, p⟩ := a
      simp only [List.lookup_cons] at hl
      split at hl
      · simp only [Option.some.injEq] at hl; exact ⟨n, by simp [hl]⟩
      · obtain ⟨m, hm⟩ := ih hl; exact ⟨m, List.mem_cons_of_mem _ hm⟩
  simp only [policies] at h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨ms, _, h⟩ := bind_ok h
  split at h <;>
    · obtain ⟨own, _, h⟩ := bind_ok h
      obtain ⟨_, _, h⟩ := bind_ok h
      obtain ⟨base, hb, h⟩ := bind_ok h
      obtain ⟨own', ho, h⟩ := bind_ok h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      refine ⟨by simp [List.map_map, Function.comp_def], fun x hx => ?_⟩
      obtain ⟨name, _, rfl⟩ := List.mem_map.mp hx
      refine ready_sound ?_
      cases hl : own'.lookup name with
      | none => exact part hb
      | some q =>
        refine within_part (part hb) ?_
        obtain ⟨n, hm⟩ := found hl
        obtain ⟨m, _, hf⟩ := mapM_mem ho _ hm
        obtain ⟨p', hp, hf⟩ := bind_ok hf
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hf
        exact hf.2 ▸ part hp

/-- A route's own hooks can only hide more than the file's, and its rules are asked first. -/
theorem route_narrows (base own : Policy) (external : Bool) :
    (∀ must k, ((base.within own).ready external).response.fields.keeps must k = true →
      (base.ready external).response.fields.keeps must k = true) ∧
    ((base.within own).ready external).errors = own.errors ++ base.errors := by
  refine ⟨fun must k h => ?_, rfl⟩
  cases external <;> simp only [Policy.ready, Policy.within, View.meet, meet_keeps, Bool.and_eq_true, ite_true,
    Bool.false_eq_true, ite_false] at h ⊢
  · exact h.1
  · exact ⟨h.1, h.2.1⟩

end Edge.Policy
