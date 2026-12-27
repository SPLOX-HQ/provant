import Impl.Edge.Send
import Edge.Request
/-
Edge.Send: what a target is sent of a client's request, proved of the functions that run
(Impl/Edge/Send.lean).
-/
namespace Edge.Send
open Spec Spec.Edge Impl.Edge
open Edge.Request (Distinct elems)

/-- The members no edit touches. -/
def fixed : List String := ["model", "messages", "input", "stream", "store", "tools", "provider", "max_tokens"]

/-- The client's own options and the operator's edits leave those members as they were. -/
theorem finish_fixed {a : Ask} {path path' : String} {ms : Members} {b : Json} (hd : Distinct ms)
    (h : a.finish path (object ms) = .request path' b) :
    path' = path ∧ ∃ out, b = object out ∧ Distinct out ∧ ∀ k ∈ fixed, Impl.Edge.get k out = Impl.Edge.get k ms := by
  unfold Ask.finish at h
  extract_lets own edits at h
  split at h
  · simp only [Sent.request.injEq] at h
    exact ⟨h.1.symm, ms, h.2.symm, hd, fun _ _ => rfl⟩
  · split at h
    · next out he =>
      simp only [Sent.request.injEq] at h
      rw [Edge.Request.members_object hd, Option.bind_some] at he
      exact ⟨h.1.symm, out, h.2.symm, Edge.Request.correct.distinct _ _ _ _ _ he hd,
        fun k hk => Edge.Request.correct.fixed _ _ _ _ _ he k hk⟩
    · simp [broken] at h

theorem distinct_onMember {k : String} {f : Json → Json} {ms : Members} (h : Distinct ms) :
    Distinct (onMember k f ms) := by
  simpa [Distinct, onMember, List.map_map, Function.comp_def] using h

theorem get_onMember (k k' : String) (f : Json → Json) : ∀ ms : Members,
    Impl.Edge.get k (onMember k' f ms) = if k = k' then (Impl.Edge.get k ms).map f else Impl.Edge.get k ms
  | [] => by simp [onMember]
  | (a, v) :: t => by
    have ih := get_onMember k k' f t
    have hc : onMember k' f ((a, v) :: t) = (a, if a = k' then f v else v) :: onMember k' f t := rfl
    rw [hc, Edge.Request.get_cons, Edge.Request.get_cons, ih]
    by_cases ha : a = k
    · subst ha
      by_cases hk : a = k' <;> simp [hk]
    · simp only [ha, ite_false]

/-- What a Responses target is sent of the client's own request: a distinct set of members, the model
the core names, and no provider the client named. -/
theorem passed_named {a : Ask} {read : String → Option Json} {native : Bool} {raw : Members}
    {opened : Option (List (Option String))} {path : String} {b : Json}
    (h : a.passed read native raw opened = .request path b) :
    ∃ out, b = object out ∧ Distinct out ∧ Impl.Edge.get "provider" out = none ∧ ∃ model, Impl.Edge.get "model" out = some (.str model) := by
  simp only [Ask.passed] at h
  split at h
  · simp at h
  · next r _ =>
    have pass := Edge.Request.correct.pass (getStr "model" ((members r.body).getD [])) raw
    have model := pass.2 "model"
    have provider := pass.2 "provider"
    simp only [ite_true] at model
    simp only [show ("provider" : String) ≠ "model" by decide, ite_false, ite_true] at provider
    split at h
    · split at h
      · simp at h
      · split at h
        · next ms hn =>
          have rest := Edge.Request.correct.rest _ _ _ _ _ hn
          obtain ⟨_, out, rfl, hd, hf⟩ := finish_fixed rest.1 h
          refine ⟨out, rfl, hd, ?_, getStr "model" ((members r.body).getD []), ?_⟩
          · rw [hf _ (by decide), rest.2.1 _ (by decide), Edge.Request.uniq_self pass.1, provider]
          · rw [hf _ (by decide), rest.2.1 _ (by decide), Edge.Request.uniq_self pass.1, model]
        · simp at h
    · split at h
      · simp at h
      · split at h
        · obtain ⟨_, out, rfl, hd, hf⟩ := finish_fixed (distinct_onMember pass.1) h
          refine ⟨out, rfl, hd, ?_, getStr "model" ((members r.body).getD []), ?_⟩
          · rw [hf _ (by decide), get_onMember, provider]; rfl
          · rw [hf _ (by decide), get_onMember, model]; rfl
        · obtain ⟨_, out, rfl, hd, hf⟩ := finish_fixed pass.1 h
          exact ⟨out, rfl, hd, by rw [hf _ (by decide), provider], getStr "model" ((members r.body).getD []), by rw [hf _ (by decide), model]⟩
  · simp [broken] at h

/-- A provider that keeps no state is sent a request that asks it to keep none, and no reasoning but
what it wrote itself: each such item is out of a seal the host opened. -/
theorem native_opened {a : Ask} {read : String → Option Json} {raw : Members} {opened : Option (List (Option String))}
    {path : String} {b : Json} (h : a.passed read true raw opened = .request path b) :
    ∃ out body, b = object out ∧ Impl.Edge.get "store" out = some (.bool false) ∧
      ∀ x ∈ elems "input" out, x.getStr "type" = some "reasoning" →
        ∃ s p y, (s, some p) ∈ (nativeSlots (a.call.view false).itemIds body).zip (opened.getD []) ∧
          Edge.Request.Original read s p y ∧ x = object y := by
  simp only [Ask.passed] at h
  split at h
  · simp at h
  · next r _ =>
    simp only [ite_true] at h
    split at h
    · simp at h
    · split at h
      · next ms hn =>
        have rest := Edge.Request.correct.rest _ _ _ _ _ hn
        obtain ⟨_, out, rfl, _, hf⟩ := finish_fixed rest.1 h
        refine ⟨out, passBody (getStr "model" ((members r.body).getD [])) raw, rfl, ?_, ?_⟩
        · rw [hf _ (by decide)]; exact (Edge.Request.correct.stateless _ _ _ _ _ hn).1
        · rw [Edge.Request.elems_congr (hf "input" (by decide))]
          exact Edge.Request.correct.reasoning _ _ _ _ _ hn
      · simp at h
  · simp [broken] at h

/-! ## The gateway's own state -/

theorem typeIs_object {t : String} {x : Json} {ms : Members} (hm : members x = some ms) :
    typeIs t (object (ms.filter (·.1 ≠ "id"))) = typeIs t x := by
  have hd : Distinct ms := by
    cases x <;> simp only [members, reduceCtorEq, Option.some.injEq] at hm
    subst hm
    exact Edge.Request.uniq_distinct _
  have hf : Distinct (ms.filter (·.1 ≠ "id")) := List.Nodup.sublist (List.Sublist.map _ List.filter_sublist) hd
  simp only [typeIs, Edge.Request.members_object hf, hm, Option.map_some, Option.getD_some, getStr]
  rw [Edge.Request.get_filter (by intro v; simp)]

theorem bare_blockless {xs : List Json} : ∀ x ∈ bare xs, isBlock x = false := by
  intro x hx
  simp only [bare, List.mem_map, List.mem_filter, Bool.not_eq_true'] at hx
  obtain ⟨y, ⟨_, hy⟩, rfl⟩ := hx
  split
  · next ms hm => simp only [isBlock, typeIs_object hm, hy, Bool.false_and]
  · simp only [isBlock, hy, Bool.false_and]

/-- A block of the gateway, the sealed state of a conversation, is never sent to a provider. -/
theorem carried_blockless (a : Ask) (read : String → Option Json) (xs : List Json) :
    ∀ x ∈ a.carried read xs, isBlock x = false := by
  have step : ∀ (s : Carry) (y : Json), (∀ x ∈ s.out, isBlock x = false) ∧ (∀ x ∈ s.answer, isBlock x = false) →
      (∀ x ∈ (a.carry read s y).out, isBlock x = false) ∧ ∀ x ∈ (a.carry read s y).answer, isBlock x = false := by
    intro s y ⟨ho, ha⟩
    simp only [Ask.carry]
    split
    · next he =>
      refine ⟨ho, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · simp only [endsAnswer, Bool.not_eq_true', Bool.or_eq_false_iff] at he
        exact he.1
      · exact ha x hx
    · split
      · next hb =>
        refine ⟨fun x hx => ?_, by simp⟩
        simp only [Array.mem_push, Array.mem_append, List.mem_toArray, List.mem_reverse] at hx
        rcases hx with (hx | hx) | rfl
        · exact ho x hx
        · exact ha x hx
        · simpa using hb
      · refine ⟨fun x hx => ?_, by simp⟩
        rcases Array.mem_append.mp hx with hx | hx
        · exact ho x hx
        · have both : ∀ b : Bool, ∀ x ∈ (if b then s.answer.reverse else bare s.answer.reverse), isBlock x = false := by
            intro b x hx
            cases b
            · exact bare_blockless x hx
            · exact ha x (List.mem_reverse.mp hx)
          exact both _ x (List.mem_toArray.mp hx)
  have all : ∀ (ys : List Json) (s : Carry), (∀ x ∈ s.out, isBlock x = false) ∧ (∀ x ∈ s.answer, isBlock x = false) →
      (∀ x ∈ (ys.foldl (a.carry read) s).out, isBlock x = false) ∧
        ∀ x ∈ (ys.foldl (a.carry read) s).answer, isBlock x = false := by
    intro ys
    induction ys with
    | nil => exact fun _ h => h
    | cons y t ih => exact fun s h => ih _ (step s y h)
  intro x hx
  have := all (gather read xs) {} (by simp)
  simp only [Ask.carried, List.mem_append, Array.mem_toList_iff, List.mem_reverse] at hx
  exact hx.elim (this.1 x) (this.2 x)

/-! ## The core's translation -/

/-- A chat request goes on as the core translated it, to the path the core names: only the options the
edits name are changed. -/
theorem translated_core {a : Ask} {request : Json} {path : String} {b : Json}
    (h : a.translated request = .request path b) :
    ∃ r, Impl.EndpointPolicy.attach a.pin (Impl.run (.chatRoutedH a.handle a.profile request)) = .request r ∧
      path = r.path ∧ (b = r.body ∨ ∃ ms out, members r.body = some ms ∧ b = object out ∧ Distinct out ∧
        ∀ k ∈ fixed, Impl.Edge.get k out = Impl.Edge.get k ms) := by
  simp only [Ask.translated] at h
  split at h
  · next r hr =>
    refine ⟨r, hr, ?_⟩
    unfold Ask.finish at h
    extract_lets own edits at h
    split at h
    · simp only [Sent.request.injEq] at h
      exact ⟨h.1.symm, .inl h.2.symm⟩
    · split at h
      · next out he =>
        simp only [Sent.request.injEq] at h
        obtain ⟨ms, hm, he⟩ := Option.bind_eq_some_iff.mp he
        have hd : Distinct ms := by
          cases hb : r.body <;> simp only [hb, members, reduceCtorEq, Option.some.injEq] at hm
          subst hm
          exact Edge.Request.uniq_distinct _
        exact ⟨h.1.symm, .inr ⟨ms, out, hm, h.2.symm, Edge.Request.correct.distinct _ _ _ _ _ he hd,
          fun k hk => Edge.Request.correct.fixed _ _ _ _ _ he k hk⟩⟩
      · simp [broken] at h
  · simp at h
  · simp [broken] at h

/-- A request the core cannot read as a chat request has a reason of an error status, and is read by
the router alone. -/
theorem read_view (read : String → Option Json) (raw : Members) :
    (readResponses read raw).portable = portable raw ∧
      ((readResponses read raw).view ≠ none → ∃ e, (readResponses read raw).chat = .error e) := by
  have view : ∀ (c : Except Impl.Edge.Reply Json) (v : Option Json) (f : Json → Json),
      (match c with | .ok _ => none | .error _ => v) ≠ none → ∃ e, c.map f = .error e := by
    intro c v f h
    cases c with
    | ok => simp at h
    | error e => exact ⟨e, rfl⟩
  exact ⟨rfl, view _ _ _⟩

/-! ## The way and the caller -/

/-- A deployment with native history is never sent a translation that would lose its reasoning, unless
the gateway keeps the conversation itself or the client speaks another protocol. -/
theorem way_native (kind : Kind) (d : Dialect) (p : Profile) (kept readable carried own : Bool) :
    wayOf kind d p kept readable carried own = .native ↔
      kind = .responses ∧ kept = false ∧ d = .responses ∧ own = true := by
  simp only [wayOf]
  split
  · next h => simp only [reduceCtorEq, false_iff]; rintro ⟨rfl, rfl, rfl, _⟩; simp at h
  · next h =>
    simp only [not_or, Bool.not_eq_true, Decidable.not_not] at h
    have hk : kind = .responses := by cases kind <;> simp_all
    split
    · next ho => simp [hk, h.2.1, h.2.2, ho]
    · next ho => split <;> simp [ho]

/-- The client's own request goes on only to a provider of the same protocol. -/
theorem way_pass {kind : Kind} {d : Dialect} {p : Profile} {kept readable carried own : Bool}
    (h : wayOf kind d p kept readable carried own ≠ .translate) : kind = .responses ∧ d = .responses ∧ kept = false := by
  simp only [wayOf] at h
  split at h
  · simp at h
  · next hn =>
    simp only [not_or, Bool.not_eq_true, Decidable.not_not] at hn
    exact ⟨by cases kind <;> simp_all, hn.2.2, hn.2.1⟩

theorem caller_free {ms : Members} (h : caller ms = none) :
    singleCandidate ms = true ∧ reservedField ms = false := by
  simp only [caller] at h
  split at h
  · simp at h
  · next hs =>
    split at h
    · simp at h
    · next hr => exact ⟨by simpa using hs, by simpa using hr⟩

/-- Of a request's options without a place in the chat form only two are remembered. -/
theorem hints_named (read : String → Option Json) (raw : Members) :
    ∀ m ∈ (readResponses read raw).hints, m.1 ∈ ["prompt_cache_retention", "prompt_cache_key"] ∧ m ∈ raw := by
  intro m hm
  simp only [readResponses, List.mem_filter, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hm
  exact ⟨hm.2.1, hm.1⟩

end Edge.Send
