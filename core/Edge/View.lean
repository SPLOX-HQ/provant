import Impl.Edge.View
/-
Edge.View: what a view shows of a provider's answer, proved of the functions that run
(Impl/Edge/View.lean).
-/
namespace Edge.View
open Spec Spec.Edge Impl.Edge

theorem each_mem {f : String → Json → Option Doc} : ∀ {ms : Members} {ds : List (String × Doc)},
    each f ms = some ds → ∀ {k d}, (k, d) ∈ ds → ∃ x, (k, x) ∈ ms ∧ f k x = some d
  | [], ds, h, k, d, hd => by simp [each] at h; subst h; simp at hd
  | (a, x) :: t, ds, h, k, d, hd => by
    simp only [each, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨y, hy, r, hr, rfl⟩ := h
    simp only [List.mem_cons, Prod.mk.injEq] at hd
    rcases hd with ⟨rfl, rfl⟩ | hd
    · exact ⟨x, by simp, hy⟩
    · obtain ⟨z, hz, hf⟩ := each_mem hr hd
      exact ⟨z, by simp [hz], hf⟩

theorem shown_mem {f : Fields} {must : List String} {ms : Members} {k : String} {x : Json}
    (h : (k, x) ∈ shown f must ms) : f.keeps must k = true ∧ (k, x) ∈ ms := by
  simp only [shown, List.mem_filter] at h
  exact ⟨h.2, h.1⟩

theorem not_denied {f : Fields} {must : List String} {k : String} (h : f.keeps must k = true) : k ∉ f.deny := by
  simp only [Fields.keeps, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
  exact h.1

/-- What the members of a shown object are: each is one the view keeps, of a member the provider
wrote. -/
structure Shows (c : Call) (v : View) (ids : List String) (must : List String) (ms : Members)
    (ds : List (String × Doc)) : Prop where
  kept : ∀ {k d}, (k, d) ∈ ds → v.fields.keeps must k = true
  made : ∀ {k d}, (k, d) ∈ ds → ∃ x, (k, x) ∈ ms ∧ stated c v ids k x = some d

theorem envelope_shows {c : Call} {v : View} {ids must : List String} {ms : Members} {ds : List (String × Doc)}
    (h : envelope c v ids must ms = some ds) : Shows c v ids must ms ds where
  kept hd := by obtain ⟨x, hx, _⟩ := each_mem h hd; exact (shown_mem hx).1
  made hd := by obtain ⟨x, hx, hf⟩ := each_mem h hd; exact ⟨x, (shown_mem hx).2, hf⟩

/-- An answer or an event, shown: no member the view hides, and what the nested `response` shows is
under the same view. -/
theorem frame_shows {c : Call} {v : View} {ids : List String} {ev : Bool} {ms : Members} {d : Doc}
    (h : frame c v ids ev ms = some d) :
    ∃ ds, d = .obj ds ∧ ∀ {k y}, (k, y) ∈ ds →
      v.fields.keeps (if ev then eventKeys else frameKeys) k = true ∧
      ∃ x, (k, x) ∈ ms ∧
        ((k ≠ "response" ∧ (if ev then member else stated) c v (approvals ms ++ ids) k x = some y) ∨
         (k = "response" ∧ ∃ r rs, members x = some r ∧ y = .obj rs ∧
            Shows c v (approvals ms ++ ids) frameKeys r rs) ∨
         (k = "response" ∧ x = .null ∧ y = .json .null)) := by
  simp only [frame, Option.map_eq_some_iff] at h
  obtain ⟨ds, h, rfl⟩ := h
  refine ⟨ds, rfl, fun {k y} hd => ?_⟩
  obtain ⟨x, hx, hf⟩ := each_mem h hd
  refine ⟨(shown_mem hx).1, x, (shown_mem hx).2, ?_⟩
  by_cases hk : k = "response"
  · simp only [hk, ite_true] at hf
    split at hf
    · next r hr =>
      simp only [Option.map_eq_some_iff] at hf
      obtain ⟨rs, he, rfl⟩ := hf
      exact .inr (.inl ⟨hk, r, rs, hr, rfl, envelope_shows he⟩)
    · split at hf
      · next hn => simp only [Option.some.injEq] at hf; exact .inr (.inr ⟨hk, hn, hf.symm⟩)
      · simp at hf
  · refine .inl ⟨hk, ?_⟩
    simp only [hk, ite_false] at hf
    cases ev
    · simpa using hf
    · simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hf
      split at hf
      · simpa using hf
      · simp at hf

/-! ## Names -/

theorem member_model (c : Call) (v : View) (ids : List String) (x : Json) (h : v.model = true) :
    member c v ids "model" x = some (.json (.str c.route)) := by simp [member, h]

theorem member_id (c : Call) (v : View) (ids : List String) (x : Json) (h : v.id = true) :
    member c v ids "id" x = some (.json (.str c.id)) ∧ member c v ids "response_id" x = some (.json (.str c.id)) := by
  simp [member, h]

/-- The members a client reads as its content, and those that tie a tool's call to its result. -/
def untouched : List String :=
  ["type", "delta", "text", "arguments", "call_id", "name", "input", "refusal", "output_index", "content_index",
   "sequence_number", "annotation", "logprobs"]

theorem member_untouched (c : Call) (v : View) (ids : List String) (x : Json) (k : String) (h : k ∈ untouched) :
    member c v ids k x = some (.json x) := by
  simp only [untouched, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp [member, foreign, holders, factKeys]

/-- What is shown of an event has the kinds of value the protocol gives them: its type is a word, and
where there is a number or a text of the model's nothing else is shown. -/
theorem frame_fits {c : Call} {v : View} {ids : List String} {ms : Members} {ds : List (String × Doc)}
    (h : frame c v ids true ms = some (.obj ds)) {k : String} {y : Doc} (hk : k ∈ "type" :: numbers ++ textKeys)
    (hd : (k, y) ∈ ds) : ∃ x, (k, x) ∈ ms ∧ y = .json x ∧ fits k x = true := by
  simp only [frame, Option.map_eq_some_iff, Doc.obj.injEq] at h
  obtain ⟨ds', h, rfl⟩ := h
  obtain ⟨x, hx, hf⟩ := each_mem h hd
  refine ⟨x, (shown_mem hx).2, ?_⟩
  have hr : k ≠ "response" := by rintro rfl; simp [numbers, textKeys] at hk
  simp only [hr, ite_false, Bool.not_true, Bool.false_eq_true] at hf
  split at hf
  · next hi =>
    refine ⟨?_, hi⟩
    simp only [numbers, textKeys, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;>
      simp [member, foreign, holders, factKeys] at hf <;> exact hf.symm
  · simp at hf

/-! ## Output items -/

/-- An item's member is one its view keeps. -/
theorem item_kept {c : Call} {v : View} {x : Json} {ms : Members} {ds : List (String × Doc)}
    (hm : members x = some ms) (ht : getStr "type" ms ≠ "reasoning") (h : item c v x = some (.obj ds)) {k d}
    (hd : (k, d) ∈ ds) :
    v.items.keeps mcpKeys k = true ∧ ∃ y, (k, y) ∈ ms ∧ itemMember c v (getStr "type" ms) k y = some d := by
  simp only [item, hm, ht, ite_false] at h
  split at h
  · simp at h
  split at h
  · simp at h
  · simp only [Option.map_eq_some_iff, Doc.obj.injEq] at h
    obtain ⟨ds', h, rfl⟩ := h
    obtain ⟨y, hy, hf⟩ := each_mem h hd
    refine ⟨?_, y, (shown_mem hy).2, hf⟩
    have := (shown_mem hy).1
    split at this
    · exact this
    · simp only [Fields.keeps, Bool.and_eq_true] at this ⊢
      refine ⟨this.1, ?_⟩
      cases ha : v.items.allow with
      | none => rfl
      | some a =>
        simp only [ha, mcpKeys, List.contains_eq_mem, List.mem_append, Bool.or_eq_true, decide_eq_true_eq] at this ⊢
        rcases this.2 with h | h
        · exact .inl (.inl h)
        · exact .inr h

/-- With item ids of the gateway's own, a client never reads the provider's. -/
theorem item_id {c : Call} {v : View} {type : String} {x : Json} {d : Doc} (hv : v.itemIds = true)
    (h : itemMember c v type "id" x = some d) :
    d = .json (.str (alias c.request (x.str?.getD ""))) ∨
      d = .seal .handle approvalHead approvalHead (x.str?.getD "") := by
  simp only [itemMember, hv, ite_true, Bool.not_true, Bool.false_eq_true, ite_false] at h
  split at h
  · split at h
    · simp only [handle] at h
      split at h
      · simp at h
      · simp only [Option.some.injEq] at h; exact .inr h.symm
    · simp at h
  · simp only [Option.some.injEq] at h; exact .inl h.symm

/-- A tool's call id, name, arguments and output are never changed. -/
theorem item_untouched (c : Call) (v : View) (type : String) (x : Json) (k : String)
    (h : k ∈ ["name", "arguments", "call_id", "output", "input"]) :
    itemMember c v type k x = some (.json x) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h <;> subst h <;> simp [itemMember, itemValue, partsKeys, factKeys]

/-! ## Sealed state -/

theorem reasoning_sealed {c : Call} {v : View} {ms : Members} {ds : List (String × Doc)}
    (h : reasoning c v ms = .obj ds) {d : Doc} (hd : ("encrypted_content", d) ∈ ds) :
    ∃ aad plain, d = .seal .native nativeHead aad plain := by
  have clear : ("encrypted_content", d) ∉ (((shown v.items itemKeys ms).filter fun m => m.1 ≠ "encrypted_content").map
      fun m => (m.1, reasoningMember c v m.1 m.2)).map fun m => (m.1, Doc.json m.2) := by
    intro hm
    simp only [List.map_map, List.mem_map, Function.comp_apply, Prod.mk.injEq, List.mem_filter] at hm
    obtain ⟨m, ⟨_, hm⟩, h1, _⟩ := hm
    simp [h1] at hm
  simp only [reasoning] at h
  split at h
  · simp only [Doc.obj.injEq] at h
    subst h
    exact absurd hd clear
  · simp only [Doc.obj.injEq] at h
    subst h
    rcases List.mem_append.mp hd with hd | hd
    · exact absurd hd clear
    · simp only [List.mem_singleton, Prod.mk.injEq, true_and] at hd
      exact ⟨_, _, hd⟩

/-- The reasoning of a provider that keeps no state is read by its client only sealed. -/
theorem native_sealed {c : Call} {v : View} {x : Json} {ms : Members} {ds : List (String × Doc)}
    (hn : c.native = true) (hm : members x = some ms) (ht : getStr "type" ms = "reasoning")
    (h : item c v x = some (.obj ds)) {d : Doc} (hd : ("encrypted_content", d) ∈ ds) :
    ∃ aad plain, d = .seal .native nativeHead aad plain := by
  simp only [item, hm, ht, hn, ite_true] at h
  split at h
  · simp at h
  · exact reasoning_sealed (Option.some.inj h) hd

/-! ## Inside: items, parts and what stands beside them

Whatever the provider wrote in their place. -/

/-- A value that says nothing in the provider's words: null, a number, a truth value or a word of the
protocol. -/
def Fact (r : Redact) (y : Json) : Prop :=
  y = .null ∨ (∃ m e, y = .num m e) ∨ (∃ b, y = .bool b) ∨ ∃ s, y = .str s ∧ isWord r s = true

/-- Such a value, or an object of them. -/
def Facts (r : Redact) (y : Json) : Prop :=
  Fact r y ∨ ∃ ms, y = object ms ∧ ∀ m ∈ ms, isWord r m.1 = true ∧ Fact r m.2

/-- A part as a client reads it: no member the view hides, a word as its type, a text where it has one. -/
def PartKept (r : Redact) (v : View) (y : Json) : Prop :=
  ∃ ms, y = object ms ∧ ∀ m ∈ ms, v.parts.keeps partKeys m.1 = true ∧
    (m.1 = "type" → Fact r m.2) ∧ (m.1 ∈ textKeys → textual m.2 = true)

/-- The parts of an item: nothing, a text, or such parts. -/
def PartsKept (r : Redact) (v : View) (y : Json) : Prop :=
  y = .null ∨ (∃ s, y = .str s) ∨ ∃ ps, y = array ps ∧ ∀ p ∈ ps, PartKept r v p

/-- In the place of an id: a text, nothing, or a sealed handle. -/
def IdKept (d : Doc) : Prop := (∃ z, d = .json z ∧ textual z = true) ∨ ∃ raw, handle raw = some d

/-- An output item as a client reads it: an object without a member the view hides. -/
def ItemKept (r : Redact) (v : View) (d : Doc) : Prop :=
  ∃ ds, d = .obj ds ∧ ∀ k y, (k, y) ∈ ds → v.items.keeps (mcpKeys ++ ownKeys) k = true ∧
    (k ∈ partsKeys → ∃ z, y = .json z ∧ PartsKept r v z) ∧
    (k ∈ "type" :: factKeys → ∃ z, y = .json z ∧ Fact r z) ∧
    (k ∈ ["name", "arguments", "call_id", "server_label"] → ∃ z, y = .json z ∧ textual z = true) ∧ (k = "id" → IdKept y)

theorem line_textual (x : Json) : textual (line x) = true := by
  simp only [line]
  split
  · assumption
  · rfl

theorem fact_is (r : Redact) (x : Json) : Fact r (fact r x) := by
  cases x with
  | str s =>
    simp only [fact]
    split
    · next h => exact .inr (.inr (.inr ⟨s, rfl, h⟩))
    · exact .inl rfl
  | num m e => exact .inr (.inl ⟨m, e, rfl⟩)
  | bool b => exact .inr (.inr (.inl ⟨b, rfl⟩))
  | _ => exact .inl rfl

theorem tally_is (r : Redact) (x : Json) : Facts r (tally r x) := by
  simp only [tally]
  split
  · refine .inr ⟨_, rfl, fun m hm => ?_⟩
    simp only [List.mem_map, List.mem_filter] at hm
    obtain ⟨n, ⟨_, hw⟩, rfl⟩ := hm
    exact ⟨hw, fact_is r n.2⟩
  · exact .inl (fact_is r x)

theorem keeps_more {f : Fields} {a b : List String} {k : String} (hs : ∀ x ∈ a, x ∈ b) (h : f.keeps a k = true) :
    f.keeps b k = true := by
  simp only [Fields.keeps, Bool.and_eq_true] at h ⊢
  refine ⟨h.1, ?_⟩
  cases ha : f.allow with
  | none => rfl
  | some l =>
    simp only [ha, List.contains_eq_mem, Bool.or_eq_true, decide_eq_true_eq] at h ⊢
    exact h.2.imp_left (hs k)

theorem part_kept {r : Redact} {v : View} {x : Json} (h : isPart x = true) : PartKept r v (part r v x) := by
  simp only [isPart] at h
  split at h
  · next ms hm =>
    simp only [part, hm]
    refine ⟨_, rfl, fun m hx => ?_⟩
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hx
    have hs := shown_mem (k := n.1) (x := n.2) hn
    refine ⟨hs.1, fun ht => ?_, fun ht => ?_⟩
    · simp only [show n.1 = "type" from ht, ite_true]
      exact fact_is r n.2
    · have hf := List.all_eq_true.mp h _ hs.2
      have hne : n.1 ≠ "type" := by rintro e; simp [e, textKeys] at ht
      simp only [List.contains_eq_mem, show n.1 ∈ textKeys from ht, decide_true, Bool.not_true, Bool.false_or] at hf
      simpa only [hne, ite_false] using hf
  · simp at h

theorem parts_kept {r : Redact} {v : View} {x : Json} (h : areParts x = true) : PartsKept r v (parts r v x) := by
  cases x with
  | null => exact .inl rfl
  | str s => exact .inr (.inl ⟨s, rfl⟩)
  | arr is =>
    refine .inr (.inr ⟨_, rfl, fun p hp => ?_⟩)
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hp
    simp only [areParts, List.all_eq_true] at h
    exact part_kept (h y hy)
  | _ => simp [areParts, textual] at h

theorem value_kept {r : Redact} {v : View} {k : String} {x : Json} (h : itemFits k x = true) :
    (k ∈ partsKeys → PartsKept r v (itemValue r v k x)) ∧ (k ∈ "type" :: factKeys → Fact r (itemValue r v k x)) ∧
    (k ∈ ["name", "arguments", "call_id", "server_label"] → textual (itemValue r v k x) = true) := by
  refine ⟨fun hk => ?_, fun hk => ?_, fun hk => ?_⟩
  · simp only [itemFits, List.contains_eq_mem, hk, decide_true, ite_true] at h
    simp only [itemValue, List.contains_eq_mem, hk, decide_true, ite_true]
    exact parts_kept h
  · have hp : k ∉ partsKeys := by
      intro hp
      simp only [partsKeys, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> simp [factKeys] at hk
    have hf : k = "type" ∨ factKeys.contains k = true := by simpa [List.contains_eq_mem] using hk
    simp only [itemValue, List.contains_eq_mem, hp, decide_false, Bool.false_eq_true, ite_false] at hf ⊢
    simp only [hf, ite_true]
    exact fact_is r x
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> simpa [itemFits, itemValue, partsKeys, factKeys, textKeys] using h

theorem get_mem {k : String} {x : Json} : ∀ {ms : Members}, get k ms = some x → (k, x) ∈ ms
  | (a, v) :: t, h => by
    simp only [Impl.Edge.get] at h
    split at h
    · next ha => simp_all
    · exact List.mem_cons_of_mem _ (get_mem h)

/-- The members an item's value is read of as `itemValue` reads it. -/
theorem not_named {k : String} (h : k ∈ partsKeys ∨ k ∈ "type" :: factKeys ∨
    k ∈ ["name", "arguments", "call_id", "server_label"]) :
    k ≠ "id" ∧ k ≠ "approval_request_id" ∧ k ≠ "provant" ∧ k ≠ "encrypted_content" := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> simp [partsKeys, factKeys] at h

/-- What an item shows of a member, when it is the value `itemValue` gives. -/
theorem kept_of {r : Redact} {v : View} {k : String} {x : Json} {y : Doc} (hk : v.items.keeps (mcpKeys ++ ownKeys) k = true)
    (h : itemFits k x = true)
    (hy : k ≠ "id" ∧ k ≠ "approval_request_id" ∧ k ≠ "provant" ∧ k ≠ "encrypted_content" →
      y = .json (itemValue r v k x)) (hi : k = "id" → IdKept y) :
    v.items.keeps (mcpKeys ++ ownKeys) k = true ∧ (k ∈ partsKeys → ∃ z, y = .json z ∧ PartsKept r v z) ∧
    (k ∈ "type" :: factKeys → ∃ z, y = .json z ∧ Fact r z) ∧
    (k ∈ ["name", "arguments", "call_id", "server_label"] → ∃ z, y = .json z ∧ textual z = true) ∧ (k = "id" → IdKept y) :=
  ⟨hk, fun hm => ⟨_, hy (not_named (.inl hm)), (value_kept h).1 hm⟩,
    fun hm => ⟨_, hy (not_named (.inr (.inl hm))), (value_kept h).2.1 hm⟩,
    fun hm => ⟨_, hy (not_named (.inr (.inr hm))), (value_kept h).2.2 hm⟩, hi⟩

theorem reasoning_kept {c : Call} {v : View} {ms : Members}
    (hp : ms.all (fun m => itemFits m.1 m.2) = true) : ItemKept c.redact v (reasoning c v ms) := by
  have own : ∀ x ∈ itemKeys, x ∈ mcpKeys ++ ownKeys :=
    fun _ h => List.mem_append_left _ (List.mem_append_left _ h)
  have clear : ∀ k y, (k, y) ∈ (((shown v.items itemKeys ms).filter fun m => m.1 ≠ "encrypted_content").map
      fun m => (m.1, reasoningMember c v m.1 m.2)).map (fun m => (m.1, Doc.json m.2)) →
      v.items.keeps (mcpKeys ++ ownKeys) k = true ∧ (k ∈ partsKeys → ∃ z, y = .json z ∧ PartsKept c.redact v z) ∧
      (k ∈ "type" :: factKeys → ∃ z, y = .json z ∧ Fact c.redact z) ∧
      (k ∈ ["name", "arguments", "call_id", "server_label"] → ∃ z, y = .json z ∧ textual z = true) ∧
      (k = "id" → IdKept y) := by
    intro k y hm
    simp only [List.map_map, List.mem_map, Function.comp_apply, Prod.mk.injEq, List.mem_filter] at hm
    obtain ⟨m, ⟨hm, _⟩, rfl, rfl⟩ := hm
    have hs := shown_mem (k := m.1) (x := m.2) hm
    exact kept_of (keeps_more own hs.1) (List.all_eq_true.mp hp _ hs.2) (fun hn => by simp [reasoningMember, hn.1])
      fun hi => .inl ⟨_, rfl, by simp only [reasoningMember, hi, ite_true]; split <;> first | rfl | exact line_textual _⟩
  simp only [reasoning]
  split
  · exact ⟨_, rfl, clear⟩
  · next hn =>
    refine ⟨_, rfl, fun k y hd => ?_⟩
    rcases List.mem_append.mp hd with hd | hd
    · exact clear k y hd
    · simp only [List.mem_singleton, Prod.mk.injEq] at hd
      obtain ⟨rfl, rfl⟩ := hd
      refine ⟨?_, fun hk => by simp [partsKeys] at hk, fun hk => by simp [factKeys] at hk, fun hk => by simp at hk,
        fun hk => by simp at hk⟩
      cases hg : get "encrypted_content" (shown v.items itemKeys ms) with
      | none => simp [getStr, hg] at hn
      | some x => exact keeps_more own (shown_mem (get_mem hg)).1

/-- Every item is shown so, of a known type or not, sealed or not. -/
theorem item_shown {c : Call} {v : View} {x : Json} {d : Doc} (h : item c v x = some d) : ItemKept c.redact v d := by
  simp only [item] at h
  split at h
  · simp at h
  · next ms hm =>
    split at h
    · simp at h
    · next hp =>
      have hp : ms.all (fun m => itemFits m.1 m.2) = true := by simpa using hp
      split at h
      · split at h
        · exact Option.some.inj h ▸ reasoning_kept hp
        · refine ⟨_, (Option.some.inj h).symm, fun k y hd => ?_⟩
          obtain ⟨m, hx, he⟩ := List.mem_map.mp hd
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
          have hs := shown_mem (k := m.1) (x := m.2) hx
          exact kept_of (keeps_more (fun _ h => List.mem_append_right _ h) hs.1) (List.all_eq_true.mp hp _ hs.2)
            (fun hn => by simp [ownMember, hn.1, hn.2.2.1, hn.2.2.2])
            fun hi => .inl ⟨_, by simp only [ownMember, hi]; rfl, line_textual m.2⟩
      · split at h
        · simp at h
        · simp only [Option.map_eq_some_iff] at h
          obtain ⟨ds, h, rfl⟩ := h
          refine ⟨ds, rfl, fun k y hd => ?_⟩
          obtain ⟨z, hz, hf⟩ := each_mem h hd
          have hs := shown_mem hz
          refine kept_of ?_ (List.all_eq_true.mp hp _ hs.2) (fun hn => ?_) fun hi => ?_
          · have hs := hs.1
            split at hs
            · exact keeps_more (fun _ h => List.mem_append_left _ h) hs
            · exact keeps_more (fun _ h => List.mem_append_left _ (List.mem_append_left _ h)) hs
          · simpa [itemMember, hn.1, hn.2.1, hn.2.2.1] using hf.symm
          · subst hi
            simp only [itemMember, ite_true] at hf
            split at hf
            · exact .inl ⟨_, (Option.some.inj hf).symm, line_textual z⟩
            · split at hf
              · split at hf
                · exact .inr ⟨_, hf⟩
                · simp at hf
              · exact .inl ⟨_, (Option.some.inj hf).symm, rfl⟩

theorem allItems_shown {c : Call} {v : View} : ∀ {xs : List Json} {ds : List Doc}, allItems c v xs = some ds →
    ∀ d ∈ ds, ItemKept c.redact v d
  | [], ds, h, d, hd => by simp only [allItems, Option.some.injEq] at h; subst h; simp at hd
  | x :: t, ds, h, d, hd => by
    simp only [allItems, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨y, hy, r, hr, rfl⟩ := h
    rcases List.mem_cons.mp hd with rfl | hd
    · exact item_shown hy
    · exact allItems_shown hr d hd

/-- What a client reads in the places an answer or an event has for its items, a part, its choices, its
usage, its own state, its ids and model, and what it repeats of the request. -/
structure Inside (c : Call) (v : View) (ids : List String) : Prop where
  output : ∀ x d, member c v ids "output" x = some d →
    d = .json .null ∨ ∃ ds, d = .arr ds ∧ ∀ i ∈ ds, ItemKept c.redact v i
  item : ∀ x d, member c v ids "item" x = some d → d = .json .null ∨ ItemKept c.redact v d
  part : ∀ x d, member c v ids "part" x = some d → d = .json .null ∨ ∃ y, d = .json y ∧ PartKept c.redact v y
  choices : ∀ x d, member c v ids "choices" x = some d →
    d = .json .null ∨ ∃ xs : List Json, (∀ i ∈ xs, isObject i = true) ∧ d = .arr (xs.map (choice c))
  usage : ∀ x d, member c v ids "usage" x = some d → d = .json .null ∨ ∃ ms, d = .json (object ms) ∧
    ∀ m ∈ ms, v.usage.keeps [] m.1 = true ∧ isWord c.redact m.1 = true ∧ Facts c.redact m.2
  why : ∀ x d, member c v ids "incomplete_details" x = some d → ∃ y, d = .json y ∧ Facts c.redact y
  facts : ∀ k ∈ factKeys, ∀ x d, member c v ids k x = some d → ∃ y, d = .json y ∧ Fact c.redact y
  own : ∀ k ∈ ["model", "id", "response_id", "item_id"], ∀ x d, member c v ids k x = some d → IdKept d
  /-- An answer of Responses has no list of another protocol. -/
  other : c.kind = .responses → ∀ k ∈ ["choices", "data"], ∀ x, member c v ids k x = some (.json .null)
  /-- What it repeats of the request does not depend on the provider, in the answer or in an event beside it. -/
  echo : ∀ k ∈ echoKeys, ∀ x y, stated c v ids k x = stated c v ids k y
  aside : ∀ k ∈ ["tools", "tool_choice"], ∀ x y, member c v ids k x = member c v ids k y

theorem inside (c : Call) (v : View) (ids : List String) : Inside c v ids where
  output x d h := by
    simp only [member, foreign, holders] at h
    cases x with
    | null => simp [factKeys] at h; exact .inl h.symm
    | arr is =>
      simp [factKeys, Option.map_eq_some_iff] at h
      obtain ⟨ds, h, rfl⟩ := h
      exact .inr ⟨ds, rfl, allItems_shown h⟩
    | _ => simp [factKeys] at h
  item x d h := by
    by_cases hx : x = .null
    · subst hx; simp [member, foreign, holders, factKeys] at h; exact .inl h.symm
    · simp [member, foreign, holders, factKeys, hx] at h; exact .inr (item_shown h)
  part x d h := by
    by_cases hx : x = .null
    · subst hx; simp [member, foreign, holders, factKeys] at h; exact .inl h.symm
    · simp [member, foreign, holders, factKeys, hx] at h; exact .inr ⟨_, h.2.symm, part_kept h.1⟩
  choices x d h := by
    cases hc : c.kind with
    | responses => simp [member, foreign, factKeys, hc] at h; exact .inl h.symm
    | chat =>
      simp only [member, foreign, holders] at h
      cases x with
      | null => simp [factKeys, hc] at h; exact .inl h.symm
      | arr is => simp [factKeys, hc] at h; exact .inr ⟨_, h.1, h.2.symm⟩
      | _ => simp [factKeys, hc] at h
  usage x d h := by
    simp [member] at h
    subst h
    simp only [figures]
    split
    · refine .inr ⟨_, rfl, fun m hm => ?_⟩
      simp only [List.mem_map, List.mem_filter] at hm
      obtain ⟨n, ⟨hn, hw⟩, rfl⟩ := hm
      exact ⟨(shown_mem (k := n.1) (x := n.2) hn).1, hw, tally_is _ n.2⟩
    · exact .inl rfl
  why x d h := by
    simp [member] at h
    exact ⟨_, h.symm, tally_is _ x⟩
  facts k hk x d h := by
    have hn : k ≠ "model" ∧ k ≠ "id" ∧ k ≠ "response_id" ∧ k ≠ "usage" ∧ k ≠ "incomplete_details" := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> simp [factKeys] at hk
    simp only [member, hn, or_self, ite_false, List.contains_eq_mem, hk, decide_true, ite_true, Option.some.injEq] at h
    exact ⟨_, h.symm, fact_is _ x⟩
  own k hk x d h := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl
    · simp [member] at h; subst h
      exact .inl ⟨_, rfl, by split <;> first | rfl | exact line_textual x⟩
    · simp [member] at h; subst h
      exact .inl ⟨_, rfl, by split <;> first | rfl | exact line_textual x⟩
    · simp [member] at h; subst h
      exact .inl ⟨_, rfl, by split <;> first | rfl | exact line_textual x⟩
    · simp [member, foreign, factKeys, holders] at h
      split at h
      · exact .inl ⟨_, (Option.some.inj h).symm, line_textual x⟩
      · split at h
        · split at h
          · exact .inr ⟨_, h⟩
          · simp at h
        · exact .inl ⟨_, (Option.some.inj h).symm, rfl⟩
  other hc k hk x := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl <;> simp [member, foreign, factKeys, hc]
  echo k hk x y := by simp only [stated, List.contains_eq_mem, hk, decide_true, ite_true]
  aside k hk x y := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl <;> simp [member, foreign, holders, factKeys]

/-! ## The text -/

/-- A piece without the value it seals. -/
def bareP : Piece → Piece
  | .text s => .text s
  | .seal k aad _ => .seal k aad ""

mutual
/-- A document without the values it seals. -/
def bare : Doc → Doc
  | .json j => .json j
  | .seal k h a _ => .seal k h a ""
  | .obj ms => .obj (bareM ms)
  | .arr xs => .arr (bareI xs)
def bareM : List (String × Doc) → List (String × Doc)
  | [] => []
  | (k, d) :: t => (k, bare d) :: bareM t
def bareI : List Doc → List Doc
  | [] => []
  | d :: t => bare d :: bareI t
end

def bareO (o : Out) : Out := ⟨o.done.map bareP, o.cur⟩

mutual
theorem doc_bare : ∀ (o : Out) (d : Doc), bareO (o.doc d) = (bareO o).doc (bare d)
  | o, .json j => by simp [Out.doc, bare, Out.json, bareO]
  | o, .seal k h a p => by simp [Out.doc, bare, Out.sealed, bareO, bareP]
  | o, .obj ms => by
    have := members_bare (o.text "{") true ms
    simp only [Out.doc, bare, Out.text, bareO, Out.mk.injEq] at this ⊢
    exact ⟨congrArg Out.done this, by rw [← this]⟩
  | o, .arr xs => by
    have := items_bare (o.text "[") true xs
    simp only [Out.doc, bare, Out.text, bareO, Out.mk.injEq] at this ⊢
    exact ⟨congrArg Out.done this, by rw [← this]⟩
theorem members_bare : ∀ (o : Out) (b : Bool) (ms : List (String × Doc)),
    bareO (o.docMembers b ms) = (bareO o).docMembers b (bareM ms)
  | o, b, [] => by simp [Out.docMembers, bareM]
  | o, b, (k, d) :: t => by
    simp only [Out.docMembers, bareM]
    rw [members_bare, doc_bare]
    cases b <;> simp [bareO, Out.text]
theorem items_bare : ∀ (o : Out) (b : Bool) (xs : List Doc),
    bareO (o.docItems b xs) = (bareO o).docItems b (bareI xs)
  | o, b, [] => by simp [Out.docItems, bareI]
  | o, b, d :: t => by
    simp only [Out.docItems, bareI]
    rw [items_bare, doc_bare]
    cases b <;> simp [bareO, Out.text]
end

theorem pieces_bare (o : Out) : o.pieces.map bareP = (bareO o).pieces := by
  simp only [Out.pieces, bareO]
  by_cases h : o.cur = "" <;> simp [h, bareP]

/-- What is written around a sealed value does not depend on it: the value itself is only ever handed
to the host's cipher. -/
theorem print_bare (before after : String) (d : Doc) :
    (print before d after).map bareP = print before (bare d) after := by
  have h : ∀ (o : Out) (t : String), bareO (o.text t) = (bareO o).text t := fun _ _ => rfl
  have e : bareO ({} : Out) = {} := by simp [bareO]
  simp only [print, pieces_bare, h, doc_bare, e]

end Edge.View
