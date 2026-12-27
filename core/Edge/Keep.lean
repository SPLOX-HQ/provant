import Edge.Turn
import Edge.Send
import Impl.Edge.Keep
/-
Edge.Keep: what the gateway accepts of a conversation it keeps, what it sends of it, and where to
(Impl/Edge/Keep.lean).
-/
namespace Edge.Keep
open Spec Spec.Edge Impl.Edge
open Edge.Request (get_without get_put get_cons members_object members_distinct distinct_without)

/-- `x` is somewhere in a value. -/
inductive Inside (x : Json) : Json → Prop
  | self : Inside x x
  | element {xs : Json.Items} {j : Json} : j ∈ xs.toList → Inside x j → Inside x (.arr xs)
  | member {ms : Json.Members} {m : String × Json} : m ∈ ms.toList → Inside x m.2 → Inside x (.obj ms)

/-- `x` is a part of a conversation in a value: an item of an array that one of its carriers holds. -/
inductive Part (x : Json) : Json → Prop
  | item {ms : Json.Members} {k : String} {is : Json.Items} : (k, .arr is) ∈ ms.toList → k ∈ carriers →
      x ∈ is.toList → Part x (.obj ms)
  | under {ms : Json.Members} {k : String} {v : Json} : (k, v) ∈ ms.toList → k ∈ carriers → Part x v →
      Part x (.obj ms)
  | among {is : Json.Items} {j : Json} : j ∈ is.toList → Part x j → Part x (.arr is)

/-- No private state of a model where a conversation holds its parts, and no part that is one. -/
def Free (j : Json) : Prop := Turn.Clean j ∧ ∀ x, Part x j → isPrivate x = false

/-- The client's messages, as they are compared: the text of an answer's reasoning under the one name
it is stored with. -/
def said (q : Course) : List Json :=
  let ms := ((get "messages" q.request).map items).getD []
  if q.replay = some .aloud then ms.map heard else ms

/-- The client sent the whole transcript back: in a replay always, else when an answer is in it. -/
def Whole (q : Course) : Prop := q.kind = .chat ∧ (q.replay ≠ none ∨ ∃ m ∈ said q, isAnswer m = true)

/-- The stored turns, as they are read: each of them can be used. -/
def Past (q : Course) (past : List Stored) : Prop := q.turns.map (storedOf q.replay.isSome) = past.map some

def role (m : Json) : String := getStr "role" ((members m).getD [])
def resultOf (m : Json) : String := getStr "tool_call_id" ((members m).getD [])
def callId (c : Json) : String := getStr "id" ((members c).getD [])

/-! ## What is private -/

theorem stripMembers_length : ∀ (echo : Bool) (ms : Json.Members),
    (stripMembers echo ms).toList.length ≤ ms.toList.length
  | _, .nil => by simp [stripMembers]
  | echo, .cons k v t => by
    have := stripMembers_length echo t
    simp only [stripMembers]
    split <;> simp only [Json.Members.toList, List.length_cons] <;> omega

theorem stripItems_length : ∀ is : Json.Items, (stripItems is).toList.length ≤ is.toList.length
  | .nil => by simp [stripItems]
  | .cons j t => by
    have := stripItems_length t
    simp only [stripItems]
    split <;> simp only [Json.Items.toList, List.length_cons] <;> omega

mutual
/-- What is refused, the answer's side takes out. -/
theorem held_strip : ∀ j, strip j = j → held j = false
  | .obj ms, h => heldMembers_strip _ ms (by simpa [strip] using h)
  | .arr is, h => heldItems_strip is (by simpa [strip] using h)
  | .null, _ => rfl
  | .bool _, _ => rfl
  | .num _ _, _ => rfl
  | .numLit _, _ => rfl
  | .str _, _ => rfl
theorem heldMembers_strip : ∀ (echo : Bool) (ms : Json.Members), stripMembers echo ms = ms → heldMembers echo ms = false
  | _, .nil, _ => rfl
  | echo, .cons k v t, h => by
    simp only [stripMembers] at h
    split at h
    · have := stripMembers_length echo t
      rw [h] at this
      simp only [Json.Members.toList, List.length_cons] at this
      omega
    · next hk =>
      simp only [Bool.not_eq_true] at hk
      simp only [Json.Members.cons.injEq, true_and] at h
      simp only [heldMembers, hk, Bool.false_or, heldMembers_strip echo t h.2, Bool.or_false]
      cases hc : carriers.contains k with
      | false => rfl
      | true =>
        have hv : strip v = v := by simpa [List.contains_iff_mem.mp hc] using h.1
        simp only [Bool.true_and, held_strip v hv, Bool.or_false]
        cases v <;> try rfl
        next is =>
          simp only [strip, Json.arr.injEq] at hv
          exact List.any_eq_false.mpr fun x hx => by simp [strip_items is hv x hx]
theorem heldItems_strip : ∀ is : Json.Items, stripItems is = is → heldItems is = false
  | .nil, _ => rfl
  | .cons j t, h => by
    simp only [stripItems] at h
    split at h
    · have := stripItems_length t
      rw [h] at this
      simp only [Json.Items.toList, List.length_cons] at this
      omega
    · simp only [Json.Items.cons.injEq] at h
      simp only [heldItems, held_strip j h.1, heldItems_strip t h.2, Bool.or_false]
theorem strip_items : ∀ is : Json.Items, stripItems is = is → ∀ x ∈ is.toList, isPrivate x = false
  | .nil, _, _, hx => by simp [Json.Items.toList] at hx
  | .cons j t, h, x, hx => by
    simp only [stripItems] at h
    split at h
    · have := stripItems_length t
      rw [h] at this
      simp only [Json.Items.toList, List.length_cons] at this
      omega
    · next hp =>
      simp only [Json.Items.cons.injEq] at h
      simp only [Json.Items.toList, List.mem_cons] at hx
      rcases hx with rfl | hx
      · simpa using hp
      · exact strip_items t h.2 x hx
end

mutual
theorem held_clean : ∀ j, held j = false → Turn.Clean j
  | .obj ms, h => .obj (heldMembers_clean _ ms h)
  | .arr is, h => .arr (heldItems_clean is h)
  | .null, _ => .other (by simp) (by simp)
  | .bool _, _ => .other (by simp) (by simp)
  | .num _ _, _ => .other (by simp) (by simp)
  | .numLit _, _ => .other (by simp) (by simp)
  | .str _, _ => .other (by simp) (by simp)
theorem heldMembers_clean : ∀ (echo : Bool) (ms : Json.Members), heldMembers echo ms = false → Turn.CleanMembers ms
  | _, .nil, _ => .nil
  | echo, .cons k v t, h => by
    simp only [heldMembers, Bool.or_eq_false_iff, Bool.and_eq_false_imp, List.contains_iff_mem] at h
    exact .cons (by simpa using h.1.1.1) (fun hc => held_clean v (h.1.2 hc).2) (heldMembers_clean echo t h.2)
theorem heldItems_clean : ∀ is : Json.Items, heldItems is = false → Turn.CleanItems is
  | .nil, _ => .nil
  | .cons j t, h => by
    simp only [heldItems, Bool.or_eq_false_iff] at h
    exact .cons (held_clean j h.1) (heldItems_clean t h.2)
end

theorem heldItems_mem : ∀ {is : Json.Items}, heldItems is = false → ∀ j ∈ is.toList, held j = false
  | .nil, _, _, hm => by simp [Json.Items.toList] at hm
  | .cons j t, h, x, hm => by
    simp only [heldItems, Bool.or_eq_false_iff] at h
    simp only [Json.Items.toList, List.mem_cons] at hm
    rcases hm with rfl | hm
    · exact h.1
    · exact heldItems_mem h.2 x hm

theorem heldMembers_mem {echo : Bool} : ∀ {ms : Json.Members}, heldMembers echo ms = false →
    ∀ m ∈ ms.toList, m.1 ∈ carriers → (items m.2).any isPrivate = false ∧ held m.2 = false
  | .nil, _, _, hm => by simp [Json.Members.toList] at hm
  | .cons k v t, h, m, hm => by
    simp only [heldMembers, Bool.or_eq_false_iff, Bool.and_eq_false_imp, List.contains_iff_mem] at h
    simp only [Json.Members.toList, List.mem_cons] at hm
    rcases hm with rfl | hm
    · exact h.1.2
    · exact heldMembers_mem h.2 m hm

theorem held_part {x j : Json} (hp : Part x j) : held j = false → isPrivate x = false := by
  induction hp with
  | item hm hk hx =>
    intro h
    have := (heldMembers_mem h _ hm hk).1
    simp only [items, List.any_eq_false, Bool.not_eq_true] at this
    exact this _ hx
  | under hm hk _ ih => exact fun h => ih (heldMembers_mem h _ hm hk).2
  | among hm _ ih => exact fun h => ih (heldItems_mem h _ hm)

theorem free {j : Json} (h : held j = false) : Free j := ⟨held_clean j h, fun _ hp => held_part hp h⟩

theorem carriesItems_iff : ∀ is : Json.Items, carriesItems is = true ↔ ∃ j ∈ is.toList, carries j = true
  | .nil => by simp [carriesItems, Json.Items.toList]
  | .cons j t => by simp [carriesItems, Json.Items.toList, carriesItems_iff t]

theorem carriesMembers_iff : ∀ ms : Json.Members, carriesMembers ms = true ↔ ∃ m ∈ ms.toList, carries m.2 = true
  | .nil => by simp [carriesMembers, Json.Members.toList]
  | .cons k v t => by simp [carriesMembers, Json.Members.toList, carriesMembers_iff t]

theorem inside_carries {s : String} {j : Json} (h : Inside (.str s) j) (hp : Impl.Edge.Request.privateText s = true) :
    carries j = true := by
  induction h with
  | self => exact hp
  | element hm _ ih => exact (carriesItems_iff _).mpr ⟨_, hm, ih⟩
  | member hm _ ih => exact (carriesMembers_iff _).mpr ⟨_, hm, ih⟩

/-! ## The request -/

theorem taken_inv {a : Asked} {t : Taken} (h : a.taken = some t) (hk : t.kept = true) :
    ∃ kind store, a.kind = some kind ∧ a.replayed = some t.replay ∧ a.parent kind = some t.parent ∧
      a.store = some store ∧ (t.parent = "" ∨ t.parent.startsWith (turnHead kind) = true ∧ store ≠ some false) ∧
      carries (object a.rest) = false ∧ held (object (a.bare t.replay)) = false ∧
      t.head = if store = some true ∨ t.parent ≠ "" then turnHead kind else "" := by
  simp only [Asked.taken] at h
  split at h
  · next kind hkind _ =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨replay, hr, parent, hp, store, hs, h⟩ := h
    split at h
    · simp at h
    · next hn =>
      split at h
      · simp at h
      · next hc =>
        simp only [Option.pure_def, Option.some.injEq] at h
        subst h
        simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hc
        refine ⟨kind, store, hkind, hr, hp, hs, ?_, hc.1, hc.2, rfl⟩
        by_cases he : parent = ""
        · exact .inl he
        · simp only [ne_eq, he, not_false_eq_true, true_and, not_or, Bool.not_eq_true', Bool.not_eq_false] at hn
          exact .inr hn
  · split at h
    · simp only [Option.some.injEq] at h
      subst h
      simp at hk
    · simp at h

theorem unkept_inv {a : Asked} {t : Taken} (h : a.taken = some t) (hk : t.kept = false) :
    t = {} ∧ a.parents = [] ∧ a.replays = [] ∧ isTurnId (getStr "previous_response_id" a.request) = false := by
  simp only [Asked.taken] at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_left_eq_some, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨_, -, _, -, _, -, -, -, rfl⟩ := h
    simp at hk
  · simp only [Option.ite_none_right_eq_some, Option.some.injEq, Bool.not_eq_true'] at h
    exact ⟨h.2.symm, h.1⟩

theorem replayed_inv {a : Asked} {r : Replay} (h : a.replayed = some (some r)) :
    a.replay = some r ∧ a.kind = some .chat ∧ a.replays.length = 1 ∧ a.parents = [] ∧
      get "store" a.request = some (.bool true) ∧ a.credentials = 1 ∧ a.users ≤ 1 ∧ a.clear = true := by
  simp only [Asked.replayed] at h
  split at h
  · simp at h
  · split at h
    · next hc =>
      simp only [Option.map_eq_some_iff, Option.some.injEq, exists_eq_right] at h
      exact ⟨h, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1⟩
    · simp at h

theorem store_iff {a : Asked} {b : Option Bool} (h : a.store = some b) (v : Bool) :
    get "store" a.request = some (.bool v) ↔ b = some v := by
  simp only [Asked.store] at h
  split at h
  · next hg => simp only [Option.some.injEq] at h; subst h; simp [hg]
  · next hg => simp only [Option.some.injEq] at h; subst h; simp [hg]
  · simp at h

theorem quiet_spec (m : Json) : quiet m = (m, "") ∨ isAnswer m = true ∧ ∃ ms rest, members m = some ms ∧
    echoed ms = some (quiet m).2 ∧ (quiet m).1 = object rest ∧
    get "reasoning_content" rest = none ∧ get "reasoning" rest = none ∧
    (∀ k, k ∉ ["reasoning_content", "reasoning", "content"] → get k rest = get k ms) ∧
    (get "content" rest = get "content" ms ∨ get "content" ms = some .null ∧ get "content" rest = some (.str "")) := by
  simp only [quiet]
  split
  · exact .inl rfl
  · next ms hm =>
    split
    · exact .inl rfl
    · next ha =>
      split
      · exact .inl rfl
      · next text ht =>
        refine .inr ⟨by simpa using ha, ms, _, hm, ht, rfl, ?_⟩
        split
        · next hb =>
          simp only [ne_eq, Bool.and_eq_true, decide_eq_true_eq] at hb
          have hn := hb.1.2
          rw [get_without, ite_eq_right (by decide)] at hn
          simp only [Send.get_onMember, get_without]
          refine ⟨by simp, by simp, fun k hk => ?_, .inr ⟨hn, by simp [hn]⟩⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
          simp [hk]
        · refine ⟨by simp [get_without], by simp [get_without], fun k hk => ?_, .inl (by simp [get_without])⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
          simp [get_without, hk]

/-! ## The conversation -/

theorem mapM_some {α β : Type} {f : α → Option β} : ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys →
    xs.map f = ys.map some
  | [], ys, h => by simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h; subst h; rfl
  | x :: xs, ys, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨y, hy, zs, hz, rfl⟩ := h
    simp [hy, mapM_some hz]

theorem stored_inv {replay : Bool} {row : Json} {t : Stored} (h : storedOf replay row = some t) :
    ∃ ms, members row = some ms ∧ within "answer" ms = some t.answer ∧
      t.input = ((get "input" ms).map items).getD [] ∧ t.source = getStr "source" ms ∧
      t.block = (if replay = true then get "block" ms else none) ∧
      getStr "role" t.answer = "assistant" ∧ t.source ≠ "" ∧ (replay = true → t.block ≠ none) := by
  simp only [storedOf, Option.bind_eq_some_iff, Option.ite_none_left_eq_some, Option.some.injEq] at h
  obtain ⟨ms, hm, answer, ha, hc, rfl⟩ := h
  simp only [ne_eq, not_or, Classical.not_not, not_and, Option.isNone_iff_eq_none] at hc
  exact ⟨ms, hm, ha, rfl, rfl, rfl, hc.1, hc.2.1, hc.2.2⟩

theorem sent_spec {replay : Bool} {row : Json} {t : Stored} (h : storedOf replay row = some t) :
    ∃ ms m, members row = some ms ∧ within "answer" ms = some t.answer ∧ getStr "role" t.answer = "assistant" ∧
      t.source = getStr "source" ms ∧ t.source ≠ "" ∧
      t.sent = ((get "input" ms).map items).getD [] ++ [object m] ∧ (replay = false → m = t.answer) ∧
      (replay = true → get "block" ms ≠ none ∧ get "provant" m = get "block" ms ∧ get "reasoning_content" m = none ∧
        ∀ k, k ∉ ["provant", "reasoning_content"] → get k m = get k t.answer) := by
  obtain ⟨ms, hm, ha, hi, hs, hb, hr, hn, hw⟩ := stored_inv h
  cases replay with
  | false =>
    simp only [Bool.false_eq_true, ite_false] at hb
    exact ⟨ms, t.answer, hm, ha, hr, hs, hn, by simp [Stored.sent, hb, hi], fun _ => rfl, by simp⟩
  | true =>
    simp only [ite_true] at hb
    cases hg : get "block" ms with
    | none => exact absurd (hb.trans hg) (hw rfl)
    | some b =>
      rw [hg] at hb
      refine ⟨ms, Impl.Edge.Request.put "provant" b (Impl.Edge.Request.without ["reasoning_content"] t.answer), hm, ha,
        hr, hs, hn, by simp only [Stored.sent, hb, hi], by simp, fun _ => ⟨by simp [hg], ?_, ?_, ?_⟩⟩
      · simp [get_put, hg]
      · simp [get_put, get_without]
      · intro k hk
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
        simp [get_put, get_without, hk]

theorem after_iff : ∀ {shown told rest : List Json}, after shown told = some rest ↔
    ∃ old, told = old ++ rest ∧ old.map Json.norm = shown.map Json.norm
  | [], told, rest => by
    simp only [after, Option.some.injEq, List.map_nil, List.map_eq_nil_iff]
    exact ⟨fun h => ⟨[], h, rfl⟩, fun ⟨_, h, e⟩ => by simpa [e] using h⟩
  | s :: shown, [], rest => by
    simp only [after, reduceCtorEq, false_iff]
    rintro ⟨old, h, e⟩
    cases old <;> simp at h e
  | s :: shown, t :: told, rest => by
    simp only [after, Json.sameI_eq, Json.same, decide_eq_true_eq]
    split
    · next hs =>
      rw [after_iff]
      constructor
      · rintro ⟨old, rfl, e⟩
        exact ⟨t :: old, rfl, by simp [e, hs]⟩
      · rintro ⟨old, h, e⟩
        cases old with
        | nil => simp at e
        | cons x old =>
          simp only [List.cons_append, List.cons.injEq] at h
          simp only [List.map_cons, List.cons.injEq] at e
          exact ⟨old, h.2, e.2⟩
    · next hs =>
      simp only [reduceCtorEq, false_iff]
      rintro ⟨old, h, e⟩
      cases old with
      | nil => simp at e
      | cons x old =>
        simp only [List.cons_append, List.cons.injEq] at h
        simp only [List.map_cons, List.cons.injEq] at e
        exact hs (h.1 ▸ e.1.symm)

theorem follows_spec : ∀ {ms : List Json} {ids : List String}, follows ids ms = true →
    ∃ results own, ms = results ++ own ∧ (results.map resultOf).Perm ids ∧ (∀ m ∈ results, role m = "tool") ∧
      ∀ m ∈ own, role m ∈ ["system", "developer", "user"]
  | [], ids, h => by
    simp only [follows, List.isEmpty_iff] at h
    subst h
    exact ⟨[], [], rfl, .nil, by simp, by simp⟩
  | m :: ms, ids, h => by
    simp only [follows] at h
    split at h
    · next ht =>
      simp only [Bool.and_eq_true, List.contains_iff_mem] at h
      obtain ⟨results, own, rfl, hp, hr, ho⟩ := follows_spec h.2
      refine ⟨m :: results, own, rfl, (hp.cons _).trans (List.perm_cons_erase h.1).symm, fun x hx => ?_, ho⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ht
      · exact hr x hx
    · simp only [Bool.and_eq_true, List.contains_iff_mem, List.isEmpty_iff] at h
      obtain ⟨⟨hm, rfl⟩, h⟩ := h
      obtain ⟨results, own, rfl, hp, -, ho⟩ := follows_spec h
      have hn : results = [] := by simpa using hp.eq_nil
      subst hn
      refine ⟨[], m :: own, rfl, .nil, by simp, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hm
      · exact ho x hx

theorem told_said (q : Course) :
    said q = q.told.1 ++ q.told.2 ∧ (q.told.1 = [] ∨ q.kind = .responses ∧ ∃ m, q.told.1 = [m]) := by
  have h : q.told = match q.kind, q.instructions with
    | .responses, some (.str _) => ((said q).take 1, (said q).drop 1)
    | _, _ => ([], said q) := rfl
  rw [h]
  split
  · next hk _ =>
    refine ⟨(List.take_append_drop 1 _).symm, ?_⟩
    cases said q with
    | nil => exact .inl rfl
    | cons x _ => exact .inr ⟨hk, x, rfl⟩
  · exact ⟨rfl, .inl rfl⟩

theorem fresh_spec {q : Course} {past : List Stored} {input : List Json} (h : q.fresh past q.told.2 = some input) :
    ∃ old, q.told.2 = old ++ input ∧
      (Whole q → old.map Json.norm = (past.flatMap Stored.shown).map Json.norm) ∧ (¬ Whole q → old = []) ∧
      (q.kind = .chat → q.replay ≠ none →
        follows (((past.getLast?.map Stored.calls).getD []).map callId) input = true) := by
  have hq := told_said q
  simp only [Course.fresh] at h
  split at h
  · next hk =>
    simp only [Option.some.injEq] at h
    exact ⟨[], h, fun hw => by simp [hw.1] at hk, fun _ => rfl, fun hc => by simp [hc] at hk⟩
  · next hk hr =>
    have hs : said q = q.told.2 := by
      rcases hq.2 with e | ⟨e, -⟩
      · simpa [e] using hq.1
      · simp [hk] at e
    split at h
    · next hc =>
      simp only [Option.some.injEq] at h
      refine ⟨[], h, fun hw => ?_, fun _ => rfl, fun _ hn => absurd hr hn⟩
      obtain ⟨-, hn | ⟨m, hm, ha⟩⟩ := hw
      · exact absurd hr hn
      · simp only [Bool.or_eq_true, List.isEmpty_iff, Bool.not_eq_true', List.any_eq_false] at hc
        rcases hc with rfl | hc
        · rfl
        · exact absurd ha (hc m (hs ▸ hm))
    · next hc =>
      obtain ⟨old, ho, he⟩ := after_iff.mp h
      refine ⟨old, ho, fun _ => he, fun hn => ?_, fun _ hn => absurd hr hn⟩
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true', Bool.not_eq_false, List.any_eq_true] at hc
      obtain ⟨m, hm, ha⟩ := hc.2
      exact absurd ⟨hk, .inr ⟨m, hs ▸ hm, ha⟩⟩ hn
  · next hk hr =>
    split at h
    · simp at h
    · simp only [Option.filter_eq_some_iff] at h
      obtain ⟨old, ho, he⟩ := after_iff.mp h.1
      exact ⟨old, ho, fun _ => he, fun hn => absurd ⟨hk, .inl (by simp [hr])⟩ hn, fun _ _ => h.2⟩

theorem resume_inv {q : Course} {messages input : List Json} {conditions : Option Members} {thread : Thread}
    (h : q.resume = .on messages input conditions thread) :
    ∃ past, q.turns.mapM (storedOf q.replay.isSome) = some past ∧ (q.parent = "" ↔ q.turns = []) ∧
      q.fresh past q.told.2 = some input ∧ input ≠ [] ∧
      (∀ m ∈ q.told.1 ++ input, isPrivate m = false ∧ held m = false) ∧
      messages = q.told.1 ++ past.flatMap Stored.sent ++ input ∧ thread = threadOf q.replay past := by
  simp only [Course.resume] at h
  split at h
  · simp at h
  · next hp =>
    split at h
    · simp at h
    · next past hm =>
      split at h
      · simp at h
      · next new hf =>
        split at h
        · simp at h
        · next hc =>
          simp only [Resumed.on.injEq] at h
          obtain ⟨rfl, rfl, -, rfl⟩ := h
          simp only [Bool.or_eq_true, not_or, List.isEmpty_iff, Bool.not_eq_true, List.any_eq_false] at hc
          exact ⟨past, hm, by simpa using hp, hf, hc.1, hc.2, rfl, rfl⟩

theorem past_eq {q : Course} {past : List Stored} (h : q.turns.mapM (storedOf q.replay.isSome) = some past)
    {other : List Stored} (ho : Past q other) : other = past :=
  (List.map_inj_right fun _ _ => Option.some.inj).mp (ho.symm.trans (mapM_some h))

/-! ## The target -/

theorem bound_inv {t : Thread} {rule : ForeignReasoning} {account source : String} {b : Bound}
    (h : t.bound rule account source = some b) :
    account ≠ "" ∧ (t.owner = "" ∨ t.owner = source) ∧ (t.echo = some false → rule = .drop) ∧
      b = ⟨account, decide (t.echo = some true)⟩ := by
  simp only [Thread.bound, Option.ite_none_left_eq_some, Option.some.injEq, not_or, not_and, ne_eq,
    Classical.not_not] at h
  obtain ⟨⟨ha, -⟩, ho, hr, rfl⟩ := h
  exact ⟨ha, (Classical.em _).imp_right ho, hr, rfl⟩

theorem echoed_text {t : Stored} (h : t.echoed = true) :
    ∃ state, t.block.bind members = some state ∧ spoken state = getStr "reasoning_content" t.answer := by
  simp only [Stored.echoed] at h
  split at h
  · simp at h
  · next b hb =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨b, hb, h.2⟩

/-- The laws, of the functions that run. -/
structure Correct : Prop where
  -- The request
  /-- An accepted request has no private state of a model where a conversation holds its parts, no part
  that is one, and nowhere a text with an encoded one. -/
  accepted : ∀ (a : Asked) t, a.taken = some t → t.kept = true → Free (object (a.bare t.replay)) ∧
    ∀ s, Inside (.str s) (object a.rest) → ¬ Request.Private (.str s)
  /-- But for one: a replay with the reasoning has an answer's text of it, one text under its two names. -/
  aside : (∀ a r, r ≠ some .aloud → Asked.bare a r = a.rest) ∧
    ∀ m, quiet m = (m, "") ∨ isAnswer m = true ∧ ∃ ms rest, members m = some ms ∧
      echoed ms = some (quiet m).2 ∧ (quiet m).1 = object rest ∧
      get "reasoning_content" rest = none ∧ get "reasoning" rest = none ∧
      (∀ k, k ∉ ["reasoning_content", "reasoning", "content"] → get k rest = get k ms) ∧
      (get "content" rest = get "content" ms ∨ get "content" ms = some .null ∧ get "content" rest = some (.str ""))
  /-- What is refused as such a state, `strip` takes out of what a client reads. -/
  taken : ∀ j, held j = true → strip j ≠ j
  /-- A turn is stored when the client asks for it or goes on from another, which is one of the same
  API; a client that asks for none goes on from none. -/
  stored : ∀ (a : Asked) t, a.taken = some t → t.kept = true → ∃ kind, a.kind = some kind ∧
    t.head = (if get "store" a.request = some (.bool true) ∨ t.parent ≠ "" then turnHead kind else "") ∧
    (t.parent ≠ "" → t.parent.startsWith (turnHead kind) = true ∧ get "store" a.request ≠ some (.bool false))
  /-- A whole transcript is taken only as the operator allows, of one caller, to be stored, and of a
  body that can be read in one way only. -/
  replay : ∀ (a : Asked) t r, a.taken = some t → t.replay = some r →
    a.replay = some r ∧ a.kind = some .chat ∧ a.replays.length = 1 ∧ a.parents = [] ∧
      get "store" a.request = some (.bool true) ∧ a.credentials = 1 ∧ a.users ≤ 1 ∧ a.clear = true
  /-- Where no conversation is kept, a request that names one is refused. -/
  unkept : ∀ (a : Asked) t, a.taken = some t → t.kept = false →
    t = {} ∧ a.parents = [] ∧ a.replays = [] ∧ isTurnId (getStr "previous_response_id" a.request) = false
  -- The conversation
  /-- What is sent is every stored turn, in their order, then what the client said that is new; the
  instructions of a Responses request go before them. Of a transcript sent back only `old` is left out:
  every stored message as its client has it, or the request is refused. Nothing of the client's that
  is sent has a state in it. -/
  continues : ∀ (q : Course) messages input conditions thread, q.resume = .on messages input conditions thread →
    ∃ first old past, said q = first ++ old ++ input ∧ (first = [] ∨ q.kind = .responses ∧ ∃ m, first = [m]) ∧
      Past q past ∧ (q.parent = "" ↔ past = []) ∧ messages = first ++ past.flatMap Stored.sent ++ input ∧
      input ≠ [] ∧ (Whole q → old.map Json.norm = (past.flatMap Stored.shown).map Json.norm) ∧
      (¬ Whole q → old = []) ∧ ∀ m ∈ first ++ input, isPrivate m = false ∧ Free m
  /-- A stored answer is sent as it was stored, with its state: in it, or where the state stands beside
  it, put in place of the reasoning's text. A turn without an answer, a source or that state is refused. -/
  state : ∀ replay row t, storedOf replay row = some t → ∃ ms m, members row = some ms ∧
    within "answer" ms = some t.answer ∧ getStr "role" t.answer = "assistant" ∧
    t.source = getStr "source" ms ∧ t.source ≠ "" ∧
    t.sent = ((get "input" ms).map items).getD [] ++ [object m] ∧ (replay = false → m = t.answer) ∧
    (replay = true → get "block" ms ≠ none ∧ get "provant" m = get "block" ms ∧ get "reasoning_content" m = none ∧
      ∀ k, k ∉ ["provant", "reasoning_content"] → get k m = get k t.answer)
  /-- In a replay what is new begins with one result for each open tool call, and has no other and no
  answer: only the gateway adds one. -/
  results : ∀ (q : Course) messages input conditions thread, q.resume = .on messages input conditions thread →
    q.kind = .chat → q.replay ≠ none → ∀ past, Past q past → ∃ results own, input = results ++ own ∧
      (results.map resultOf).Perm (((past.getLast?.map Stored.calls).getD []).map callId) ∧
      (∀ m ∈ results, role m = "tool") ∧ ∀ m ∈ own, role m ∈ ["system", "developer", "user"]
  /-- A client is told `hit`, or `new` when it names no turn, of a request that goes on and of no other. -/
  status : ∀ (r : Resumed) parent, r.status parent = (if parent then "hit" else "new") ↔
    ∃ messages input conditions thread, r = .on messages input conditions thread
  -- The target
  /-- The tool calls of the last stored answer go back only to who made them. -/
  owner : ∀ (q : Course) messages input conditions thread, q.resume = .on messages input conditions thread →
    ∀ past t, Past q past → past.getLast? = some t → t.calls ≠ [] →
    ∀ rule account source, source ≠ t.source → thread.bound rule account source = none
  /-- The reasoning of others is sent only in a replay with it, when the text the client sent back is all
  there is in the state; a deployment that would send it otherwise is refused. -/
  foreign : ∀ (q : Course) messages input conditions thread, q.resume = .on messages input conditions thread →
    ∀ past, Past q past → ∀ rule account source b, thread.bound rule account source = some b →
    b.account = account ∧ account ≠ "" ∧ (b.foreign = true → q.replay = some .aloud ∧ ∀ t ∈ past,
      ∃ state, t.block.bind members = some state ∧ spoken state = getStr "reasoning_content" t.answer) ∧
    (q.replay = some .aloud → b.foreign = false → rule = .drop)
  /-- A binding changes `account_scope`, `model_rule` and `foreign_reasoning` of the deployment, the
  last only to send none, and nothing else. -/
  bound : ∀ (b : Bound) d, b.deployment d = { d with
      accountScope := some b.account, modelRule := some .exact
      foreignReasoning := if b.foreign then d.foreignReasoning else .drop }
  /-- So bound, it is given no sealed state but of its account, its issuer and its model. -/
  sealed : ∀ (b : Bound) d p m u hash tag, accepts (profileOf (b.deployment d) p m) u hash tag = true →
    tag.account = "scope:" ++ b.account ∧ tag.issuer = d.issuer ∧ tag.model = d.name

theorem correct : Correct where
  accepted a t h hk := by
    obtain ⟨_, _, -, -, -, -, -, hc, hb, -⟩ := taken_inv h hk
    refine ⟨free hb, fun s hs hp => ?_⟩
    have := inside_carries hs ((Request.privateText_iff s).mpr hp)
    simp [hc] at this
  aside := ⟨fun a r h => by simp [Asked.bare, h], quiet_spec⟩
  taken j h e := by simp [held_strip j e] at h
  stored a t h hk := by
    obtain ⟨kind, store, hkind, -, -, hs, hp, -, -, hh⟩ := taken_inv h hk
    refine ⟨kind, hkind, by simp only [hh, store_iff hs], fun hne => ?_⟩
    have := hp.resolve_left hne
    exact ⟨this.1, fun e => this.2 ((store_iff hs false).mp e)⟩
  replay a t r h hr := by
    by_cases hk : t.kept = true
    · obtain ⟨_, _, -, hp, -⟩ := taken_inv h hk
      exact replayed_inv (hr ▸ hp)
    · simp [(unkept_inv h (by simpa using hk)).1] at hr
  unkept _ _ h hk := unkept_inv h hk
  continues q messages input conditions thread h := by
    obtain ⟨past, hm, hp, hf, hn, hc, rfl, -⟩ := resume_inv h
    obtain ⟨old, ho, hw, hw', -⟩ := fresh_spec hf
    have hs := told_said q
    refine ⟨q.told.1, old, past, by rw [hs.1, ho, List.append_assoc], hs.2, mapM_some hm, ?_, rfl, hn, hw, hw',
      fun m hm => ⟨(hc m hm).1, free (hc m hm).2⟩⟩
    have := congrArg List.length (mapM_some hm)
    simp only [List.length_map] at this
    rw [hp, ← List.length_eq_zero_iff, this, List.length_eq_zero_iff]
  state _ _ _ h := sent_spec h
  results q messages input conditions thread h hk hr past hp := by
    obtain ⟨past', hm, -, hf, -⟩ := resume_inv h
    cases past_eq hm hp
    obtain ⟨_, -, -, -, hw⟩ := fresh_spec hf
    exact follows_spec (hw hk hr)
  status r parent := by cases r <;> cases parent <;> simp [Resumed.status]
  owner q messages input conditions thread h past t hp hl hc rule account source hs := by
    obtain ⟨past', hm, -, -, -, -, -, rfl⟩ := resume_inv h
    cases past_eq hm hp
    have ht : t.source ≠ "" := by
      have hx : some t ∈ past.map some := List.mem_map_of_mem (List.mem_of_getLast? hl)
      rw [← hp, List.mem_map] at hx
      obtain ⟨row, -, hx⟩ := hx
      obtain ⟨_, -, -, -, -, -, -, hx, -⟩ := stored_inv hx
      exact hx
    cases hb : (threadOf q.replay past).bound rule account source with
    | none => rfl
    | some b =>
      have := (bound_inv hb).2.1
      simp [threadOf, hl, List.isEmpty_iff, hc, ht, Ne.symm hs] at this
  foreign q messages input conditions thread h past hp rule account source b hb := by
    obtain ⟨past', hm, -, -, -, -, -, rfl⟩ := resume_inv h
    cases past_eq hm hp
    obtain ⟨ha, -, hr, rfl⟩ := bound_inv hb
    refine ⟨rfl, ha, fun hf => ?_, fun hq hf => hr ?_⟩
    · simp only [threadOf, decide_eq_true_eq, Option.ite_none_right_eq_some, Option.some.injEq,
        List.all_eq_true] at hf
      exact ⟨hf.1, fun t ht => echoed_text (hf.2 t ht)⟩
    · simp only [threadOf, hq, ite_true, Option.some.injEq, decide_eq_false_iff_not, Bool.not_eq_true] at hf ⊢
      exact hf
  bound _ _ := rfl
  sealed b d p m u hash tag h := by
    simp only [accepts, profileOf, Bound.deployment, modelReads, Option.isSome_some, Bool.or_true, Bool.not_true,
      Bool.false_and, Bool.false_or, Option.map_some, Option.getD_some, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨h.1.1.1.2, h.1.1.1.1.2, h.1.1.2⟩

end Edge.Keep
