import Impl.Edge.Seals
import Edge.Request
import Edge.View
/-
Edge.Seals: a seal names who made a part of an answer. A caller authorized outside the gateway has it
only sealed (Impl/Edge/View.lean), and what it brings back is what a seal opened to
(Impl/Edge/Seals.lean).
-/
namespace Edge.Seals
open Spec Spec.Edge Impl.Edge Impl.Edge.Request Edge.Request

/-! ## An answer -/

/-- A part of a block, whoever made it. -/
def plainPart (x : Json) : Json :=
  match members x with
  | some ms => object (ms.map fun (k, v) => (k, if k = "seal" ∧ v ≠ .null then .bool true else v))
  | none => x

def plainMember (k : String) : Json → Json
  | .str r => if k = "route" ∧ r ≠ "" then .str "route" else .str r
  | .arr is => if k = "parts" then array (is.toList.map plainPart) else .arr is
  | x => x

/-- A block, whatever its route and whoever made its parts. -/
def plain (x : Json) : Json :=
  match members x with
  | some ms => object (ms.map fun (k, v) => (k, plainMember k v))
  | none => x

/-- A choice of an answer, its block so. -/
def plainChoice (x : Json) : Json :=
  match members x with
  | some ms => object (ms.map fun (k, y) => (k, if k = "message" ∨ k = "delta" then
      match members y with
      | some m => object (m.map fun (a, z) => (a, if a = "provant" then plain z else z))
      | none => y
    else y))
  | none => x

/-- The value a client reads of a document, `enc` being the host's cipher. -/
def shownPart (enc : Key → String → String → String) (x : Json) : Json :=
  match sealedPart x with
  | .obj ds => object (ds.map fun (k, d) => (k, match d with
      | .json j => j
      | .seal key head aad p => .str (head ++ enc key aad p)
      | _ => .null))
  | _ => x

theorem distinct_map {ms : Members} (h : Distinct ms) (f : String → Json → Json) :
    Distinct (ms.map fun m => (m.1, f m.1 m.2)) := by
  unfold Distinct at h ⊢
  simpa [List.map_map, Function.comp_def] using h

theorem members_map {x : Json} {ms : Members} (h : members x = some ms) (f : String → Json → Json) :
    members (object (ms.map fun m => (m.1, f m.1 m.2))) = some (ms.map fun m => (m.1, f m.1 m.2)) :=
  members_object (distinct_map (members_distinct h) f)

theorem bareM_map (f : String × Json → Doc) : ∀ ms : Members,
    View.bareM (ms.map fun m => (m.1, f m)) = ms.map fun m => (m.1, View.bare (f m))
  | [] => rfl
  | m :: ms => by simp [View.bareM, bareM_map f ms]

theorem bareI_map (f : Json → Doc) : ∀ xs : List Json, View.bareI (xs.map f) = xs.map fun x => View.bare (f x)
  | [] => rfl
  | x :: xs => by simp [View.bareI, bareI_map f xs]

theorem part_plain (x : Json) : View.bare (sealedPart (plainPart x)) = View.bare (sealedPart x) := by
  cases h : members x with
  | none => simp [plainPart, h]
  | some ms =>
    have e := members_map h fun k v => if k = "seal" ∧ v ≠ .null then .bool true else v
    simp only [plainPart, h, sealedPart, e, View.bare, Doc.obj.injEq]
    rw [bareM_map (fun m => if m.1 = "seal" ∧ m.2 ≠ .null then _ else .json m.2),
      bareM_map (fun m => if m.1 = "seal" ∧ m.2 ≠ .null then _ else .json m.2), List.map_map]
    apply List.map_congr_left
    intro m _
    by_cases hs : m.1 = "seal" ∧ m.2 ≠ .null
    · simp [hs, View.bare]
    · simp [hs]

theorem member_plain (k : String) (x : Json) :
    View.bare (blockMember k (plainMember k x)) = View.bare (blockMember k x) := by
  cases x with
  | str r =>
    by_cases h : k = "route" ∧ r ≠ ""
    · simp [plainMember, blockMember, h, View.bare]
    · simp [plainMember, h]
  | arr is =>
    by_cases h : k = "parts"
    · subst h
      simp only [plainMember, ↓reduceIte, array_eq, blockMember, items_toList, View.bare, Doc.arr.injEq, bareI_map,
        List.map_map]
      exact List.map_congr_left fun x _ => part_plain x
    · simp [plainMember, h]
  | _ => rfl

theorem block_plain {c : Call} (hg : c.guarded = true) (x : Json) :
    View.bare (block c (plain x)) = View.bare (block c x) := by
  cases h : members x with
  | none => simp [plain, h]
  | some ms =>
    simp only [plain, h, block, hg, members_map h plainMember, View.bare, Doc.obj.injEq]
    rw [bareM_map (fun m => blockMember m.1 m.2), bareM_map (fun m => blockMember m.1 m.2), List.map_map]
    exact List.map_congr_left fun m _ => by simp [member_plain]

theorem choice_plain {c : Call} (hg : c.guarded = true) (x : Json) :
    View.bare (choice c (plainChoice x)) = View.bare (choice c x) := by
  cases h : members x with
  | none => simp [plainChoice, h]
  | some ms =>
    have e := members_map h fun k y => if k = "message" ∨ k = "delta" then
      match members y with
      | some m => object (m.map fun (a, z) => (a, if a = "provant" then plain z else z))
      | none => y
      else y
    simp only [plainChoice, h, choice, hg, e, View.bare, Doc.obj.injEq]
    rw [bareM_map (fun m => if m.1 = "message" ∨ m.1 = "delta" then _ else .json m.2),
      bareM_map (fun m => if m.1 = "message" ∨ m.1 = "delta" then _ else .json m.2), List.map_map]
    apply List.map_congr_left
    intro m _
    by_cases hk : m.1 = "message" ∨ m.1 = "delta"
    · simp only [Function.comp_apply, hk, ↓reduceIte, Prod.mk.injEq, true_and]
      cases hm : members m.2 with
      | none => simp [hm]
      | some l =>
        simp only [members_map hm fun a z => if a = "provant" then plain z else z, View.bare, Doc.obj.injEq]
        rw [bareM_map (fun m => if m.1 = "provant" then _ else .json m.2),
          bareM_map (fun m => if m.1 = "provant" then _ else .json m.2), List.map_map]
        apply List.map_congr_left
        intro z _
        by_cases hz : z.1 = "provant"
        · simp [hz, block_plain hg]
        · simp [hz]
    · simp [hk]

/-! ## A request -/

/-- The part has a seal in the clear. -/
def InClear (p : Json) : Prop :=
  ∃ ms v, members p = some ms ∧ get "seal" ms = some v ∧ v ≠ .null ∧ ∀ t, v ≠ .str ("pv-route-v1:" ++ t)

/-- What stands for each value, in their order. -/
def One (R : Json → Json → Prop) (x : Json) (o : Option Json) : Prop := ∃ y, o = some y ∧ R x y

/-- `y` is the part `x` with its seal as `look` has it, and all else as it was. -/
def PartOpen (look : String → Option Json) (x y : Json) : Prop :=
  (Seals.text x = some none ∧ y = x) ∨
  ∃ t w ms out, Seals.text x = some (some t) ∧ look t = some w ∧ members x = some ms ∧ y = object out ∧
    Distinct out ∧ get "seal" out = some w ∧ ∀ k, k ≠ "seal" → get k out = get k ms

/-- `y` is the item `x` with the seals of its parts opened, and all else as it was. -/
def ItemOpen (look : String → Option Json) (x y : Json) : Prop :=
  (Seals.parts x = [] ∧ y = x) ∨
  ∃ ms b out b' ps, members x = some ms ∧ (get "provant" ms).bind members = some b ∧ y = object out ∧
    Distinct out ∧ (∀ k, k ≠ "provant" → get k out = get k ms) ∧ get "provant" out = some (object b') ∧
    Distinct b' ∧ (∀ k, k ≠ "parts" → get k b' = get k b) ∧ get "parts" b' = some (array ps) ∧
    Each (One (PartOpen look)) (Seals.parts x) ps

theorem text_none {p : Json} : Seals.text p = none ↔ InClear p := by
  unfold Seals.text InClear
  cases hm : members p with
  | none => simp
  | some ms =>
    cases hg : get "seal" ms with
    | none => simp [hg]
    | some v =>
      cases v with
      | str s =>
        simp only [Option.bind_some, hg, Option.map_eq_none_iff, routePrefix, cut_none, prefix_iff, not_exists,
          Option.some.injEq, exists_and_left, exists_eq_left', ne_eq, reduceCtorEq, not_false_eq_true, true_and,
          Json.str.injEq]
      | _ => simp [hg]

theorem mapM_each {f : Json → Option Json} {R : Json → Json → Prop} (h : ∀ x y, f x = some y → R x y) :
    ∀ {xs ys : List Json}, xs.mapM f = some ys → Each (One R) xs ys
  | [], ys, e => by simp at e; subst e; exact .nil
  | x :: xs, ys, e => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
    obtain ⟨y, hy, ys, hs, rfl⟩ := e
    exact .send ⟨y, rfl, h x y hy⟩ (mapM_each h hs)

theorem mapM_isSome {α β : Type} {f : α → Option β} : ∀ {xs : List α},
    (xs.mapM f).isSome = true ↔ ∀ x ∈ xs, (f x).isSome = true
  | [] => by simp
  | x :: xs => by
    have := mapM_isSome (f := f) (xs := xs)
    simp only [List.mapM_cons, List.mem_cons, forall_eq_or_imp, ← this]
    cases f x <;> cases xs.mapM f <;> simp

theorem part_open {look : String → Option Json} {x y : Json} (h : Seals.openPart look x = some y) :
    PartOpen look x y := by
  unfold Seals.openPart at h
  split at h
  · cases h
  · next e => cases h; exact .inl ⟨e, rfl⟩
  · next t e =>
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨w, hw, ms, hm, rfl⟩ := h
    exact .inr ⟨t, w, ms, _, e, hw, hm, rfl, distinct_put (members_distinct hm), by simp [get_put],
      fun k hk => by simp [get_put, hk]⟩

theorem item_open {look : String → Option Json} {x y : Json} (h : Seals.openItem look x = some y) :
    ItemOpen look x y := by
  unfold Seals.openItem at h
  split at h
  · next e => cases h; exact .inl ⟨by simpa using e, rfl⟩
  · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨ms, hm, b, hb, ps, hp, rfl⟩ := h
    have hd : Distinct b := let ⟨_, _, hj⟩ := hb; members_distinct hj
    have hb := Option.bind_eq_some_iff.mpr hb
    exact .inr ⟨ms, b, _, _, ps, hm, hb, rfl, distinct_put (members_distinct hm),
      fun k hk => by simp [get_put, hk], by simp [get_put]; rfl, distinct_put hd,
      fun k hk => by simp [get_put, hk], by simp [get_put], mapM_each (fun _ _ => part_open) hp⟩

/-- An item opens when each of its seals does. -/
theorem item_opens {look : String → Option Json} {x : Json} : (Seals.openItem look x).isSome = true ↔
    ∀ p ∈ Seals.parts x, ∃ o, Seals.text p = some o ∧ ∀ t ∈ o, (look t).isSome = true := by
  have part : ∀ p, (Seals.openPart look p).isSome = true ↔
      ∃ o, Seals.text p = some o ∧ ∀ t ∈ o, (look t).isSome = true := by
    intro p
    unfold Seals.openPart
    cases h : Seals.text p with
    | none => simp
    | some o =>
      cases o with
      | none => simp
      | some t =>
        have : (members p).isSome = true := by
          unfold Seals.text at h
          cases hm : members p with
          | none => simp [hm] at h
          | some _ => rfl
        obtain ⟨ms, hm⟩ := Option.isSome_iff_exists.mp this
        cases hl : look t <;> simp [hm, hl]
  simp only [← part]
  unfold Seals.openItem
  by_cases e : Seals.parts x = []
  · simp [e]
  · have : ∃ ms b, members x = some ms ∧ (get "provant" ms).bind members = some b := by
      unfold Seals.parts at e
      cases hm : members x with
      | none => simp [hm] at e
      | some ms =>
        cases hb : (get "provant" ms).bind members with
        | none => simp [hm, hb] at e
        | some b => exact ⟨ms, b, rfl, hb⟩
    obtain ⟨ms, b, hm, hb⟩ := this
    have e' : (Seals.parts x).isEmpty = false := by simpa using e
    simp only [e', Bool.false_eq_true, ↓reduceIte, hm, hb, Option.bind_some, Option.isSome_map, mapM_isSome]

theorem open_in {look : String → Option Json} {k : String} {r out : Members} (hr : Distinct r)
    (h : Seals.openIn look k r = some out) : Distinct out ∧ (∀ j, j ≠ k → get j out = get j r) ∧
    Each (One (ItemOpen look)) (elems k r) (elems k out) := by
  unfold Seals.openIn at h
  split at h
  · next is e =>
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨xs, hx, rfl⟩ := h
    refine ⟨distinct_put hr, fun j hj => by simp [get_put, hj], ?_⟩
    have h1 : elems k r = is.toList := by simp [elems, listOf, e]
    have h2 : elems k (put k (array xs) r) = xs := by simp [elems, listOf, get_put, array_eq, items_toList]
    rw [h1, h2]
    exact mapM_each (fun _ _ => item_open) hx
  · next e =>
    cases h
    refine ⟨hr, fun _ _ => rfl, ?_⟩
    have : elems k r = [] := by
      simp only [elems, listOf]
      rfl
    rw [this]
    exact .nil

theorem opens_in {look : String → Option Json} {k : String} {r : Members} : (Seals.openIn look k r).isSome = true ↔
    ∀ x ∈ elems k r, (Seals.openItem look x).isSome = true := by
  unfold Seals.openIn elems listOf
  split
  · next is e => simp [e, mapM_isSome]
  · next e =>
    simp [Json.Items.toList]

/-- The seals of a request are in the parts of its items. -/
def partsOf (r : Members) : List Json := Seals.lists.flatMap fun k => (elems k r).flatMap Seals.parts

theorem texts_none {r : Members} : Seals.texts r = none ↔ ∃ p ∈ partsOf r, InClear p := by
  have : ((partsOf r).mapM Seals.text).isSome = false ↔ ∃ p ∈ partsOf r, InClear p := by
    rw [← Bool.not_eq_true, mapM_isSome]
    simp only [← text_none, Classical.not_forall, Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none,
      exists_prop]
  rw [← this]
  simp only [Seals.texts, partsOf, elems, Option.map_eq_none_iff, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none]

theorem mapM_mem {α β : Type} {f : α → Option β} : ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys →
    ∀ y, y ∈ ys ↔ ∃ x ∈ xs, f x = some y
  | [], ys, h => by simp at h; subst h; simp
  | x :: xs, ys, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨z, hz, zs, hs, rfl⟩ := h
    intro y
    simp only [List.mem_cons, mapM_mem hs y, exists_eq_or_imp, hz, Option.some.injEq]
    exact or_congr_left eq_comm

theorem texts_mem {r : Members} {ts : List String} (h : Seals.texts r = some ts) (t : String) :
    t ∈ ts ↔ ∃ p ∈ partsOf r, Seals.text p = some (some t) := by
  simp only [Seals.texts, Option.map_eq_some_iff] at h
  obtain ⟨os, h, rfl⟩ := h
  simp only [List.mem_filterMap, id_eq, exists_eq_right, mapM_mem h, partsOf, elems]

theorem texts_some {r : Members} {ts : List String} (h : Seals.texts r = some ts) {p : Json} (hp : p ∈ partsOf r) :
    ∃ o, Seals.text p = some o := by
  cases e : Seals.text p with
  | some o => exact ⟨o, rfl⟩
  | none =>
    have := texts_none.mpr ⟨p, hp, text_none.mp e⟩
    rw [h] at this; cases this

/-! ### What the host opened -/

theorem table_mem {t : String} {w : Json} : ∀ (vs : List (String × Json)) (m : Std.HashMap String Json),
    (vs.foldl (fun m v => m.insert v.1 v.2) m)[t]? = some w → (t, w) ∈ vs ∨ m[t]? = some w
  | [], _, h => .inr h
  | v :: vs, m, h => by
    rcases table_mem vs _ h with h | h
    · exact .inl (List.mem_cons_of_mem _ h)
    · rw [Std.HashMap.getElem?_insert] at h
      split at h
      · next e =>
        simp only [Option.some.injEq] at h
        exact .inl (by rw [← h, ← eq_of_beq e]; exact List.mem_cons_self ..)
      · exact .inr h

theorem table_has {t : String} : ∀ (vs : List (String × Json)) (m : Std.HashMap String Json),
    (∃ w, (t, w) ∈ vs) ∨ m[t]?.isSome = true → ((vs.foldl (fun m v => m.insert v.1 v.2) m)[t]?).isSome = true
  | [], _, h => by simpa using h
  | v :: vs, m, h => by
    refine table_has vs _ ?_
    rw [Std.HashMap.getElem?_insert]
    by_cases e : v.1 == t
    · simp [e]
    · rcases h with ⟨w, h⟩ | h
      · rcases List.mem_cons.mp h with h | h
        · exact absurd (by rw [← h]; exact beq_self_eq_true t) e
        · exact .inl ⟨w, h⟩
      · simp [e, h]

/-- The values are the texts' in order, and what each opened to reads as its value. -/
theorem values_some {read : String → Option Json} {ts : List String} {os : List (Option String)} :
    (Seals.values read ts os).isSome = true ↔
      ∃ ps : List String, ps.length = ts.length ∧ ps.map some <+: os ∧ ∀ p ∈ ps, (read p).isSome = true := by
  unfold Seals.values
  have key : ∀ (ts : List String) (os : List (Option String)), ts.length ≤ os.length →
      (((ts.zip os).mapM fun (x : String × Option String) => (x.2.bind read).map (x.1, ·)).isSome = true ↔
        ∃ ps : List String, ps.length = ts.length ∧ ps.map some <+: os ∧ ∀ p ∈ ps, (read p).isSome = true) := by
    intro ts
    induction ts with
    | nil => intro os _; simp only [List.zip_nil_left, List.mapM_nil]; exact ⟨fun _ => ⟨[], by simp⟩, fun _ => rfl⟩
    | cons t ts ih =>
      intro os hl
      cases os with
      | nil => simp at hl
      | cons o os =>
        have ih := ih os (by simpa using hl)
        rw [mapM_isSome] at ih ⊢
        simp only [List.zip_cons_cons, List.mem_cons, forall_eq_or_imp, ih]
        constructor
        · rintro ⟨h, ps, l, pre, ok⟩
          cases o with
          | none => simp at h
          | some p =>
            refine ⟨p :: ps, by simp [l], by simpa using pre, ?_⟩
            simp only [List.mem_cons, forall_eq_or_imp]
            exact ⟨by simpa using h, ok⟩
        · rintro ⟨ps, l, pre, ok⟩
          cases ps with
          | nil => simp at l
          | cons p ps =>
            simp only [List.map_cons, List.cons_prefix_cons] at pre
            obtain ⟨rfl, pre⟩ := pre
            simp only [List.mem_cons, forall_eq_or_imp] at ok
            exact ⟨by simpa using ok.1, ps, by simpa using l, pre, ok.2⟩
  split
  · next h =>
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_exists, not_and]
    intro ps l pre
    have := pre.length_le
    simp only [List.length_map] at this
    omega
  · next h => exact key ts os (Nat.not_lt.mp h)

theorem values_mem {read : String → Option Json} {ts : List String} {os : List (Option String)}
    {vs : List (String × Json)} (h : Seals.values read ts os = some vs) :
    (∀ t ∈ ts, ∃ w, (t, w) ∈ vs) ∧ ∀ t w, (t, w) ∈ vs → ∃ p, (t, some p) ∈ ts.zip os ∧ read p = some w := by
  unfold Seals.values at h
  split at h
  · cases h
  · next l =>
    have mem := mapM_mem h
    have some_ := mapM_isSome.mp (Option.isSome_iff_exists.mpr ⟨_, h⟩)
    constructor
    · intro t ht
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
      have hz : (ts[i], os[i]'(by omega)) ∈ ts.zip os := by
        rw [List.mem_iff_getElem]
        exact ⟨i, by simp; omega, by simp⟩
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (some_ _ hz)
      obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hy
      exact ⟨w, (mem _).mpr ⟨_, hz, hy⟩⟩
    · intro t w hm
      obtain ⟨⟨t', o⟩, hz, hx⟩ := (mem _).mp hm
      simp only [Option.map_eq_some_iff, Prod.mk.injEq, Option.bind_eq_some_iff] at hx
      obtain ⟨w', ⟨p, rfl, hp⟩, rfl, rfl⟩ := hx
      exact ⟨p, hz, hp⟩

/-! ### The whole request -/

theorem parts_object {x : Members} (hd : Distinct x) {v : Json} {m : Members} (hv : members v = some m)
    (h : ((get "provant" x).bind members).bind (get "parts") = ((get "provant" m).bind members).bind (get "parts")) :
    Seals.parts (object x) = Seals.parts v := by
  simp only [Seals.parts, members_object hd, hv, Option.bind_some, h]

/-- The routes are opened without a look at the seals. -/
theorem parts_continued {os : List (Impl.Edge.Sealed × Option String)} {v x : Json}
    (h : Continues os v (some x)) : Seals.parts x = Seals.parts v := by
  cases h with
  | other _ => rfl
  | @item m x hv h =>
    refine parts_object h.distinct hv ?_
    cases hb : (get "provant" m).bind members with
    | none => rw [h.none hb, hb]
    | some b =>
      obtain ⟨b', e, hd, rest, -⟩ := h.block b hb
      rw [e, Option.bind_some, members_object hd, Option.bind_some, Option.bind_some, rest "parts" (by decide)]

theorem parts_each {os : List (Impl.Edge.Sealed × Option String)} {vs xs : List Json}
    (h : Each (Continues os) vs xs) : xs.flatMap Seals.parts = vs.flatMap Seals.parts := by
  induction h with
  | nil => rfl
  | drop h => cases h
  | send h _ ih => simp only [List.flatMap_cons, ih, parts_continued h]

theorem parts_routes {r mid : Members} {os : List (Option String)} (h : routeOpen r os = some mid) :
    partsOf mid = partsOf (uniq r) := by
  obtain ⟨ss, ps, hs, -⟩ := (Request.correct.opens r os).mp (by simp [h])
  have := (Request.correct.continued r os ss mid hs h).2.2
  simp only [partsOf, Seals.lists, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    parts_each (this "messages" (by simp)), parts_each (this "input" (by simp))]

theorem elems_congr {k : String} {xs ys : Members} (h : get k xs = get k ys) : elems k xs = elems k ys := by
  simp only [elems, listOf, h]

theorem opened_spec {look : String → Option Json} {r out : Members} (hr : Distinct r)
    (h : Seals.opened look r = some out) : Distinct out ∧
    (∀ k, k ∉ ["messages", "input"] → get k out = get k r) ∧
    ∀ k ∈ ["messages", "input"], Each (One (ItemOpen look)) (elems k r) (elems k out) := by
  simp only [Seals.opened, Option.bind_eq_some_iff] at h
  obtain ⟨m, h1, h2⟩ := h
  obtain ⟨d1, r1, e1⟩ := open_in hr h1
  obtain ⟨d2, r2, e2⟩ := open_in d1 h2
  refine ⟨d2, fun k hk => ?_, fun k hk => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
    rw [r2 k hk.2, r1 k hk.1]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · rw [elems_congr (r2 "messages" (by decide))]; exact e1
    · rw [← elems_congr (r1 "input" (by decide))]; exact e2

theorem opened_some {look : String → Option Json} {r : Members} : (Seals.opened look r).isSome = true ↔
    ∀ p ∈ partsOf r, ∃ o, Seals.text p = some o ∧ ∀ t ∈ o, (look t).isSome = true := by
  have split : (Seals.opened look r).isSome = true ↔
      (∀ x ∈ elems "messages" r, (Seals.openItem look x).isSome = true) ∧
      ∀ x ∈ elems "input" r, (Seals.openItem look x).isSome = true := by
    unfold Seals.opened
    cases h : Seals.openIn look "messages" r with
    | none =>
      have := opens_in (look := look) (k := "messages") (r := r)
      rw [h] at this
      simp only [Option.bind_none, Option.isSome_none, Bool.false_eq_true, false_iff, not_and]
      intro a; exact absurd (this.mpr a) (by simp)
    | some m =>
      have first := opens_in.mp (show (Seals.openIn look "messages" r).isSome = true by simp [h])
      rw [Option.bind_some, opens_in]
      have : elems "input" m = elems "input" r := by
        unfold Seals.openIn at h
        split at h
        · simp only [Option.map_eq_some_iff] at h
          obtain ⟨xs, -, rfl⟩ := h
          exact elems_congr (by simp [get_put])
        · cases h; rfl
      rw [this]
      exact ⟨fun h => ⟨first, h⟩, fun h => h.2⟩
  rw [split]
  simp only [item_opens, partsOf, Seals.lists, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append,
    List.mem_flatMap]
  constructor
  · rintro ⟨h1, h2⟩ p (⟨x, hx, hp⟩ | ⟨x, hx, hp⟩)
    · exact h1 x hx p hp
    · exact h2 x hx p hp
  · intro h
    exact ⟨fun x hx p hp => h p (.inl ⟨x, hx, hp⟩), fun x hx p hp => h p (.inr ⟨x, hx, hp⟩)⟩

/-- What a request's state opened to, step by step. -/
theorem open_inv {r out : Members} {os : List (Option String)} {read : String → Option Json}
    (h : stateOpen r os read = some out) : ∃ rs ts vs mid, routeSlots r = some rs ∧ Seals.texts (uniq r) = some ts ∧
      Seals.values read ts (os.drop rs.length) = some vs ∧ routeOpen r (os.take rs.length) = some mid ∧
      Seals.opened (fun t => (Seals.table vs)[t]?) mid = some out := by
  simp only [stateOpen, Option.bind_eq_some_iff] at h
  obtain ⟨rs, hr, ts, ht, vs, hv, mid, hm, ho⟩ := h
  exact ⟨rs, ts, vs, mid, hr, ht, hv, hm, ho⟩

theorem slots_none {r : Members} : stateSlots r = none ↔
    routeSlots r = none ∨ ∃ p ∈ partsOf (uniq r), InClear p := by
  rw [← texts_none]
  unfold stateSlots
  cases routeSlots r <;> cases Seals.texts (uniq r) <;> simp

theorem open_some {r : Members} {os : List (Option String)} {read : String → Option Json} :
    (stateOpen r os read).isSome = true ↔ ∃ rs ts, ∃ ps qs : List String, routeSlots r = some rs ∧ Seals.texts (uniq r) = some ts ∧
      ps.length = rs.length ∧ qs.length = ts.length ∧ (ps ++ qs).map some <+: os ∧
      ∀ q ∈ qs, (read q).isSome = true := by
  constructor
  · intro h
    obtain ⟨out, h⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨rs, ts, vs, mid, hr, ht, hv, hm, -⟩ := open_inv h
    obtain ⟨ss, ps, hs, l, pre⟩ := (Request.correct.opens r _).mp (by rw [hm]; rfl)
    obtain rfl : rs = ss := by rw [hr] at hs; exact Option.some.inj hs
    obtain ⟨qs, m, qre, ok⟩ := values_some.mp (by rw [hv]; rfl)
    refine ⟨rs, ts, ps, qs, hr, ht, l, m, ?_, ok⟩
    have e : os.take rs.length = ps.map some := by
      refine (List.IsPrefix.eq_of_length_le pre ?_).symm
      simp only [List.length_take, List.length_map, l]; omega
    rw [List.map_append, ← e]
    conv => rhs; rw [← List.take_append_drop rs.length os]
    exact (List.prefix_append_right_inj _).mpr qre
  · rintro ⟨rs, ts, ps, qs, hr, ht, l, m, ⟨tail, rfl⟩, ok⟩
    have e1 : (((ps ++ qs).map some) ++ tail).take rs.length = ps.map some := by
      rw [List.map_append, List.append_assoc, List.take_append_of_le_length (by simp [l]), List.take_of_length_le (by simp [l])]
    have e2 : (((ps ++ qs).map some) ++ tail).drop rs.length = qs.map some ++ tail := by
      rw [List.map_append, List.append_assoc, List.drop_append_of_le_length (by simp [l]), List.drop_of_length_le (by simp [l]), List.nil_append]
    obtain ⟨vs, hv⟩ := Option.isSome_iff_exists.mp
      (values_some.mpr ⟨qs, m, List.prefix_append _ tail, ok⟩ : (Seals.values read ts (qs.map some ++ tail)).isSome = true)
    obtain ⟨mid, hm⟩ := Option.isSome_iff_exists.mp
      ((Request.correct.opens r (ps.map some)).mpr ⟨rs, ps, hr, l, List.prefix_refl _⟩)
    simp only [stateOpen, hr, ht, Option.bind_some, e1, e2, hv, hm]
    refine opened_some.mpr fun p hp => ?_
    rw [parts_routes hm] at hp
    obtain ⟨o, ho⟩ := texts_some ht hp
    refine ⟨o, ho, fun t h => ?_⟩
    obtain rfl : o = some t := h
    exact table_has vs ∅ (.inl ((values_mem hv).1 t ((texts_mem ht t).mpr ⟨p, hp, ho⟩)))

/-! ## There and back -/

theorem get_map (f : String → Json → Json) (k : String) : ∀ ms : Members,
    get k (ms.map fun m => (m.1, f m.1 m.2)) = (get k ms).map (f k)
  | [] => rfl
  | (a, v) :: ms => by
    simp only [List.map_cons, get_cons, get_map f k ms]
    split
    · next h => subst h; rfl
    · rfl

theorem shown_part (enc : Key → String → String → String) {p : Json} {ms : Members} (h : members p = some ms) :
    shownPart enc p = object (ms.map fun m => (m.1, if m.1 = "seal" ∧ m.2 ≠ .null then
      .str (routeHead ++ enc .route "seal" (Impl.Json.run "" [.val m.2])) else m.2)) := by
  simp only [shownPart, sealedPart, h, List.map_map]
  congr 1
  apply List.map_congr_left
  intro m _
  by_cases hs : m.1 = "seal" ∧ m.2 ≠ .null <;> simp [hs]

theorem part_returned {enc : Key → String → String → String} {look : String → Option Json} {p v w : Json}
    {ms : Members} (hm : members p = some ms) (hv : get "seal" ms = some v) (hn : v ≠ .null)
    (h : look (enc .route "seal" (Impl.Json.run "" [.val v])) = some w) :
    ∃ out, Seals.openPart look (shownPart enc p) = some (object out) ∧ get "seal" out = some w ∧
      ∀ k, k ≠ "seal" → get k out = get k ms := by
  let f : String → Json → Json := fun k x => if k = "seal" ∧ x ≠ .null then
    .str (routeHead ++ enc .route "seal" (Impl.Json.run "" [.val x])) else x
  have e : members (shownPart enc p) = some (ms.map fun m => (m.1, f m.1 m.2)) := by
    rw [shown_part enc hm]; exact members_map hm f
  have t : Seals.text (shownPart enc p) = some (some (enc .route "seal" (Impl.Json.run "" [.val v]))) := by
    have : get "seal" (ms.map fun m => (m.1, f m.1 m.2)) =
        some (.str (routeHead ++ enc .route "seal" (Impl.Json.run "" [.val v]))) := by
      rw [get_map, hv]; simp [f, hn]
    simp only [Seals.text, e, Option.bind_some, this]
    rw [cut_iff.mpr (show routeHead ++ _ = routePrefix ++ _ from rfl)]
    rfl
  refine ⟨put "seal" w (ms.map fun m => (m.1, f m.1 m.2)), ?_, by simp [get_put], fun k hk => ?_⟩
  · simp only [Seals.openPart, t, h, e, Option.bind_some, Option.map_some]
  · rw [get_put, if_neg hk, get_map]
    cases get k ms <;> simp [f, hk]

/-- The laws, of the functions that run. `r` is a client's request, `os` what the host opened of its
state in the order listed. -/
structure Correct : Prop where
  /-- What a caller authorized elsewhere reads of a block does not tell its route nor who made its parts:
  but for what is sealed it is the same whatever they are. -/
  block : ∀ c x, c.guarded = true → View.bare (Impl.Edge.block c (plain x)) = View.bare (Impl.Edge.block c x)
  /-- And so is what it reads of a choice of a chat answer, whole or in a stream. -/
  choice : ∀ c x, c.guarded = true →
    View.bare (Impl.Edge.choice c (plainChoice x)) = View.bare (Impl.Edge.choice c x)
  /-- A seal in the clear refuses the request, as other state of the gateway does. -/
  clear : ∀ r, stateSlots r = none ↔ routeSlots r = none ∨ ∃ p ∈ partsOf (uniq r), InClear p
  /-- The host is given the routes and blocks, then the seals, and no other text. -/
  listed : ∀ r ss, stateSlots r = some ss → ∃ rs, ∃ ts : List String, routeSlots r = some rs ∧
    ss = rs ++ ts.map (⟨.route, "seal", ·⟩) ∧ ∀ t, t ∈ ts ↔ ∃ p ∈ partsOf (uniq r), Seals.text p = some (some t)
  /-- A request is accepted when all its state opened, the seals to values, and only then. -/
  opens : ∀ r os read, (stateOpen r os read).isSome = true ↔ ∃ rs ts, ∃ ps qs : List String,
    routeSlots r = some rs ∧ Seals.texts (uniq r) = some ts ∧ ps.length = rs.length ∧ qs.length = ts.length ∧
      (ps ++ qs).map some <+: os ∧ ∀ q ∈ qs, (read q).isSome = true
  /-- With its routes and blocks opened as `routeOpen` does, each seal is what the host opened of it, and
  all else is as it was. -/
  opened : ∀ r os read out, stateOpen r os read = some out → ∃ rs ts mid, ∃ look : String → Option Json,
    routeSlots r = some rs ∧ Seals.texts (uniq r) = some ts ∧ routeOpen r (os.take rs.length) = some mid ∧
      (∀ t w, look t = some w → ∃ p, (t, some p) ∈ ts.zip (os.drop rs.length) ∧ read p = some w) ∧
      Distinct out ∧ (∀ k, k ∉ ["messages", "input"] → get k out = get k mid) ∧
      ∀ k ∈ ["messages", "input"], Each (One (ItemOpen look)) (elems k mid) (elems k out)
  /-- A part that comes back as the client read it is the one that was sent, with its seal. -/
  returned : ∀ enc look p ms v w, members p = some ms → get "seal" ms = some v → v ≠ .null →
    look (enc .route "seal" (Impl.Json.run "" [.val v])) = some w →
    ∃ out, Seals.openPart look (shownPart enc p) = some (object out) ∧ get "seal" out = some w ∧
      ∀ k, k ≠ "seal" → get k out = get k ms

theorem correct : Edge.Seals.Correct where
  block _ x h := block_plain h x
  choice _ x h := choice_plain h x
  clear _ := slots_none
  listed r ss h := by
    simp only [stateSlots, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨rs, hr, ts, ht, rfl⟩ := h
    exact ⟨rs, ts, hr, rfl, texts_mem ht⟩
  opens _ _ _ := open_some
  opened r os read out h := by
    obtain ⟨rs, ts, vs, mid, hr, ht, hv, hm, ho⟩ := open_inv h
    obtain ⟨d, rest, each⟩ := opened_spec ((Request.correct.continued r _ rs mid hr hm).1) ho
    refine ⟨rs, ts, mid, _, hr, ht, hm, fun t w hw => ?_, d, rest, each⟩
    rcases table_mem vs ∅ hw with h | h
    · exact (values_mem hv).2 t w h
    · simp at h
  returned _ _ _ _ _ _ hm hv hn h := part_returned hm hv hn h

end Edge.Seals
