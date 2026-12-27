import Impl.Limits.Fields
/-
The checks of the supplied values against what a stored value is.
-/
namespace Limits
open Spec Spec.Limits Impl.Limits

theorem field_iff (s : String) : field s = true ↔ Field s := by
  simp [field, Field]

theorem labelName_iff (s : String) : labelName s = true ↔ LabelName s := by
  simp [labelName, LabelName, or_assoc, and_assoc]

theorem fits_iff (u : Use) (s : String) : fits u s = true ↔ Fits u s := by
  cases u <;> simp [fits, Fits, field_iff, labelName_iff, and_assoc]

theorem stored_iff (v : Option String) : v.any field = true ↔ Stored v := by
  simp [Stored, Option.any_eq_true, field_iff]

/-- The answer of a check is something wrong, and there is none when nothing is. -/
def Tells (a : Option Refusal) (W : Refusal → Prop) : Prop :=
  (∀ b, a = some b → W b) ∧ (a = none → ∀ b, ¬W b)

theorem Tells.none {W : Refusal → Prop} (h : ∀ b, ¬W b) : Tells none W := ⟨by simp, fun _ => h⟩

theorem Tells.some {W : Refusal → Prop} {b : Refusal} (h : W b) : Tells (some b) W :=
  ⟨fun _ e => Option.some.inj e ▸ h, by simp⟩

theorem Tells.congr {a : Option Refusal} {V W : Refusal → Prop} (h : Tells a V) (e : ∀ b, V b ↔ W b) :
    Tells a W := ⟨fun b hb => (e b).mp (h.1 b hb), fun hn b hw => h.2 hn b ((e b).mpr hw)⟩

theorem Tells.first {α : Type} {f : α → Option Refusal} {W : α → Refusal → Prop} (h : ∀ a, Tells (f a) (W a))
    (l : List α) : Tells (l.findSome? f) fun b => ∃ a ∈ l, W a b := by
  constructor
  · intro b hb
    obtain ⟨a, ha, hf⟩ := List.exists_of_findSome?_eq_some hb
    exact ⟨a, ha, (h a).1 b hf⟩
  · rintro hn b ⟨a, ha, hw⟩
    exact (h a).2 (List.findSome?_eq_none_iff.mp hn a ha) b hw

theorem labelled_tells (p : Option String) (n s : String) (v : Option String) :
    Tells (labelled p n s v) (BadLabel p n s v) := by
  unfold labelled
  split
  · rename_i h
    exact .some (.inl ⟨by simpa [← labelName_iff] using h, rfl⟩)
  · rename_i h
    have name : LabelName n := by simpa [← labelName_iff] using h
    split
    · rename_i h
      have value : ¬Stored v := fun ok => by rw [(stored_iff v).mpr ok] at h; cases h
      exact .some (.inr ⟨name, value, rfl⟩)
    · rename_i h
      have value : Stored v := (stored_iff v).mp (by simpa using h)
      exact .none fun b hb => hb.elim (fun x => x.1 name) fun x => x.2.1 value

theorem loose_iff (t : Limits.Tool) :
    loose t = true ↔ t.type = some (.str "function") ∧ ∃ v, t.strict = some v ∧ v.bool? = none := by
  have type : (t.type.bind Json.str? == some "function") = true ↔ t.type = some (.str "function") := by
    rcases t.type with _ | (_ | _ | _ | _ | _ | _ | _) <;> simp [Json.str?]
  simp [loose, type, Option.any_eq_true]

theorem strict_tells (r : Request) : Tells (strict r) (Wrong r · 2) := by
  constructor
  · intro b hb
    obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp hb
    obtain ⟨lt, ht, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hi
    obtain ⟨type, v, hv, bad⟩ := (loose_iff _).mp ht
    exact ⟨i, _, v, List.getElem?_eq_getElem lt, type, hv, bad, rfl⟩
  · rintro hn b ⟨i, t, v, ht, type, hv, bad, -⟩
    have := List.findIdx?_eq_none_iff.mp (Option.map_eq_none_iff.mp hn) t (List.mem_of_getElem? ht)
    rw [(loose_iff t).mpr ⟨type, v, hv, bad⟩] at this
    cases this

theorem ident_tells (r : Request) (code name : String) :
    Tells (ident code name r) fun b => Bad r name ∧ b = unstored code name none := by
  have bad : (r.headers.any fun h => h.1.toLower == name.toLower && !h.2.any field) = true ↔ Bad r name := by
    simp only [Bad, ← stored_iff]
    simp
  unfold ident
  split
  · exact .some ⟨bad.mp ‹_›, rfl⟩
  · exact .none fun b h => absurd (bad.mpr h.1) ‹_›

theorem metadataBytes_tells (r : Request) : Tells (metadataBytes r) (Wrong r · 0) := by
  unfold metadataBytes
  split
  · exact .some ⟨‹_›, rfl⟩
  · exact .none fun b h => absurd h.1 ‹_›

theorem userBytes_tells (r : Request) : Tells (userBytes r) (Wrong r · 1) := by
  unfold userBytes
  split
  · exact .some ⟨‹_›, rfl⟩
  · exact .none fun b h => absurd h.1 ‹_›

theorem metadata_tells (r : Request) : Tells (metadata r) (Wrong r · 3) := by
  unfold metadata
  split
  · exact .some (.inl ⟨‹_›, rfl⟩)
  · rename_i ls e
    have each : ∀ l : String × String, Tells (labelled (some "metadata") l.1 l.1 (some l.2))
        (BadLabel (some "metadata") l.1 l.1 (some l.2)) := fun l => labelled_tells _ _ _ _
    refine (Tells.first each ls).congr fun b => ?_
    simp only [Wrong, e, reduceCtorEq, false_and, false_or, Member.given.injEq, exists_eq_left']
  · rename_i h1 h2
    refine .none fun b h => ?_
    rcases h with h | ⟨ls, h, -⟩
    · exact h1 h.1
    · exact h2 ls h

theorem labels_tells (r : Request) : Tells (labels r) (Wrong r · 4) := by
  have each : ∀ h : String × Option String, Tells ((labelOf h.1).bind fun n => labelled none n n.toLower h.2)
      fun b => ∃ n, labelOf h.1 = some n ∧ BadLabel none n n.toLower h.2 b := by
    intro h
    cases labelOf h.1 with
    | none => exact .none (by simp)
    | some n => exact (labelled_tells none n n.toLower h.2).congr (by simp)
  exact Tells.first each r.headers

theorem user_tells (r : Request) : Tells (user r) (Wrong r · 5) := by
  unfold user
  split
  · exact .some ⟨.inl ‹_›, rfl⟩
  · rename_i u e
    split
    · rename_i ok
      refine .none fun b h => ?_
      simp [Wrong, e, (field_iff u).mp ok] at h
    · rename_i bad
      exact .some ⟨.inr ⟨u, e, fun ok => bad ((field_iff u).mpr ok)⟩, rfl⟩
  · rename_i h1 h2
    refine .none fun b h => ?_
    rcases h.1 with h | ⟨u, h, -⟩
    · exact h1 h
    · exact h2 u h

/-- Each check looks for what is wrong at its place. -/
theorem checks_tell (r : Request) : ∀ k (h : k < checks.length), Tells (checks[k] r) (Wrong r · k)
  | 0, _ => metadataBytes_tells r
  | 1, _ => userBytes_tells r
  | 2, _ => strict_tells r
  | 3, _ => metadata_tells r
  | 4, _ => labels_tells r
  | 5, _ => user_tells r
  | 6, _ => ident_tells r _ _
  | 7, _ => ident_tells r _ _
  | 8, _ => ident_tells r _ _
  | n + 9, h => absurd h (by simp [checks])

theorem wrong_lt {r : Request} {b : Refusal} : ∀ {k}, Wrong r b k → k < checks.length
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ => by simp [checks]
  | _ + 9, h => h.elim

theorem accepted (r : Request) : check r = none ↔ ∀ b k, ¬Wrong r b k := by
  unfold check
  rw [List.findSome?_eq_none_iff]
  constructor
  · intro h b k w
    exact (checks_tell r k (wrong_lt w)).2 (h _ (List.getElem_mem _)) b w
  · intro h c hc
    obtain ⟨k, lt, rfl⟩ := List.getElem_of_mem hc
    cases e : checks[k] r with
    | none => rfl
    | some b => exact absurd ((checks_tell r k lt).1 b e) (h b k)

theorem refused (r : Request) (b : Refusal) (h : check r = some b) :
    ∃ k, Wrong r b k ∧ ∀ j, j < k → ∀ c, ¬Wrong r c j := by
  obtain ⟨before, c, after, e, hc, none⟩ := List.findSome?_eq_some_iff.mp h
  have lt : before.length < checks.length := by simp [e]
  refine ⟨before.length, (checks_tell r _ lt).1 b ?_, fun j hj c w => (checks_tell r j (wrong_lt w)).2 ?_ c w⟩
  · have : checks[before.length] = c := by rw [List.getElem_of_eq e]; simp
    rw [this]; exact hc
  · rw [List.getElem_of_eq e, List.getElem_append_left hj]
    exact none _ (List.getElem_mem _)

/-- What an accepted request supplies may be stored. -/
theorem supplied (r : Request) (h : check r = none) :
    (∀ ls, r.metadata = .given ls → ∀ l ∈ ls, LabelName l.1 ∧ Field l.2) ∧
    (∀ u, r.user = .given u → Field u) ∧
    ∀ h ∈ r.headers, (∀ n, labelOf h.1 = some n → LabelName n ∧ Stored h.2) ∧
      ∀ name ∈ ["X-User-Id", "X-Request-Id", "Idempotency-Key"], h.1.toLower = name.toLower → Stored h.2 := by
  have no := (accepted r).mp h
  have label : ∀ {p n s v}, (∀ b, ¬BadLabel p n s v b) → LabelName n ∧ Stored v := by
    intro p n s v none
    have name : LabelName n := Classical.byContradiction fun bad => none _ (.inl ⟨bad, rfl⟩)
    exact ⟨name, Classical.byContradiction fun bad => none _ (.inr ⟨name, bad, rfl⟩)⟩
  refine ⟨fun ls e l hl => ?_, fun u e => ?_, fun x hx => ⟨fun n e => ?_, ?_⟩⟩
  · obtain ⟨name, _, h, value⟩ := label fun b bad => no b 3 (.inr ⟨ls, e, l, hl, bad⟩)
    cases h
    exact ⟨name, value⟩
  · exact Classical.byContradiction fun bad => no _ 5 ⟨.inr ⟨u, e, bad⟩, rfl⟩
  · exact label fun b bad => no b 4 ⟨x, hx, n, e, bad⟩
  · intro name hn e
    refine Classical.byContradiction fun bad => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl
    · exact no _ 6 ⟨⟨x, hx, e, bad⟩, rfl⟩
    · exact no _ 7 ⟨⟨x, hx, e, bad⟩, rfl⟩
    · exact no _ 8 ⟨⟨x, hx, e, bad⟩, rfl⟩

end Limits
