import Edge.Scrub.Text
/-
The JSON values Impl/Edge/Scrub.lean cleans: every text in them, an operator's literal, the one shape
of an error answer and the error events of a stream. Edge/Scrub.lean states the laws.
-/
namespace Edge.Scrub
open Spec Spec.Edge Impl.Edge Impl.Edge.Scrub

/-- `s` is a string value somewhere in the value. -/
inductive Text (s : String) : Json → Prop where
  | here : Text s (.str s)
  | item {is : Json.Items} {j : Json} : j ∈ is.toList → Text s j → Text s (.arr is)
  | member {ms : Json.Members} {k : String} {j : Json} : (k, j) ∈ ms.toList → Text s j → Text s (.obj ms)

/-- `k` is the name of a member somewhere in the value. -/
inductive Name (k : String) : Json → Prop where
  | here {ms : Json.Members} {j : Json} : (k, j) ∈ ms.toList → Name k (.obj ms)
  | item {is : Json.Items} {j : Json} : j ∈ is.toList → Name k j → Name k (.arr is)
  | member {ms : Json.Members} {n : String} {j : Json} : (n, j) ∈ ms.toList → Name k j → Name k (.obj ms)

/-! ## Members -/

theorem ofList_toList : ∀ is : Json.Items, is.toList.foldr Json.Items.cons .nil = is
  | .nil => rfl
  | .cons h t => by rw [Json.Items.toList, List.foldr_cons, ofList_toList t]

theorem members_toList : ∀ ms : Json.Members,
    ms.toList.foldr (fun m t => Json.Members.cons m.1 m.2 t) .nil = ms
  | .nil => rfl
  | .cons k v t => by rw [Json.Members.toList, List.foldr_cons, members_toList t]

theorem array_items (is : Json.Items) : array is.toList = .arr is := by rw [array, ofList_toList]

theorem object_members (ms : Json.Members) : object ms.toList = .obj ms := by rw [object, members_toList]

theorem toList_array : ∀ xs : List Json, (xs.foldr Json.Items.cons .nil).toList = xs
  | [] => rfl
  | x :: xs => by rw [List.foldr_cons, Json.Items.toList, toList_array xs]

theorem toList_object : ∀ ms : Members, (ms.foldr (fun m t => Json.Members.cons m.1 m.2 t) .nil).toList = ms
  | [] => rfl
  | (k, v) :: ms => by rw [List.foldr_cons, Json.Members.toList, toList_object ms]

theorem object_eq (ms : Members) : object ms = Json.objOf ms := by
  rw [object, Json.objOf]; congr 1
  induction ms with
  | nil => rfl
  | cons m ms ih => rw [List.foldr_cons, ih]; rfl

theorem toList_objOf (ms : Members) : ∃ x, Json.objOf ms = .obj x ∧ x.toList = ms := by
  refine ⟨Json.Members.ofList ms, rfl, ?_⟩
  induction ms with
  | nil => rfl
  | cons m ms ih => obtain ⟨k, v⟩ := m; rw [Json.Members.ofList, Json.Members.toList, ih]

theorem toList_of_object {x : Json.Members} {ms : Members} (h : Json.obj x = object ms) : x.toList = ms := by
  rw [object_eq] at h
  obtain ⟨y, hy, hl⟩ := toList_objOf ms
  rw [hy] at h; injection h with h; rw [h, hl]

theorem pairs_eq : ∀ (ms : Json.Members) (acc : Array (String × Json)), pairs acc ms = acc.toList ++ ms.toList
  | .nil, acc => by simp [pairs, Json.Members.toList]
  | .cons k v t, acc => by rw [pairs, pairs_eq t]; simp [Json.Members.toList]

theorem pairs_nil (ms : Json.Members) : pairs #[] ms = ms.toList := by rw [pairs_eq]; rfl

/-- The members a reader of the value keeps, as `members` has them. -/
theorem fields_eq : fields = members := by
  funext j; cases j <;> simp [fields, members, pairs_eq]

def uniqStep (m : String × Json) (p : Std.HashSet String × Members) : Std.HashSet String × Members :=
  if p.1.contains m.1 then (p.1, p.2) else (p.1.insert m.1, m :: p.2)

theorem uniq_foldr (ms : Members) : uniq ms = (ms.foldr uniqStep ((∅ : Std.HashSet String), [])).2 := rfl

theorem uniq_sublist (ms : Members) : (uniq ms).Sublist ms := by
  rw [uniq_foldr]
  induction ms with
  | nil => exact .slnil
  | cons m ms ih =>
    rw [List.foldr_cons, uniqStep]
    split
    · exact .cons _ ih
    · exact .cons_cons _ ih

/-- A change of the values that keeps the names comes before or after `uniq`. -/
theorem uniq_map (f : String × Json → Json) (ms : Members) :
    uniq (ms.map fun m => (m.1, f m)) = (uniq ms).map fun m => (m.1, f m) := by
  rw [uniq_foldr, uniq_foldr]
  suffices h : ∀ ms : Members, (ms.map fun m => (m.1, f m)).foldr uniqStep ((∅ : Std.HashSet String), [])
      = ((ms.foldr uniqStep ((∅ : Std.HashSet String), [])).1,
         (ms.foldr uniqStep ((∅ : Std.HashSet String), [])).2.map fun m => (m.1, f m)) by rw [h]
  intro ms
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    rw [List.map_cons, List.foldr_cons, ih, List.foldr_cons]
    simp only [uniqStep]
    split <;> simp

theorem uniq_single (k : String) (v : Json) : uniq [(k, v)] = [(k, v)] := by
  simp [uniq_foldr, uniqStep]

theorem get_append (k : String) : ∀ a b : Members, get k (a ++ b) = (get k a).or (get k b)
  | [], _ => by simp [Impl.Edge.get]
  | (n, v) :: a, b => by
    rw [List.cons_append, Impl.Edge.get, Impl.Edge.get]
    split
    · rfl
    · exact get_append k a b

theorem get_onMember (k n : String) (f : Json → Json) :
    ∀ ms : Members, (get k (onMember n f ms)).isSome = (get k ms).isSome
  | [] => rfl
  | (a, v) :: ms => by
    have ih := get_onMember k n f ms
    simp only [onMember, List.map_cons, Impl.Edge.get] at ih ⊢
    split <;> simp_all

theorem get_put (k n : String) (v : Json) (ms : Members) (h : (get k ms).isSome) : (get k (put n v ms)).isSome := by
  unfold put
  split
  · rw [get_onMember]; exact h
  · rw [get_append]; cases hk : get k ms <;> simp_all

theorem mem_onMember {k n : String} {f : Json → Json} {j : Json} {ms : Members} (h : (k, j) ∈ onMember n f ms) :
    ∃ v, (k, v) ∈ ms ∧ j = if k = n then f v else v := by
  obtain ⟨⟨a, v⟩, hm, e⟩ := List.mem_map.mp h
  injection e with e1 e2
  subst e1
  exact ⟨v, hm, e2.symm⟩

/-! ## `cleanAll` by the shape of a value -/

mutual
/-- What `cleanAll` makes of a value, by its shape. -/
def cleaned (r : Redact) (e : Bool) (n : String) : Json → Json
  | .str s => .str (scrubMember r e n s)
  | .arr is => array (cleanedItems r is)
  | .obj ms => object (uniq (cleanedMembers r e ms))
  | j => j
def cleanedItems (r : Redact) : Json.Items → List Json
  | .nil => []
  | .cons h t => cleaned r false "" h :: cleanedItems r t
def cleanedMembers (r : Redact) (e : Bool) : Json.Members → Members
  | .nil => []
  | .cons k v t => (k, cleaned r e k v) :: cleanedMembers r e t
end

mutual
theorem clean_eq (r : Redact) (e : Bool) (n : String) (K : List Frame) :
    ∀ j : Json, cleanAll r (.clean e n j) K = cleanAll r (.done (cleaned r e n j)) K
  | .null => by rw [cleanAll.eq_def]; simp only [cleaned]
  | .bool _ => by rw [cleanAll.eq_def]; simp only [cleaned]
  | .num _ _ => by rw [cleanAll.eq_def]; simp only [cleaned]
  | .numLit _ => by rw [cleanAll.eq_def]; simp only [cleaned]
  | .str _ => by rw [cleanAll.eq_def]; simp only [cleaned]
  | .arr .nil => by rw [cleanAll.eq_def]; simp only [cleaned, cleanedItems]; rfl
  | .obj .nil => by rw [cleanAll.eq_def]; simp only [cleaned, cleanedMembers]; rfl
  | .arr (.cons h t) => by
    rw [cleanAll.eq_def]; simp only
    rw [clean_eq r false "" _ h, items_eq r _ t]; simp [cleaned, cleanedItems]
  | .obj (.cons k v t) => by
    rw [cleanAll.eq_def]; simp only
    rw [clean_eq r e k _ v, members_eq r e _ t]; simp [cleaned, cleanedMembers]
theorem items_eq (r : Redact) (K : List Frame) :
    ∀ (is : Json.Items) (d : List Json) (j : Json), cleanAll r (.done j) (.items d is :: K)
      = cleanAll r (.done (array ((j :: d).reverse ++ cleanedItems r is))) K
  | .nil, d, j => by rw [cleanAll.eq_def]; simp [cleanedItems]
  | .cons h t, d, j => by
    rw [cleanAll.eq_def]; simp only
    rw [clean_eq r false "" _ h, items_eq r K t]; simp [cleanedItems]
theorem members_eq (r : Redact) (e : Bool) (K : List Frame) :
    ∀ (ms : Json.Members) (d : Members) (n : String) (j : Json), cleanAll r (.done j) (.members e d n ms :: K)
      = cleanAll r (.done (object (uniq (((n, j) :: d).reverse ++ cleanedMembers r e ms)))) K
  | .nil, d, n, j => by rw [cleanAll.eq_def]; simp [cleanedMembers]
  | .cons k v t, d, n, j => by
    rw [cleanAll.eq_def]; simp only
    rw [clean_eq r e k _ v, members_eq r e K t]; simp [cleanedMembers]
end

theorem cleanAll_eq (r : Redact) (e : Bool) (n : String) (j : Json) :
    cleanAll r (.clean e n j) [] = cleaned r e n j := by
  rw [clean_eq, cleanAll.eq_def]

theorem scrubValue_eq (r : Redact) (j : Json) : scrubValue r j = cleaned r false "" j := cleanAll_eq ..

/-! ## Every text of a value -/

mutual
/-- Every text of a cleaned value was cleaned: as an error's own message only inside an error. -/
theorem text_from (r : Redact) (s : String) : ∀ (e : Bool) (n : String) (j : Json), Text s (cleaned r e n j) →
    ∃ e' n' t, s = scrubMember r e' n' t ∧ (e' = true → e = true)
  | e, n, .str t, h => by rw [cleaned] at h; cases h; exact ⟨e, n, t, rfl, id⟩
  | e, n, .arr is, h => by
    rw [cleaned, array] at h
    cases h with
    | item hj ht =>
      rw [toList_array] at hj
      obtain ⟨e', n', t, h1, h2⟩ := from_items r s is _ hj ht
      exact ⟨e', n', t, h1, fun h => absurd (h2 h) (by simp)⟩
  | e, n, .obj ms, h => by
    rw [cleaned, object] at h
    cases h with
    | member hj ht => rw [toList_object] at hj; exact from_members r s e ms _ ((uniq_sublist _).subset hj) ht
  | _, _, .null, h => by simp only [cleaned] at h; cases h
  | _, _, .bool _, h => by simp only [cleaned] at h; cases h
  | _, _, .num _ _, h => by simp only [cleaned] at h; cases h
  | _, _, .numLit _, h => by simp only [cleaned] at h; cases h
theorem from_items (r : Redact) (s : String) : ∀ (is : Json.Items) (j : Json), j ∈ cleanedItems r is → Text s j →
    ∃ e' n' t, s = scrubMember r e' n' t ∧ (e' = true → false = true)
  | .nil, _, hj, _ => by simp [cleanedItems] at hj
  | .cons h t, j, hj, ht => by
    rw [cleanedItems] at hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact text_from r s false "" h ht
    · exact from_items r s t j hj ht
theorem from_members (r : Redact) (s : String) (e : Bool) :
    ∀ (ms : Json.Members) (m : String × Json), m ∈ cleanedMembers r e ms → Text s m.2 →
      ∃ e' n' t, s = scrubMember r e' n' t ∧ (e' = true → e = true)
  | .nil, _, hj, _ => by simp [cleanedMembers] at hj
  | .cons k v t, m, hj, ht => by
    rw [cleanedMembers] at hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact text_from r s e k v ht
    · exact from_members r s e t m hj ht
end

theorem member_safe (r : Redact) (e : Bool) (n s : String) :
    scrubMember r e n s = "[internal]" ∨ (e = true ∧ scrubMember r e n s = genericMessage 502) ∨
      Safe r (scrubMember r e n s) := by
  unfold scrubMember
  split
  · next h =>
    rw [Bool.and_eq_true] at h
    rcases message_safe r 502 s with g | g
    · exact .inr (.inl ⟨h.1, g⟩)
    · exact .inr (.inr g)
  · rcases string_safe r s with g | g
    · exact .inl g
    · exact .inr (.inr g)

theorem value_safe (r : Redact) (j : Json) (s : String) (h : Text s (scrubValue r j)) :
    s = "[internal]" ∨ Safe r s := by
  rw [scrubValue_eq] at h
  obtain ⟨e, n, t, rfl, he⟩ := text_from r s _ _ _ h
  rcases member_safe r e n t with g | g | g
  · exact .inl g
  · exact absurd (he g.1) (by simp)
  · exact .inr g

theorem cleanedItems_eq (r : Redact) : ∀ is : Json.Items, cleanedItems r is = is.toList.map (cleaned r false "")
  | .nil => rfl
  | .cons h t => by rw [cleanedItems, cleanedItems_eq r t]; rfl

theorem cleanedMembers_eq (r : Redact) (e : Bool) :
    ∀ ms : Json.Members, cleanedMembers r e ms = ms.toList.map fun m => (m.1, cleaned r e m.1 m.2)
  | .nil => rfl
  | .cons k v t => by rw [cleanedMembers, cleanedMembers_eq r e t]; rfl

/-- Outside an error object the name of a member does not count. -/
theorem cleaned_name (r : Redact) (n n' : String) (j : Json) : cleaned r false n j = cleaned r false n' j := by
  cases j <;> simp [cleaned, scrubMember]

theorem value_array (r : Redact) (is : Json.Items) :
    scrubValue r (.arr is) = array (is.toList.map (scrubValue r)) := by
  rw [scrubValue_eq, cleaned, cleanedItems_eq]
  congr 1; exact List.map_congr_left fun j _ => (scrubValue_eq r j).symm

theorem value_object (r : Redact) (ms : Json.Members) :
    scrubValue r (.obj ms) = object ((uniq ms.toList).map fun m => (m.1, scrubValue r m.2)) := by
  rw [scrubValue_eq, cleaned, cleanedMembers_eq, uniq_map fun m => cleaned r false m.1 m.2]
  congr 1; exact List.map_congr_left fun m _ => by rw [scrubValue_eq, cleaned_name r m.1 ""]

theorem value_string (r : Redact) (s : String) : scrubValue r (.str s) = .str (scrubString r s) := by
  rw [scrubValue_eq]; simp [cleaned, scrubMember]

theorem value_other (r : Redact) (j : Json) (h : (∀ s, j ≠ .str s) ∧ (∀ is, j ≠ .arr is) ∧ ∀ ms, j ≠ .obj ms) :
    scrubValue r j = j := by
  rw [scrubValue_eq]
  cases j with
  | str s => exact absurd rfl (h.1 s)
  | arr is => exact absurd rfl (h.2.1 is)
  | obj ms => exact absurd rfl (h.2.2 ms)
  | _ => rfl

/-! ## Literals -/

mutual
/-- What `allPlain` asks of a value. -/
def Shown (r : Redact) : Json → Prop
  | .str s => plain r s = true
  | .arr is => ShownItems r is
  | .obj ms => (uniq ms.toList).length = ms.toList.length ∧ ShownMembers r ms
  | _ => True
def ShownItems (r : Redact) : Json.Items → Prop
  | .nil => True
  | .cons h t => Shown r h ∧ ShownItems r t
def ShownMembers (r : Redact) : Json.Members → Prop
  | .nil => True
  | .cons k v t => plain r k = true ∧ Shown r v ∧ ShownMembers r t
end

def ShownTask (r : Redact) : Impl.Json.Task → Prop
  | .val j => Shown r j
  | .items _ is => ShownItems r is
  | .members _ ms => ShownMembers r ms

theorem allPlain_iff (r : Redact) (ts : List Impl.Json.Task) : allPlain r ts = true ↔ ∀ t ∈ ts, ShownTask r t := by
  fun_induction allPlain r ts <;> simp_all [ShownTask, Shown, ShownItems, ShownMembers, and_assoc]
  next ms _ l _ =>
    have : l = ms.toList := pairs_nil ms
    simp [this]

theorem literal_iff (r : Redact) (j : Json) : publicLiteral r j = true ↔ Shown r j := by
  rw [publicLiteral, allPlain_iff]; simp [ShownTask]

theorem plain_iff (r : Redact) (s : String) : plain r s = true ↔ scrubString r s = s ∧ shows r s = false := by
  simp [plain_eq]

mutual
theorem cleaned_shown (r : Redact) : ∀ (n : String) (j : Json), Shown r j → cleaned r false n j = j
  | n, .str s, h => by rw [Shown, plain_iff] at h; simp [cleaned, scrubMember, h.1]
  | n, .arr is, h => by rw [Shown] at h; rw [cleaned, items_shown r is h, array_items]
  | n, .obj ms, h => by
    rw [Shown] at h
    rw [cleaned, members_shown r ms h.2, (uniq_sublist _).eq_of_length h.1, object_members]
  | _, .null, _ | _, .bool _, _ | _, .num _ _, _ | _, .numLit _, _ => rfl
theorem items_shown (r : Redact) : ∀ is : Json.Items, ShownItems r is → cleanedItems r is = is.toList
  | .nil, _ => rfl
  | .cons h t, hs => by
    rw [ShownItems] at hs; rw [cleanedItems, cleaned_shown r "" h hs.1, items_shown r t hs.2, Json.Items.toList]
theorem members_shown (r : Redact) : ∀ ms : Json.Members, ShownMembers r ms → cleanedMembers r false ms = ms.toList
  | .nil, _ => rfl
  | .cons k v t, hs => by
    rw [ShownMembers] at hs
    rw [cleanedMembers, cleaned_shown r k v hs.2.1, members_shown r t hs.2.2, Json.Members.toList]
end

theorem literal_unchanged (r : Redact) (j : Json) (h : publicLiteral r j = true) : scrubValue r j = j := by
  rw [scrubValue_eq]; exact cleaned_shown r "" j ((literal_iff r j).mp h)

theorem shownItems_mem (r : Redact) : ∀ is : Json.Items, ShownItems r is → ∀ j ∈ is.toList, Shown r j
  | .nil, _, j, hj => by simp [Json.Items.toList] at hj
  | .cons h t, hs, j, hj => by
    rw [ShownItems] at hs; rw [Json.Items.toList] at hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact hs.1
    · exact shownItems_mem r t hs.2 j hj

theorem shownMembers_mem (r : Redact) :
    ∀ ms : Json.Members, ShownMembers r ms → ∀ m ∈ ms.toList, plain r m.1 = true ∧ Shown r m.2
  | .nil, _, m, hm => by simp [Json.Members.toList] at hm
  | .cons k v t, hs, m, hm => by
    rw [ShownMembers] at hs; rw [Json.Members.toList] at hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨hs.1, hs.2.1⟩
    · exact shownMembers_mem r t hs.2.2 m hm

theorem plain_safe {r : Redact} {s : String} (h : plain r s = true) : Safe r s := by
  obtain ⟨h1, h2⟩ := (plain_iff r s).mp h
  exact ⟨(shows_iff _ _).mp h2, h1 ▸ string_url r s⟩

theorem literal_safe (r : Redact) (j : Json) (h : publicLiteral r j = true) (s : String) (hs : Text s j ∨ Name s j) :
    Safe r s := by
  replace h := (literal_iff r j).mp h
  rcases hs with hs | hs
  · induction hs with
    | here => rw [Shown] at h; exact plain_safe h
    | item hj _ ih => rw [Shown] at h; exact ih (shownItems_mem r _ h _ hj)
    | member hj _ ih => rw [Shown] at h; exact ih (shownMembers_mem r _ h.2 _ hj).2
  · induction hs with
    | here hj => rw [Shown] at h; exact plain_safe (shownMembers_mem r _ h.2 _ hj).1
    | item hj _ ih => rw [Shown] at h; exact ih (shownItems_mem r _ h _ hj)
    | member hj _ ih => rw [Shown] at h; exact ih (shownMembers_mem r _ h.2 _ hj).2

/-! ## The error shape -/

/-- The types a client reads. -/
def types : List String := ["invalid_request_error", "authentication_error", "permission_error", "not_found_error",
  "rate_limit_error", "server_error"]

theorem type_known (typ : String) (st : Nat) : errorType typ st ∈ types := by
  unfold errorType
  split
  · next h => exact List.contains_iff_mem.mp h
  · repeat' split
    all_goals simp [types]

theorem errBody_form (st : Nat) (typ code msg param : String) (own : Members) :
    ∃ p c data, errBody st typ code msg param own = Json.objOf [("error", Json.objOf [("message", .str msg),
      ("type", .str (errorType typ st)), ("param", p), ("code", c), ("provant", Json.objOf data)])]
      ∧ (p = if param = "" then .null else .str param) ∧ (c = if code = "" then .null else .str code)
      ∧ (get "origin" data).isSome
      ∧ ∀ m ∈ data, m ∈ own ∨ m ∈ [("origin", .str "gateway"), ("origin", .str "provider"), ("class", .str typ)] := by
  unfold errBody
  simp only [object_eq]
  refine ⟨_, _, _, rfl, rfl, rfl, ?_, ?_⟩
  · have h1 : (get "origin" (if (get "origin" own).isNone then own ++ [("origin", Json.str "gateway")]
        else own)).isSome := by
      split
      · rw [get_append]; cases get "origin" own <;> rfl
      · next h => cases hk : get "origin" own <;> simp_all
    generalize (if (get "origin" own).isNone then own ++ [("origin", Json.str "gateway")] else own) = o at h1 ⊢
    have h2 : (get "origin" (if getStr "rule" o = "attempt" ∨ code = codeInterrupted then
        put "origin" (.str "provider") o else o)).isSome := by
      split
      · exact get_put _ _ _ _ h1
      · exact h1
    generalize (if getStr "rule" o = "attempt" ∨ code = codeInterrupted then put "origin" (.str "provider") o
      else o) = o' at h2 ⊢
    split
    · rw [get_append]; cases hk : get "origin" o' <;> simp_all
    · exact h2
  · intro m
    have h1 : ∀ m ∈ (if (get "origin" own).isNone then own ++ [("origin", Json.str "gateway")] else own),
        m ∈ own ∨ m = ("origin", .str "gateway") := by
      intro m; split
      · simp
      · exact .inl
    generalize (if (get "origin" own).isNone then own ++ [("origin", Json.str "gateway")] else own) = o at h1 ⊢
    have h2 : ∀ m ∈ (if getStr "rule" o = "attempt" ∨ code = codeInterrupted then put "origin" (.str "provider") o
      else o),
        m ∈ own ∨ m = ("origin", .str "gateway") ∨ m = ("origin", .str "provider") := by
      intro m; split
      · unfold put onMember
        split
        · intro hm
          obtain ⟨⟨a, v⟩, ha, rfl⟩ := List.mem_map.mp hm
          simp only
          split
          · next e => subst e; exact .inr (.inr rfl)
          · rcases h1 _ ha with h | h
            · exact .inl h
            · exact .inr (.inl h)
        · intro hm
          rcases List.mem_append.mp hm with h | h
          · rcases h1 _ h with h | h
            · exact .inl h
            · exact .inr (.inl h)
          · exact .inr (.inr (List.mem_singleton.mp h))
      · intro hm; rcases h1 _ hm with h | h
        · exact .inl h
        · exact .inr (.inl h)
    generalize (if getStr "rule" o = "attempt" ∨ code = codeInterrupted then put "origin" (.str "provider") o
      else o) = o' at h2 ⊢
    split
    · intro hm
      rcases List.mem_append.mp hm with h | h
      · rcases h2 _ h with h | h | h <;> simp [h]
      · simp [List.mem_singleton.mp h]
    · intro hm; rcases h2 _ hm with h | h | h <;> simp [h]

/-- The message an error answer's body has: that of its `error` object, or `error` itself when it is a text. -/
def said (body : Option Json) : String :=
  match (body.bind members).bind (get "error") with
  | some (.str s) => s
  | some (.obj ms) => getStr "message" (uniq ms.toList)
  | _ => ""

/-- The members of the error object an error answer's body has. -/
def saidError (body : Option Json) : Members :=
  match (body.bind members).bind (get "error") with
  | some (.obj ms) => uniq ms.toList
  | _ => []

/-- The class, the parameter and the code an error answer's body names. -/
def saidType (body : Option Json) : String := getStr "type" (saidError body)
def saidParam (body : Option Json) : String := getStr "param" (saidError body)
def saidCode (body : Option Json) : String := codeOf (get "code" (saidError body))

/-- What a client reads of an error answer. The message and every text of the gateway's data are
cleaned; `param`, `code` and the class are what the body has. -/
theorem shape_form (r : Redact) (st : Nat) (body : Option Json) (h : Bool) :
    ∃ typ p c data, shapeError r st body h = Json.objOf [("error", Json.objOf [
      ("message", .str (scrubMessage r st (said body))), ("type", .str typ), ("param", p), ("code", c),
      ("provant", Json.objOf data)])]
      ∧ typ ∈ types ∧ (p = .null ∨ p = .str (saidParam body))
      ∧ (c = .null ∨ c = .str (saidCode body) ∨ c = .str "unsupported_for_target") ∧ (get "origin" data).isSome
      ∧ ∀ m ∈ data, ∀ s, Text s m.2 → s = "[internal]" ∨ Safe r s ∨ (m.1 = "origin" ∧ (s = "gateway" ∨ s = "provider"))
          ∨ (m.1 = "class" ∧ s = saidType body) := by
  have hm : (if (body.bind fields).isNone ∧ h = true then ""
      else messageOf ((body.bind fields).bind (Impl.Edge.get "error"))) = said body := by
    rw [fields_eq, said]
    cases hb : body.bind members with
    | none => simp [messageOf]
    | some t =>
      simp only [Option.isNone_some, Bool.false_eq_true, false_and, ite_false, Option.bind_some]
      cases ht : Impl.Edge.get "error" t with
      | none => rfl
      | some e => cases e <;> simp [messageOf, fields_eq, members, getStr, Impl.Edge.get]
  have ht : ((((body.bind fields).bind (get "error")).bind fields).getD []) = saidError body := by
    rw [fields_eq, saidError]
    cases (body.bind members).bind (get "error") with
    | none => rfl
    | some e => cases e <;> rfl
  unfold shapeError
  simp only [hm, ht]
  obtain ⟨p, c, data, he, hp, hc, ho, hd⟩ := errBody_form st (saidType body) _
    (scrubMessage r st (said body)) (saidParam body) _
  refine ⟨_, p, c, data, he, type_known _ _, ?_, ?_, ho, ?_⟩
  · rw [hp]; split
    · exact .inl rfl
    · exact .inr rfl
  · rw [hc]
    repeat' split
    all_goals first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr rfl)
  · intro m hm s hs
    rcases hd m hm with h | h
    · obtain ⟨⟨k, v⟩, _, rfl⟩ := List.mem_map.mp h
      rcases value_safe r v s hs with h | h
      · exact .inl h
      · exact .inr (.inl h)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · cases hs; exact .inr (.inr (.inl ⟨rfl, .inl rfl⟩))
      · cases hs; exact .inr (.inr (.inl ⟨rfl, .inr rfl⟩))
      · cases hs; exact .inr (.inr (.inr ⟨rfl, rfl⟩))

/-- A body that is no JSON object says nothing, whatever it is. -/
theorem shape_unread (r : Redact) (st : Nat) (body : Option Json) (hb : ∀ ms, body ≠ some (.obj ms)) (h h' : Bool) :
    shapeError r st body h = shapeError r st none h' ∧ scrubMessage r st (said body) = genericMessage st := by
  have : body.bind fields = none := by
    rcases body with _ | j
    · rfl
    · cases j with
      | obj ms => exact absurd rfl (hb ms)
      | _ => rfl
  have hs : said body = "" := by rw [said, ← fields_eq, this]; rfl
  constructor
  · unfold shapeError
    simp only [this, Option.bind_none]
    simp [messageOf]
  · rw [hs]; exact message_blank r st "" (by simp)

/-! ## Events -/

/-- The members of a cleaned error object: its names, and texts that are cleaned. -/
theorem error_safe (r : Redact) (e : Members) : (scrubError r e).map (·.1) = e.map (·.1) ∧
    ∀ m ∈ scrubError r e, ∀ s, Text s m.2 → s = "[internal]" ∨ s = genericMessage 502 ∨ Safe r s := by
  constructor
  · simp [scrubError, Function.comp_def]
  · intro m hm s hs
    obtain ⟨⟨k, v⟩, _, rfl⟩ := List.mem_map.mp hm
    simp only [cleanAll_eq] at hs
    obtain ⟨e, n, t, rfl, _⟩ := text_from r s _ _ _ hs
    rcases member_safe r e n t with g | g | g
    · exact .inl g
    · exact .inr (.inl g.2)
    · exact .inr (.inr g)

theorem event_failed (r : Redact) (ms : Members) (h : getStr "type" ms = "response.failed") (rs es : Json.Members)
    (h1 : ("response", Json.obj rs) ∈ cleanEventError r ms) (h2 : ("error", Json.obj es) ∈ rs.toList) :
    ∀ m ∈ es.toList, ∀ s, Text s m.2 → s = "[internal]" ∨ s = genericMessage 502 ∨ Safe r s := by
  unfold cleanEventError at h1
  rw [ite_eq_right (by rw [h]; decide), ite_eq_left h] at h1
  obtain ⟨v, _, hv⟩ := mem_onMember h1
  rw [ite_eq_left rfl] at hv
  dsimp only at hv
  split at hv
  · rw [toList_of_object hv] at h2
    obtain ⟨w, _, hw⟩ := mem_onMember h2
    rw [ite_eq_left rfl] at hw
    split at hw
    · rw [toList_of_object hw]; exact (error_safe r _).2
    · next hn => subst hw; simp [fields] at hn
  · next hn => subst hv; simp [fields] at hn

/-- An error answer read back as members is itself. -/
theorem shape_members (r : Redact) (st : Nat) (body : Option Json) (h : Bool) :
    Json.objOf ((fields (shapeError r st body h)).getD []) = shapeError r st body h := by
  obtain ⟨typ, p, c, data, hf, _⟩ := shape_form r st body h
  rw [hf]
  generalize Json.objOf [("message", _), ("type", _), ("param", _), ("code", _), ("provant", _)] = e
  obtain ⟨x, hx, hl⟩ := toList_objOf [("error", e)]
  rw [hx, fields_eq, members, hl, uniq_single, Option.getD_some, hx]

/-- What stands beside the error of such an event is not shown, and changes nothing of what is. -/
theorem event_beside (r : Redact) (ms ms' : Members) (h : getStr "type" ms ≠ "error")
    (h' : getStr "type" ms ≠ "response.failed") (g : getStr "type" ms' ≠ "error")
    (g' : getStr "type" ms' ≠ "response.failed") (he : ms.filter (·.1 = "error") = ms'.filter (·.1 = "error")) :
    cleanEventError r ms = cleanEventError r ms' := by
  unfold cleanEventError
  simp only [h, h', g, g', ite_false, he]

/-- Any event that is no `error` and no `response.failed` leaves as an error answer does. -/
theorem event_other (r : Redact) (ms : Members) (h : getStr "type" ms ≠ "error")
    (h' : getStr "type" ms ≠ "response.failed") :
    ∃ body, Json.objOf (cleanEventError r ms) = shapeError r 502 body true := by
  unfold cleanEventError
  simp only [h, h', ite_false]
  exact ⟨_, shape_members ..⟩

/-- Words an error answer has of its own. -/
def fixed : List String := types ++ ["gateway", "provider", "unsupported_for_target"]

/-- The value of the first member of a name is one of the members. -/
theorem mem_get {k : String} {v : Json} : ∀ {ms : Members}, get k ms = some v → (k, v) ∈ ms
  | [], h => by simp [Impl.Edge.get] at h
  | (a, x) :: ms, h => by
    rw [Impl.Edge.get] at h
    split at h
    · next e => injection h with h; subst e h; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (mem_get h)

theorem getStr_cases (k : String) (ms : Members) : getStr k ms = "" ∨ (k, .str (getStr k ms)) ∈ ms := by
  unfold getStr
  cases h : get k ms with
  | none => exact .inl rfl
  | some v => cases v with
    | str s => exact .inr (mem_get h)
    | _ => exact .inl rfl

/-- What names a cleaned error is cleaned. -/
theorem names_safe (r : Redact) (m : Members) (e : Members) (h : e ⊆ scrubNames r m) :
    (∀ k ∈ ["type", "param"], getStr k e = "" ∨ getStr k e = "[internal]" ∨ Safe r (getStr k e)) ∧
      (codeOf (get "code" e) = "" ∨ codeOf (get "code" e) = "[internal]" ∨ Safe r (codeOf (get "code" e))) := by
  constructor
  · intro k hk
    rcases getStr_cases k e with g | g
    · exact .inl g
    · right
      obtain ⟨⟨a, v⟩, _, hv⟩ := List.mem_map.mp (h g)
      injection hv with ha hv
      subst ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rw [ite_eq_right (by rcases hk with rfl | rfl <;> decide), ite_eq_left hk] at hv
      exact value_safe r v _ (hv ▸ .here)
  · cases g : get "code" e with
    | none => exact .inl rfl
    | some w =>
      obtain ⟨⟨a, v⟩, _, hv⟩ := List.mem_map.mp (h (mem_get g))
      injection hv with ha hv
      subst ha
      rw [ite_eq_left rfl] at hv
      subst hv
      exact .inr (string_safe r _)

theorem said_names (r : Redact) (es : Members) (f : Json → Json) (g : Members → Members)
    (hf : ∀ v, f v = match fields v with
      | some m => object (scrubNames r (g m))
      | none => v) : ∃ m, saidError (some (object (onMember "error" f es))) ⊆ scrubNames r m := by
  rw [saidError, object_eq]
  obtain ⟨x, hx, hl⟩ := toList_objOf (onMember "error" f es)
  rw [hx, Option.bind_some, members, hl, Option.bind_some]
  split
  · next he =>
    obtain ⟨v, _, hv⟩ := mem_onMember ((uniq_sublist _).subset (mem_get he))
    rw [ite_eq_left rfl, hf] at hv
    split at hv
    · rw [toList_of_object hv]; exact ⟨_, (uniq_sublist _).subset⟩
    · next hn => subst hv; simp [fields] at hn
  · exact ⟨[], List.nil_subset _⟩

/-- Every text of such an event is one of the answer's own words or cleaned: the type, the code and the
parameter the provider wrote are cleaned as its message is. -/
theorem event_texts (r : Redact) (ms : Members) (h : getStr "type" ms ≠ "error")
    (h' : getStr "type" ms ≠ "response.failed") : ∀ m ∈ cleanEventError r ms, ∀ s, Text s m.2 →
      s = "" ∨ s = "[internal]" ∨ s = genericMessage 502 ∨ Safe r s ∨ s ∈ fixed := by
  unfold cleanEventError
  simp only [h, h', ite_false]
  generalize hb : object (onMember "error" _ (ms.filter (·.1 = "error"))) = body
  have hn : ∃ m, saidError (some body) ⊆ scrubNames r m := by
    rw [← hb]
    exact said_names r _ _ (fun e => if absent "code" e = true then put "code" (.str codeInterrupted) e else e)
      fun _ => rfl
  obtain ⟨m, hn⟩ := hn
  obtain ⟨hs, hc⟩ := names_safe r m _ hn
  obtain ⟨typ, p, c, data, hf, ht, hp, hcode, _, hd⟩ := shape_form r 502 (some body) true
  rw [hf]
  generalize he : Json.objOf [("message", _), ("type", _), ("param", _), ("code", _), ("provant", _)] = e
  obtain ⟨x, hx, hl⟩ := toList_objOf [("error", e)]
  rw [hx, fields_eq, members, hl, uniq_single, Option.getD_some]
  intro m hm s hs'
  rw [List.mem_singleton] at hm
  subst hm he
  obtain ⟨y, hy, hl⟩ := toList_objOf [("message", .str (scrubMessage r 502 (said (some body)))), ("type", .str typ),
    ("param", p), ("code", c), ("provant", Json.objOf data)]
  rw [hy] at hs'
  cases hs' with
  | member hj hs' =>
    rw [hl] at hj
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hj
    rcases hj with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · cases hs'
      rcases message_safe r 502 (said (some body)) with g | g
      · exact .inr (.inr (.inl g))
      · exact .inr (.inr (.inr (.inl g)))
    · cases hs'; exact .inr (.inr (.inr (.inr (List.mem_append_left _ ht))))
    · rcases hp with rfl | rfl
      · cases hs'
      · cases hs'
        rcases hs "param" (by simp) with g | g | g
        · exact .inl g
        · exact .inr (.inl g)
        · exact .inr (.inr (.inr (.inl g)))
    · rcases hcode with rfl | rfl | rfl
      · cases hs'
      · cases hs'
        rcases hc with g | g | g
        · exact .inl g
        · exact .inr (.inl g)
        · exact .inr (.inr (.inr (.inl g)))
      · cases hs'; exact .inr (.inr (.inr (.inr (by simp [fixed]))))
    · obtain ⟨z, hz, hl⟩ := toList_objOf data
      rw [hz] at hs'
      cases hs' with
      | member hj hs' =>
        rw [hl] at hj
        rcases hd _ hj _ hs' with g | g | ⟨_, g⟩ | ⟨_, g⟩
        · exact .inr (.inl g)
        · exact .inr (.inr (.inr (.inl g)))
        · rcases g with g | g <;> subst g <;> exact .inr (.inr (.inr (.inr (by simp [fixed]))))
        · rcases hs "type" (by simp) with k | k | k
          · exact .inl (g.trans k)
          · exact .inr (.inl (g.trans k))
          · subst g; exact .inr (.inr (.inr (.inl k)))

end Edge.Scrub
