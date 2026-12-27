import Spec
import Std.Data.HashSet.Lemmas
import Impl.Prim.Json
import Impl.Prim.JsonEq
/-
Impl.Prim.Norm: `Spec.Json.same` (the normal forms of two values are equal) without a recursion
that grows with the values and without the insertion sort of members.

`norm` sorts the members of every object by name, the first of equal names kept, with
`insertMember`: quadratic in the members, and it descends into arrays and objects with calls that
are not tail calls (one stack frame per level and per element). Here:
- `normI` walks the value with a machine (`nRun`) whose stack of open arrays and objects is a list
  on the heap; every call is a tail call;
- the members of an object are put in order by `sortFirst`: the first of equal names kept by a
  hash set (`dedupA`), then a merge sort on the names' characters, computed once per member.
  `insAll_eq_sortL` and `sortFirst_eq` prove it equal to the insertion sort: both are strictly
  increasing in `keyLt` and hold the same members, and two such lists are equal
  (`eq_of_perm_strict`).
Contract: `normI_eq : normI v = norm v`; `sameI_eq : sameI a b = same a b`.
-/
namespace Spec.Json

/-! ## `keyLt` is a strict total order -/

theorem keyLt_irrefl : ∀ l : List Char, keyLt l l = false
  | [] => rfl
  | a :: as => by simp [keyLt, keyLt_irrefl as]

theorem keyLt_trans : ∀ a b c : List Char, keyLt a b = true → keyLt b c = true → keyLt a c = true
  | [], [], _, h, _ => by simp [keyLt] at h
  | [], _ :: _, [], _, h => by simp [keyLt] at h
  | [], _ :: _, _ :: _, _, _ => rfl
  | _ :: _, [], _, h, _ => by simp [keyLt] at h
  | _ :: _, _ :: _, [], _, h => by simp [keyLt] at h
  | x :: xs, y :: ys, z :: zs, h1, h2 => by
    simp only [keyLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h1 h2 ⊢
    rcases h1 with h1 | ⟨rfl, h1⟩ <;> rcases h2 with h2 | ⟨rfl, h2⟩
    · left; omega
    · left; exact h1
    · left; exact h2
    · right; exact ⟨rfl, keyLt_trans xs ys zs h1 h2⟩

theorem keyLt_asymm (a b : List Char) (h1 : keyLt a b = true) (h2 : keyLt b a = true) : False := by
  have := keyLt_trans a b a h1 h2
  rw [keyLt_irrefl] at this
  cases this

theorem keyLt_total : ∀ a b : List Char, a ≠ b → keyLt a b = true ∨ keyLt b a = true
  | [], [], h => absurd rfl h
  | [], _ :: _, _ => Or.inl rfl
  | _ :: _, [], _ => Or.inr rfl
  | x :: xs, y :: ys, h => by
    simp only [keyLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    by_cases hxy : x = y
    · subst hxy
      have hne : xs ≠ ys := fun e => h (by rw [e])
      rcases keyLt_total xs ys hne with h' | h'
      · exact Or.inl (Or.inr ⟨rfl, h'⟩)
      · exact Or.inr (Or.inr ⟨rfl, h'⟩)
    · have hn : x.toNat ≠ y.toNat := fun e => hxy (Char.toNat_inj.mp e)
      rcases Nat.lt_or_gt_of_ne hn with h' | h'
      · exact Or.inl (Or.inl h')
      · exact Or.inr (Or.inl h')

theorem chars_inj {a b : String} (h : chars a = chars b) : a = b := by
  rw [← charsR_eq] at h
  exact String.toList_inj.mp h

/-! ## The insertion sort of `norm` -/

/-- `p` comes before `q` (by name). -/
def PLt (p q : String × Json) : Prop := keyLt (chars p.1) (chars q.1) = true

/-- Strictly increasing by name. -/
def Strict (l : List (String × Json)) : Prop := l.Pairwise PLt

theorem plt_trans {p q r : String × Json} (h1 : PLt p q) (h2 : PLt q r) : PLt p r :=
  keyLt_trans _ _ _ h1 h2

theorem plt_ne {p q : String × Json} (h : PLt p q) : p.1 ≠ q.1 := by
  intro e
  unfold PLt at h
  rw [e, keyLt_irrefl] at h
  cases h

theorem insertMember_mem (k : String) (v : Json) :
    ∀ l : List (String × Json), Strict l → k ∈ l.map Prod.fst → insertMember k v l = l
  | [], _, h => by simp at h
  | (k', v') :: r, hs, hm => by
    simp only [insertMember]
    by_cases he : k' = k
    · simp [he]
    · simp only [he, ite_false]
      have hs' : Strict r := (List.pairwise_cons.mp hs).2
      have hm' : k ∈ r.map Prod.fst := by
        simp only [List.map_cons, List.mem_cons] at hm
        rcases hm with hm | hm
        · exact absurd hm.symm he
        · exact hm
      have hlt : PLt (k', v') (k, (r.find? (·.1 = k)).elim v Prod.snd) := by
        obtain ⟨⟨k2, v2⟩, h2, rfl⟩ := List.mem_map.mp hm'
        exact (List.pairwise_cons.mp hs).1 (k2, v2) h2
      have hn : keyLt (chars k) (chars k') = false := by
        cases h : keyLt (chars k) (chars k') with
        | false => rfl
        | true => exact (keyLt_asymm _ _ h hlt).elim
      simp only [hn, Bool.false_eq_true, ite_false]
      rw [insertMember_mem k v r hs' hm']

theorem insertMember_nmem (k : String) (v : Json) :
    ∀ l : List (String × Json), Strict l → k ∉ l.map Prod.fst →
      Strict (insertMember k v l) ∧ (insertMember k v l).Perm ((k, v) :: l)
  | [], _, _ => by simp [insertMember, Strict]
  | (k', v') :: r, hs, hm => by
    have hk : k' ≠ k := fun e => hm (by simp [e])
    have hm' : k ∉ r.map Prod.fst := fun h => hm (by simp [h])
    have hs' : Strict r := (List.pairwise_cons.mp hs).2
    have hh : ∀ q ∈ r, PLt (k', v') q := (List.pairwise_cons.mp hs).1
    simp only [insertMember, hk, ite_false]
    by_cases hl : keyLt (chars k) (chars k') = true
    · simp only [hl, ite_true]
      refine ⟨?_, List.Perm.refl _⟩
      refine List.pairwise_cons.mpr ⟨?_, hs⟩
      intro q hq
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact hl
      · exact plt_trans (p := (k, v)) (q := (k', v')) hl (hh q hq)
    · simp only [hl, Bool.false_eq_true, ite_false]
      have hgt : PLt (k', v') (k, v) := by
        have hne : chars k' ≠ chars k := fun e => hk (chars_inj e)
        rcases keyLt_total _ _ hne with h | h
        · exact h
        · exact absurd h hl
      obtain ⟨hs2, hp2⟩ := insertMember_nmem k v r hs' hm'
      refine ⟨List.pairwise_cons.mpr ⟨?_, hs2⟩, ?_⟩
      · intro q hq
        have hq' := hp2.mem_iff.mp hq
        simp only [List.mem_cons] at hq'
        rcases hq' with rfl | hq'
        · exact hgt
        · exact hh q hq'
      · exact (List.Perm.cons _ hp2).trans (List.Perm.swap _ _ _)

/-- The members inserted one after the other (`normMembers`, values already normal). -/
def insAll (ps acc : List (String × Json)) : List (String × Json) :=
  ps.foldl (fun acc p => insertMember p.1 p.2 acc) acc

/-- The members whose name is not among `seen` nor earlier: the first of equal names. -/
def dedupL : List String → List (String × Json) → List (String × Json)
  | _, [] => []
  | seen, p :: t => if p.1 ∈ seen then dedupL seen t else p :: dedupL (p.1 :: seen) t

theorem dedupL_congr : ∀ (t : List (String × Json)) (s1 s2 : List String),
    (∀ x, x ∈ s1 ↔ x ∈ s2) → dedupL s1 t = dedupL s2 t
  | [], _, _, _ => rfl
  | p :: t, s1, s2, h => by
    simp only [dedupL, h p.1]
    split
    · exact dedupL_congr t s1 s2 h
    · rw [dedupL_congr t (p.1 :: s1) (p.1 :: s2) (by intro x; simp [h x])]

theorem insAll_spec : ∀ (ps acc : List (String × Json)), Strict acc →
    Strict (insAll ps acc) ∧ (insAll ps acc).Perm (acc ++ dedupL (acc.map Prod.fst) ps)
  | [], acc, hs => by simp [insAll, dedupL, hs]
  | p :: t, acc, hs => by
    rcases p with ⟨k, v⟩
    show Strict (insAll t (insertMember k v acc)) ∧
      (insAll t (insertMember k v acc)).Perm (acc ++ dedupL (acc.map Prod.fst) ((k, v) :: t))
    by_cases hm : k ∈ acc.map Prod.fst
    · rw [insertMember_mem k v acc hs hm]
      obtain ⟨h1, h2⟩ := insAll_spec t acc hs
      refine ⟨h1, ?_⟩
      simp only [dedupL, hm, ite_true]
      exact h2
    · obtain ⟨hs1, hp1⟩ := insertMember_nmem k v acc hs hm
      obtain ⟨h1, h2⟩ := insAll_spec t _ hs1
      refine ⟨h1, ?_⟩
      have hkeys : ∀ x, x ∈ (insertMember k v acc).map Prod.fst ↔ x ∈ k :: acc.map Prod.fst := by
        intro x
        have := (hp1.map Prod.fst).mem_iff (a := x)
        simpa using this
      rw [dedupL_congr t _ _ hkeys] at h2
      simp only [dedupL, hm, ite_false]
      refine h2.trans ?_
      refine ((hp1.append_right _)).trans ?_
      simp only [List.cons_append]
      exact List.perm_middle.symm

/-- Two lists strictly increasing by name with the same members are equal. -/
theorem eq_of_perm_strict : ∀ {l1 l2 : List (String × Json)}, Strict l1 → Strict l2 → l1.Perm l2 → l1 = l2
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, hp => by have := hp.length_eq; simp at this
  | _ :: _, [], _, _, hp => by have := hp.length_eq; simp at this
  | a :: t1, b :: t2, h1, h2, hp => by
    have hab : a = b := by
      refine Classical.byContradiction fun hne => ?_
      have ha : a ∈ t2 := by
        have := hp.mem_iff.mp (List.mem_cons_self)
        simp only [List.mem_cons] at this
        rcases this with h | h
        · exact absurd h hne
        · exact h
      have hb : b ∈ t1 := by
        have := hp.mem_iff.mpr (List.mem_cons_self)
        simp only [List.mem_cons] at this
        rcases this with h | h
        · exact absurd h.symm hne
        · exact h
      exact keyLt_asymm _ _ ((List.pairwise_cons.mp h1).1 b hb) ((List.pairwise_cons.mp h2).1 a ha)
    subst hab
    rw [eq_of_perm_strict (List.pairwise_cons.mp h1).2 (List.pairwise_cons.mp h2).2 ((List.perm_cons a).mp hp)]

/-! ## The merge sort -/

/-- `p` may come before `q`: `q` does not come before `p`. -/
def ple (p q : String × Json) : Bool := !keyLt (chars q.1) (chars p.1)

theorem ple_total (p q : String × Json) : (ple p q || ple q p) = true := by
  unfold ple
  cases h1 : keyLt (chars q.1) (chars p.1) <;> cases h2 : keyLt (chars p.1) (chars q.1) <;> simp
  exact keyLt_asymm _ _ h1 h2

theorem ple_trans (p q r : String × Json) (h1 : ple p q = true) (h2 : ple q r = true) : ple p r = true := by
  unfold ple at *
  simp only [Bool.not_eq_true', Bool.not_eq_eq_eq_not, Bool.not_true] at *
  cases h : keyLt (chars r.1) (chars p.1) with
  | false => rfl
  | true =>
    by_cases hpq : chars p.1 = chars q.1
    · rw [hpq] at h; rw [h] at h2; cases h2
    · rcases keyLt_total _ _ hpq with h3 | h3
      · have := keyLt_trans _ _ _ h h3; rw [this] at h2; cases h2
      · rw [h3] at h1; cases h1

theorem dedupL_nodup : ∀ (seen : List String) (t : List (String × Json)),
    ((dedupL seen t).map Prod.fst).Nodup ∧ ∀ x ∈ (dedupL seen t).map Prod.fst, x ∉ seen
  | _, [] => by simp [dedupL]
  | seen, p :: t => by
    simp only [dedupL]
    split
    · exact dedupL_nodup seen t
    · rename_i hp
      obtain ⟨h1, h2⟩ := dedupL_nodup (p.1 :: seen) t
      refine ⟨?_, ?_⟩
      · simp only [List.map_cons, List.nodup_cons]
        exact ⟨fun h => h2 p.1 h (List.mem_cons_self), h1⟩
      · intro x hx
        simp only [List.map_cons, List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact hp
        · exact fun h => h2 x hx (List.mem_cons_of_mem _ h)

theorem strict_of_ple : ∀ (l : List (String × Json)), l.Pairwise (fun p q => ple p q = true) →
    (l.map Prod.fst).Nodup → Strict l
  | [], _, _ => List.Pairwise.nil
  | a :: t, hp, hn => by
    simp only [List.map_cons, List.nodup_cons] at hn
    refine List.pairwise_cons.mpr ⟨?_, strict_of_ple t (List.pairwise_cons.mp hp).2 hn.2⟩
    intro q hq
    have hle := (List.pairwise_cons.mp hp).1 q hq
    have hne : chars a.1 ≠ chars q.1 := fun e => hn.1 (by
      rw [chars_inj e]; exact List.mem_map_of_mem hq)
    rcases keyLt_total _ _ hne with h | h
    · exact h
    · unfold ple at hle; rw [h] at hle; cases hle

/-- The members of `ps` in the order of `norm`: the first of equal names, sorted by name. -/
def sortL (ps : List (String × Json)) : List (String × Json) := (dedupL [] ps).mergeSort ple

theorem insAll_eq_sortL (ps : List (String × Json)) : insAll ps [] = sortL ps := by
  obtain ⟨hs, hp⟩ := insAll_spec ps [] List.Pairwise.nil
  simp only [List.map_nil, List.nil_append] at hp
  have hsort : Strict (sortL ps) := by
    apply strict_of_ple
    · exact List.pairwise_mergeSort ple_trans ple_total _
    · exact ((List.mergeSort_perm _ _).map Prod.fst).nodup_iff.mpr (dedupL_nodup [] ps).1
  exact eq_of_perm_strict hs hsort (hp.trans (List.mergeSort_perm _ _).symm)

/-! ## The computation: a hash set and the names' characters once -/

def dedupA (seen : Std.HashSet String) (acc : Array (String × Json)) : List (String × Json) → Array (String × Json)
  | [] => acc
  | p :: t => if seen.contains p.1 then dedupA seen acc t else dedupA (seen.insert p.1) (acc.push p) t

theorem dedupA_eq : ∀ (t : List (String × Json)) (seen : Std.HashSet String) (s : List String)
    (acc : Array (String × Json)), (∀ x, seen.contains x = true ↔ x ∈ s) →
    (dedupA seen acc t).toList = acc.toList ++ dedupL s t
  | [], _, _, _, _ => by simp [dedupA, dedupL]
  | p :: t, seen, s, acc, h => by
    simp only [dedupA, dedupL]
    by_cases hc : seen.contains p.1 = true
    · have hm : p.1 ∈ s := (h p.1).mp hc
      simp only [hc, hm, ite_true]
      exact dedupA_eq t seen s acc h
    · have hm : p.1 ∉ s := fun hm => hc ((h p.1).mpr hm)
      simp only [hc, hm, Bool.false_eq_true, ite_false]
      rw [dedupA_eq t (seen.insert p.1) (p.1 :: s) (acc.push p)]
      · simp
      · intro x
        rw [Std.HashSet.contains_insert]
        simp only [Bool.or_eq_true, beq_iff_eq, List.mem_cons, h x]
        exact ⟨fun hx => hx.elim (fun e => Or.inl e.symm) Or.inr,
               fun hx => hx.elim (fun e => Or.inl e.symm) Or.inr⟩

/-- A member with its name's characters. -/
def keyed (p : String × Json) : List Char × (String × Json) := (charsR p.1, p)

def kle (a b : List Char × (String × Json)) : Bool := !keyLt b.1 a.1

/-- `sortL`, computed: a hash set, the characters of each name once, a merge sort. -/
def sortFirst (ps : List (String × Json)) : List (String × Json) :=
  ((dedupA ∅ #[] ps).toList.map keyed |>.mergeSort kle).map Prod.snd

theorem sortFirst_eq (ps : List (String × Json)) : sortFirst ps = sortL ps := by
  have hd : (dedupA ∅ #[] ps).toList = dedupL [] ps := by
    rw [dedupA_eq ps ∅ [] #[] (by intro x; simp)]
    simp
  have hid : (Prod.snd ∘ keyed) = id := by funext p; rfl
  unfold sortFirst sortL
  rw [hd, List.map_mergeSort (s := ple) (f := Prod.snd)]
  · rw [List.map_map, hid, List.map_id]
  · intro a ha b hb
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp ha
    obtain ⟨q, -, rfl⟩ := List.mem_map.mp hb
    simp [kle, ple, keyed, charsR_eq]

theorem normMembers_eq : ∀ (ms : Json.Members) (acc : List (String × Json)),
    normMembers ms acc = insAll (ms.toList.map fun p => (p.1, norm p.2)) acc
  | .nil, acc => by simp [normMembers, Members.toList, insAll]
  | .cons k v t, acc => by
    rw [normMembers, normMembers_eq t]
    simp [Members.toList, insAll]

theorem items_ofList_toList : ∀ is : Json.Items, Items.ofList is.toList = is
  | .nil => rfl
  | .cons h t => by simp [Items.toList, Items.ofList, items_ofList_toList t]

/-! ## `norm` by a machine -/

/-- An open array (normal items so far, reversed; items left) or object (normal members so far,
reversed; the name of the member being normalized; members left). -/
inductive NF where
  | arr (done : List Json) (rest : Json.Items)
  | obj (done : List (String × Json)) (k : String) (rest : Json.Members)

/-- To normalize a value, or a value normalized to hand to the open array or object on top. -/
inductive NM where
  | eval (v : Json)
  | ret (r : Json)

noncomputable def NF.size : NF → Nat
  | .arr _ t => 2 * sizeOf t + 1
  | .obj _ _ t => 2 * sizeOf t + 1

noncomputable def NF.sizes : List NF → Nat
  | [] => 0
  | f :: fs => f.size + NF.sizes fs

noncomputable def NM.size : NM → Nat
  | .eval v => 2 * sizeOf v + 1
  | .ret _ => 0

def nRun : NM → List NF → Json
  | .eval (.arr .nil), K => nRun (.ret (.arr .nil)) K
  | .eval (.arr (.cons h t)), K => nRun (.eval h) (.arr [] t :: K)
  | .eval (.obj .nil), K => nRun (.ret (.obj .nil)) K
  | .eval (.obj (.cons k v t)), K => nRun (.eval v) (.obj [] k t :: K)
  | .eval v, K => nRun (.ret v) K
  | .ret r, [] => r
  | .ret r, .arr done .nil :: K => nRun (.ret (.arr (Items.ofListR (r :: done).reverse))) K
  | .ret r, .arr done (.cons h t) :: K => nRun (.eval h) (.arr (r :: done) t :: K)
  | .ret r, .obj done k .nil :: K =>
    nRun (.ret (.obj (Members.ofListR (sortFirst ((k, r) :: done).reverse)))) K
  | .ret r, .obj done k (.cons k' v t) :: K => nRun (.eval v) (.obj ((k, r) :: done) k' t :: K)
termination_by m K => m.size + NF.sizes K
decreasing_by
  all_goals simp only [NM.size, NF.sizes, NF.size, Json.arr.sizeOf_spec, Json.obj.sizeOf_spec,
    Json.Items.cons.sizeOf_spec, Json.Members.cons.sizeOf_spec, Json.Items.nil.sizeOf_spec,
    Json.Members.nil.sizeOf_spec]
  all_goals omega

mutual
theorem nRun_eval : ∀ (v : Json) (K : List NF), nRun (.eval v) K = nRun (.ret (norm v)) K
  | .null, K => by rw [nRun] <;> simp [norm]
  | .bool _, K => by rw [nRun] <;> simp [norm]
  | .num _ _, K => by rw [nRun] <;> simp [norm]
  | .numLit _, K => by rw [nRun] <;> simp [norm]
  | .str _, K => by rw [nRun] <;> simp [norm]
  | .arr .nil, K => by rw [nRun]; rfl
  | .arr (.cons h t), K => by
    rw [nRun, nRun_eval h, nRun_arr t]
    simp [norm, normItems, Items.toList, Items.ofList, items_ofList_toList]
  | .obj .nil, K => by rw [nRun]; rfl
  | .obj (.cons k v t), K => by
    rw [nRun, nRun_eval v, nRun_obj t]
    simp [norm, normMembers_eq, insAll_eq_sortL, sortFirst_eq, Members.toList]
theorem nRun_arr : ∀ (t : Json.Items) (done : List Json) (r : Json) (K : List NF),
    nRun (.ret r) (.arr done t :: K) =
      nRun (.ret (.arr (Items.ofList ((r :: done).reverse ++ (normItems t).toList)))) K
  | .nil, done, r, K => by
    rw [nRun]
    simp [normItems, Items.toList, Items.ofListR_eq]
  | .cons h t, done, r, K => by
    rw [nRun, nRun_eval h, nRun_arr t]
    simp [normItems, Items.toList]
theorem nRun_obj : ∀ (t : Json.Members) (done : List (String × Json)) (k : String) (r : Json) (K : List NF),
    nRun (.ret r) (.obj done k t :: K) =
      nRun (.ret (.obj (Members.ofList (sortL (((k, r) :: done).reverse
        ++ t.toList.map fun p => (p.1, norm p.2)))))) K
  | .nil, done, k, r, K => by
    rw [nRun]
    simp [Members.toList, Members.ofListR_eq, sortFirst_eq]
  | .cons k' v t, done, k, r, K => by
    rw [nRun, nRun_eval v, nRun_obj t]
    simp [Members.toList]
end

/-- `norm`, by the machine. -/
def normI (v : Json) : Json := nRun (.eval v) []

theorem normI_eq (v : Json) : normI v = norm v := by
  rw [normI, nRun_eval, nRun]

/-- `same`, by the machine and `beqI`. -/
def sameI (a b : Json) : Bool := beqI (normI a) (normI b)

theorem sameI_eq (a b : Json) : sameI a b = same a b := by
  rw [sameI, beqI_eq, normI_eq, normI_eq, same]

end Spec.Json
