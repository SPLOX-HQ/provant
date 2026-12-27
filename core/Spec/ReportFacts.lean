import Spec.Report
/-
Facts about the report, for the proof that the specification obeys the laws: exact rationals (sums
are exactly associative and commutative as pairs; `norm` is the one value in lowest terms), sorted
distinct lists, and the sums of rows.
-/
namespace Spec

namespace Report

/-! ## Exact rationals -/

/-- Two ratios are the same number. -/
def req (a b : Ratio) : Prop := a.num * b.den = b.num * a.den

theorem req_refl (a : Ratio) : req a a := rfl

theorem req_symm {a b : Ratio} (h : req a b) : req b a := h.symm

theorem req_trans {a b c : Ratio} (hb : 0 < b.den) (h1 : req a b) (h2 : req b c) : req a c := by
  unfold req at *
  have : (a.num * c.den) * b.den = (c.num * a.den) * b.den := by
    calc (a.num * c.den) * b.den = (a.num * b.den) * c.den := Nat.mul_right_comm _ _ _
      _ = (b.num * a.den) * c.den := by rw [h1]
      _ = (b.num * c.den) * a.den := Nat.mul_right_comm _ _ _
      _ = (c.num * b.den) * a.den := by rw [h2]
      _ = (c.num * a.den) * b.den := Nat.mul_right_comm _ _ _
  exact Nat.eq_of_mul_eq_mul_right hb this

theorem add_den_pos {a b : Ratio} (ha : 0 < a.den) (hb : 0 < b.den) : 0 < (Ratio.add a b).den :=
  Nat.mul_pos ha hb

theorem req_add {a a' b b' : Ratio} (h1 : req a a') (h2 : req b b') :
    req (Ratio.add a b) (Ratio.add a' b') := by
  unfold req Ratio.add at *
  simp only
  grind

theorem add_comm' (a b : Ratio) : Ratio.add a b = Ratio.add b a := by
  unfold Ratio.add
  congr 1 <;> grind

theorem add_assoc' (a b c : Ratio) : Ratio.add (Ratio.add a b) c = Ratio.add a (Ratio.add b c) := by
  unfold Ratio.add
  congr 1 <;> simp only <;> grind

theorem add_swap (a b s : Ratio) : Ratio.add a (Ratio.add b s) = Ratio.add b (Ratio.add a s) := by
  rw [← add_assoc', add_comm' a b, add_assoc']

theorem zero_add' (a : Ratio) : Ratio.add Ratio.zero a = a := by
  cases a; simp [Ratio.add, Ratio.zero]

/-- A ratio in lowest terms. -/
def Lowest (a : Ratio) : Prop := 0 < a.den ∧ Nat.gcd a.num a.den = 1

theorem norm_facts {r : Ratio} (h : 0 < r.den) : req r.norm r ∧ Lowest r.norm := by
  have hg : 0 < Nat.gcd r.num r.den := Nat.gcd_pos_of_pos_right _ h
  have hn : r.norm = ⟨r.num / Nat.gcd r.num r.den, r.den / Nat.gcd r.num r.den⟩ := by
    simp [Ratio.norm, Nat.ne_of_gt h]
  rw [hn]
  refine ⟨?_, ?_, ?_⟩
  · unfold req; simp only
    have e1 := Nat.div_mul_cancel (Nat.gcd_dvd_left r.num r.den)
    have e2 := Nat.div_mul_cancel (Nat.gcd_dvd_right r.num r.den)
    generalize r.num / Nat.gcd r.num r.den = x at *
    generalize r.den / Nat.gcd r.num r.den = y at *
    rw [← e1, ← e2]; grind
  · exact Nat.div_pos (Nat.le_of_dvd h (Nat.gcd_dvd_right _ _)) hg
  · exact Nat.coprime_div_gcd_div_gcd hg

theorem lowest_unique {a b : Ratio} (ha : Lowest a) (hb : Lowest b) (h : req a b) : a = b := by
  unfold req at h
  have d1 : a.den ∣ b.den := by
    have : a.den ∣ b.den * a.num := ⟨b.num, by rw [Nat.mul_comm b.den, h, Nat.mul_comm]⟩
    exact Nat.Coprime.dvd_of_dvd_mul_right (Nat.Coprime.symm ha.2) this
  have d2 : b.den ∣ a.den := by
    have : b.den ∣ a.den * b.num := ⟨a.num, by rw [Nat.mul_comm a.den, ← h, Nat.mul_comm]⟩
    exact Nat.Coprime.dvd_of_dvd_mul_right (Nat.Coprime.symm hb.2) this
  have hd : a.den = b.den := Nat.dvd_antisymm d1 d2
  rw [hd] at h
  have hn : a.num = b.num := Nat.eq_of_mul_eq_mul_right hb.1 h
  cases a; cases b; simp_all

theorem norm_unique {a b : Ratio} (ha : 0 < a.den) (hb : 0 < b.den) (h : req a b) :
    a.norm = b.norm := by
  apply lowest_unique (norm_facts ha).2 (norm_facts hb).2
  exact req_trans ha (norm_facts ha).1 (req_trans hb h (req_symm (norm_facts hb).1))

theorem norm_lowest {a : Ratio} (h : Lowest a) : a.norm = a :=
  lowest_unique (norm_facts h.1).2 h (norm_facts h.1).1

/-! ## Exact sums of lists -/

theorem rsum_cons (x : Ratio) (xs : List Ratio) : rsum (x :: xs) = Ratio.add x (rsum xs) := rfl

theorem rsum_append (xs ys : List Ratio) : rsum (xs ++ ys) = Ratio.add (rsum xs) (rsum ys) := by
  induction xs with
  | nil => simp [rsum, zero_add']
  | cons x xs ih => rw [List.cons_append, rsum_cons, ih, rsum_cons, add_assoc']

theorem foldr_perm {α β : Type} (f : α → β → β) (hs : ∀ a b s, f a (f b s) = f b (f a s)) (s : β)
    {l1 l2 : List α} (p : l1.Perm l2) : l1.foldr f s = l2.foldr f s := by
  induction p with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l => simp [hs]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem rsum_perm {xs ys : List Ratio} (p : xs.Perm ys) : rsum xs = rsum ys :=
  foldr_perm _ add_swap _ p

theorem rsum_den_pos (xs : List Ratio) (h : ∀ x ∈ xs, 0 < x.den) : 0 < (rsum xs).den := by
  induction xs with
  | nil => simp [rsum, Ratio.zero]
  | cons x xs ih =>
    rw [rsum_cons]
    exact add_den_pos (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

theorem req_rsum {α : Type} (L : List α) (f g : α → Ratio) (h : ∀ v ∈ L, req (f v) (g v)) :
    req (rsum (L.map f)) (rsum (L.map g)) := by
  induction L with
  | nil => exact req_refl _
  | cons v L ih =>
    simp only [List.map_cons, rsum_cons]
    exact req_add (h v (by simp)) (ih fun w hw => h w (by simp [hw]))

/-! ## Sorted distinct lists -/

section Sorted
variable {α : Type} [DecidableEq α] (lt : α → α → Bool)
set_option linter.unusedSectionVars false

theorem mem_insertUniq (x z : α) (l : List α) : z ∈ insertUniq lt x l ↔ z = x ∨ z ∈ l := by
  induction l with
  | nil => simp [insertUniq]
  | cons y ys ih =>
    unfold insertUniq
    by_cases h1 : x = y
    · subst h1; simp
    · by_cases h2 : lt x y = true
      · simp [h1, h2]
      · simp only [h1, h2, ite_false, Bool.false_eq_true, List.mem_cons, ih]
        constructor
        · rintro (h | h | h) <;> simp [h]
        · rintro (h | h | h) <;> simp [h]

theorem mem_sortUniq (z : α) (xs : List α) : z ∈ sortUniq lt xs ↔ z ∈ xs := by
  induction xs with
  | nil => simp [sortUniq]
  | cons x xs ih =>
    simp only [sortUniq, List.foldr_cons] at *
    rw [mem_insertUniq, ih]; simp

/-- `lt` is a strict total order on the elements satisfying `P`. -/
structure StrictOn (P : α → Prop) : Prop where
  total : ∀ a b, P a → P b → a ≠ b → lt a b = true ∨ lt b a = true
  trans : ∀ a b c, P a → P b → P c → lt a b = true → lt b c = true → lt a c = true
  asymm : ∀ a b, P a → P b → lt a b = true → lt b a = false

theorem pairwise_insertUniq {P : α → Prop} (o : StrictOn lt P) (x : α) (hx : P x) :
    ∀ l : List α, (∀ y ∈ l, P y) → l.Pairwise (fun a b => lt a b = true) →
      (insertUniq lt x l).Pairwise (fun a b => lt a b = true)
  | [], _, _ => by simp [insertUniq]
  | y :: ys, hl, hp => by
    have hy : P y := hl y (by simp)
    rw [List.pairwise_cons] at hp
    unfold insertUniq
    by_cases h1 : x = y
    · simp only [h1, ite_true]; exact List.pairwise_cons.2 hp
    · by_cases h2 : lt x y = true
      · simp only [h1, h2, ite_false, ite_true]
        refine List.pairwise_cons.2 ⟨?_, List.pairwise_cons.2 hp⟩
        intro z hz
        rcases List.mem_cons.1 hz with rfl | hz
        · exact h2
        · exact o.trans _ _ _ hx hy (hl z (by simp [hz])) h2 (hp.1 z hz)
      · simp only [h1, h2, ite_false, Bool.false_eq_true]
        have hyx : lt y x = true := by
          rcases o.total x y hx hy h1 with h | h
          · exact absurd h h2
          · exact h
        refine List.pairwise_cons.2 ⟨?_, pairwise_insertUniq o x hx ys
          (fun z hz => hl z (by simp [hz])) hp.2⟩
        intro z hz
        rcases (mem_insertUniq lt x z ys).1 hz with rfl | hz
        · exact hyx
        · exact hp.1 z hz

theorem pairwise_sortUniq {P : α → Prop} (o : StrictOn lt P) (xs : List α) (h : ∀ x ∈ xs, P x) :
    (sortUniq lt xs).Pairwise (fun a b => lt a b = true) := by
  induction xs with
  | nil => simp [sortUniq]
  | cons x xs ih =>
    simp only [sortUniq, List.foldr_cons]
    exact pairwise_insertUniq lt o x (h x (by simp)) _
      (fun y hy => h y (by simp [(mem_sortUniq lt y xs).1 hy]))
      (ih fun y hy => h y (by simp [hy]))

theorem sorted_unique {P : α → Prop} (o : StrictOn lt P) :
    ∀ l1 l2 : List α, (∀ y ∈ l1, P y) → (∀ y ∈ l2, P y) →
      l1.Pairwise (fun a b => lt a b = true) → l2.Pairwise (fun a b => lt a b = true) →
      (∀ z, z ∈ l1 ↔ z ∈ l2) → l1 = l2
  | [], [], _, _, _, _, _ => rfl
  | [], b :: _, _, _, _, _, hm => by simpa using (hm b).2 (by simp)
  | a :: _, [], _, _, _, _, hm => by simpa using (hm a).1 (by simp)
  | a :: l1, b :: l2, h1, h2, p1, p2, hm => by
    rw [List.pairwise_cons] at p1 p2
    have pa := h1 a (by simp)
    have pb := h2 b (by simp)
    have hab : a = b := by
      refine Classical.byContradiction fun hne => ?_
      have ha2 : a ∈ l2 := by
        rcases List.mem_cons.1 ((hm a).1 (by simp)) with h | h
        · exact absurd h hne
        · exact h
      have hb1 : b ∈ l1 := by
        rcases List.mem_cons.1 ((hm b).2 (by simp)) with h | h
        · exact absurd h.symm hne
        · exact h
      have := o.asymm _ _ pa pb (p1.1 b hb1)
      rw [p2.1 a ha2] at this; exact absurd this (by simp)
    subst hab
    have irr : ∀ z, z ∈ l1 → z ≠ a := fun z hz he => by
      subst he; have := o.asymm _ _ pa pa (p1.1 z hz); rw [p1.1 z hz] at this; simp at this
    have irr2 : ∀ z, z ∈ l2 → z ≠ a := fun z hz he => by
      subst he; have := o.asymm _ _ pa pa (p2.1 z hz); rw [p2.1 z hz] at this; simp at this
    congr 1
    refine sorted_unique o l1 l2 (fun y hy => h1 y (by simp [hy])) (fun y hy => h2 y (by simp [hy]))
      p1.2 p2.2 fun z => ⟨fun hz => ?_, fun hz => ?_⟩
    · rcases List.mem_cons.1 ((hm z).1 (by simp [hz])) with h | h
      · exact absurd h (irr z hz)
      · exact h
    · rcases List.mem_cons.1 ((hm z).2 (by simp [hz])) with h | h
      · exact absurd h (irr2 z hz)
      · exact h

theorem sortUniq_perm {P : α → Prop} (o : StrictOn lt P) {xs ys : List α} (p : xs.Perm ys)
    (h : ∀ x ∈ xs, P x) : sortUniq lt xs = sortUniq lt ys := by
  have h' : ∀ y ∈ ys, P y := fun y hy => h y (p.mem_iff.2 hy)
  apply sorted_unique lt o _ _ (fun y hy => h y ((mem_sortUniq lt y xs).1 hy))
    (fun y hy => h' y ((mem_sortUniq lt y ys).1 hy))
    (pairwise_sortUniq lt o xs h) (pairwise_sortUniq lt o ys h')
  intro z; rw [mem_sortUniq, mem_sortUniq]; exact p.mem_iff

theorem nodup_sortUniq {P : α → Prop} (o : StrictOn lt P) (xs : List α) (h : ∀ x ∈ xs, P x) :
    (sortUniq lt xs).Nodup := by
  have hp := pairwise_sortUniq lt o xs h
  refine hp.imp_of_mem ?_
  intro a b ha hb hab he
  subst he
  have pa := h a ((mem_sortUniq lt a xs).1 ha)
  have := o.asymm _ _ pa pa hab; rw [hab] at this; simp at this

end Sorted

theorem keyLt_strict : StrictOn keyLt (fun _ => True) where
  total a b _ _ hne := by
    cases a <;> cases b <;> simp_all [keyLt]
    rename_i a b
    by_cases h1 : a < b
    · exact Or.inl h1
    · right
      by_cases h2 : b < a
      · exact h2
      · exact absurd (String.le_antisymm (String.not_lt.1 h2) (String.not_lt.1 h1)) hne
  trans a b c _ _ _ h1 h2 := by
    cases a <;> cases b <;> cases c <;> simp_all [keyLt]
    exact String.lt_trans h1 h2
  asymm a b _ _ h := by
    cases a <;> cases b <;> simp_all [keyLt]
    exact String.lt_asymm h

/-! ## Rows and units -/

/-- A unit with no credits rate of denominator 0. -/
def GoodU : BillingUnit → Prop
  | .credits q => 0 < q.den
  | _ => True

/-- A row with no denominator 0: what `report` accepts. -/
def Good (r : LedgerRecord) : Prop :=
  0 < r.record.cost.den ∧ 0 < r.record.charge.den ∧ GoodU r.record.unit

/-- A unit as a charge entry shows it: a credits rate in lowest terms. -/
def NormU : BillingUnit → Prop
  | .credits q => Lowest q
  | _ => True

theorem defect_none (i : Nat) (r : LedgerRecord) : defect i r = none ↔ Good r := by
  unfold defect Good
  rcases r with ⟨⟨_, _, _, _, _, _, _, _, cost, _, charge, unit, _, _, _, _, _, _⟩, _⟩
  simp only
  by_cases h1 : cost.den = 0
  · simp [h1]
  · by_cases h2 : charge.den = 0
    · simp [h1, h2]
    · cases unit with
      | credits q => by_cases h3 : q.den = 0 <;> simp [h1, h2, h3, GoodU] <;> omega
      | _ => simp [h1, h2, GoodU] <;> omega

theorem firstDefect_none (i : Nat) (rows : List LedgerRecord) :
    firstDefect i rows = none ↔ ∀ r ∈ rows, Good r := by
  induction rows generalizing i with
  | nil => simp [firstDefect]
  | cons r rs ih =>
    simp only [firstDefect, Option.or_eq_none_iff, defect_none, ih, List.mem_cons, forall_eq_or_imp]

theorem defect_some {i : Nat} {r : LedgerRecord} {e : LedgerError} (h : defect i r = some e) :
    ∃ p, e = .zeroDenominator p := by
  unfold defect at h
  split at h
  · cases h; exact ⟨_, rfl⟩
  · split at h
    · cases h; exact ⟨_, rfl⟩
    · split at h
      · split at h
        · cases h; exact ⟨_, rfl⟩
        · cases h
      · cases h

theorem firstDefect_some {i : Nat} {rows : List LedgerRecord} {e : LedgerError}
    (h : firstDefect i rows = some e) : ∃ p, e = .zeroDenominator p := by
  induction rows generalizing i with
  | nil => simp [firstDefect] at h
  | cons r rs ih =>
    simp only [firstDefect] at h
    cases hd : defect i r with
    | some e' => rw [hd] at h; simp at h; subst h; exact defect_some hd
    | none => rw [hd] at h; simp at h; exact ih h

theorem normU_unitOf {u : BillingUnit} (h : GoodU u) : NormU (unitOf u) := by
  cases u <;> simp [unitOf, NormU] <;> exact (norm_facts h).2

theorem goodU_of_normU {u : BillingUnit} (h : NormU u) : GoodU u := by
  cases u <;> simp_all [NormU, GoodU, Lowest]

theorem unitLt_strict : StrictOn unitLt NormU where
  total a b ha hb hne := by
    cases a <;> cases b <;> simp_all [unitLt, unitRank, Ratio.lt]
    rename_i x y
    rcases Nat.lt_trichotomy (x.num * y.den) (y.num * x.den) with h | h | h
    · exact Or.inl h
    · exact absurd (lowest_unique ha hb h) hne
    · exact Or.inr h
  trans a b c ha hb hc h1 h2 := by
    cases a <;> cases b <;> cases c <;> simp_all [unitLt, unitRank, Ratio.lt]
    rename_i x y z
    have hx := ha.1; have hy := hb.1; have hz := hc.1
    have s1 : x.num * y.den * z.den < y.num * x.den * z.den := Nat.mul_lt_mul_of_pos_right h1 hz
    have s2 : y.num * z.den * x.den < z.num * y.den * x.den := Nat.mul_lt_mul_of_pos_right h2 hx
    have e1 : y.num * x.den * z.den = y.num * z.den * x.den := Nat.mul_right_comm _ _ _
    have e2 : x.num * y.den * z.den = x.num * z.den * y.den := Nat.mul_right_comm _ _ _
    have e3 : z.num * y.den * x.den = z.num * x.den * y.den := Nat.mul_right_comm _ _ _
    have : x.num * z.den * y.den < z.num * x.den * y.den := by
      rw [← e2, ← e3]; exact Nat.lt_trans s1 (e1 ▸ s2)
    exact Nat.lt_of_mul_lt_mul_right this
  asymm a b _ _ h := by
    cases a <;> cases b <;> simp_all [unitLt, unitRank, Ratio.lt]
    exact Nat.le_of_lt h

/-- A unit and a shown unit are the same unit exactly when the first is shown as the second. -/
theorem sameUnit_iff {x v : BillingUnit} (hx : GoodU x) (hv : NormU v) :
    sameUnit x v = true ↔ unitOf x = v := by
  cases x <;> cases v <;> simp [sameUnit, unitOf] at *
  rename_i a w
  constructor
  · intro h
    rw [norm_unique hx hv.1 h, norm_lowest hv]
  · intro h
    subst h
    exact req_symm (norm_facts hx).1

/-- Showing a unit does not change which units it is the same as. -/
theorem sameUnit_unitOf {x : BillingUnit} (hx : GoodU x) (u : BillingUnit) :
    sameUnit (unitOf x) u = sameUnit x u := by
  cases x <;> cases u <;> simp [sameUnit, unitOf, GoodU] at *
  rename_i a b
  rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]
  have hn := (norm_facts hx)
  have hd := hn.2.1
  have hr : a.norm.num * a.den = a.num * a.norm.den := hn.1
  constructor
  · intro h
    have : (a.num * b.den) * a.norm.den = (b.num * a.den) * a.norm.den := by
      calc (a.num * b.den) * a.norm.den = (a.num * a.norm.den) * b.den := Nat.mul_right_comm _ _ _
        _ = (a.norm.num * a.den) * b.den := by rw [hr]
        _ = (a.norm.num * b.den) * a.den := Nat.mul_right_comm _ _ _
        _ = (b.num * a.norm.den) * a.den := by rw [h]
        _ = (b.num * a.den) * a.norm.den := Nat.mul_right_comm _ _ _
    exact Nat.eq_of_mul_eq_mul_right hd this
  · intro h
    have : (a.norm.num * b.den) * a.den = (b.num * a.norm.den) * a.den := by
      calc (a.norm.num * b.den) * a.den = (a.norm.num * a.den) * b.den := Nat.mul_right_comm _ _ _
        _ = (a.num * a.norm.den) * b.den := by rw [hr]
        _ = (a.num * b.den) * a.norm.den := Nat.mul_right_comm _ _ _
        _ = (b.num * a.den) * a.norm.den := by rw [h]
        _ = (b.num * a.norm.den) * a.den := Nat.mul_right_comm _ _ _
    exact Nat.eq_of_mul_eq_mul_right hx this

/-! ## Sums of rows -/

theorem addTokens_swap (a b s : UsageRecord) :
    addTokens a (addTokens b s) = addTokens b (addTokens a s) := by
  simp only [addTokens]; congr 1 <;> omega

theorem tokSum_perm {xs ys : List LedgerRecord} (p : xs.Perm ys) : tokSum xs = tokSum ys := by
  unfold tokSum
  exact foldr_perm (fun r acc => addTokens r.record.metered.tokens acc)
    (fun a b s => addTokens_swap _ _ s) _ p

theorem tokSum_append (xs ys : List LedgerRecord) :
    tokSum (xs ++ ys) = addTokens (tokSum xs) (tokSum ys) := by
  induction xs with
  | nil => simp only [tokSum, List.nil_append, List.foldr_nil, addTokens]; simp
  | cons x xs ih =>
    simp only [tokSum, List.cons_append, List.foldr_cons] at *
    rw [ih]; simp only [addTokens]; congr 1 <;> omega

/-- The exact sum of the charges of the rows a predicate selects. -/
def chargeSum (xs : List LedgerRecord) (p : LedgerRecord → Bool) : Ratio :=
  rsum ((xs.filter p).map (·.record.charge))

theorem chargeSum_congr {xs : List LedgerRecord} {p q : LedgerRecord → Bool}
    (h : ∀ r ∈ xs, p r = q r) : chargeSum xs p = chargeSum xs q := by
  unfold chargeSum; rw [List.filter_congr h]

theorem chargeSum_false (xs : List LedgerRecord) : chargeSum xs (fun _ => false) = Ratio.zero := by
  unfold chargeSum
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa [List.filter_cons] using ih

theorem chargeSum_split (xs : List LedgerRecord) (p q : LedgerRecord → Bool) :
    chargeSum xs p = Ratio.add (chargeSum xs (fun r => p r && q r)) (chargeSum xs (fun r => p r && !q r)) := by
  induction xs with
  | nil => simp [chargeSum, rsum, zero_add']
  | cons x xs ih =>
    unfold chargeSum at *
    cases hp : p x <;> cases hq : q x <;> simp [List.filter_cons, hp, hq, rsum_cons, ih]
    all_goals first | exact add_swap _ _ _ | rw [add_assoc']

theorem chargeSum_den_pos (xs : List LedgerRecord) (hg : ∀ r ∈ xs, Good r) (p : LedgerRecord → Bool) :
    0 < (chargeSum xs p).den := by
  apply rsum_den_pos
  intro x hx
  rcases List.mem_map.1 hx with ⟨r, hr, rfl⟩
  exact (hg r (List.mem_filter.1 hr).1).2.1

/-- The units shown for rows. -/
def units (xs : List LedgerRecord) : List BillingUnit :=
  sortUniq unitLt (xs.map fun r => unitOf r.record.unit)

theorem units_norm (xs : List LedgerRecord) (hg : ∀ r ∈ xs, Good r) :
    ∀ v ∈ xs.map (fun r => unitOf r.record.unit), NormU v := by
  intro v hv
  rcases List.mem_map.1 hv with ⟨r, hr, rfl⟩
  exact normU_unitOf (hg r hr).2.2

theorem sums_eq (xs : List LedgerRecord) : sums xs =
    { requests := xs.length, tokens := tokSum xs, cost := (rsum (xs.map (·.record.cost))).norm,
      charges := (units xs).map fun u => ⟨u, (chargeSum xs fun r => sameUnit r.record.unit u).norm⟩ } :=
  rfl

theorem sums_perm {xs ys : List LedgerRecord} (p : xs.Perm ys) (hg : ∀ r ∈ xs, Good r) :
    sums xs = sums ys := by
  rw [sums_eq, sums_eq]
  have hu : units xs = units ys := sortUniq_perm unitLt unitLt_strict (p.map _) (units_norm xs hg)
  rw [p.length_eq, tokSum_perm p, rsum_perm (p.map _), hu]
  congr 1
  apply List.map_congr_left
  intro u _
  unfold chargeSum
  rw [rsum_perm ((p.filter _).map _)]

/-- The core of `entry_sum`: the charges of the shown units in `U` that are the same unit as `u`
add up exactly to the charges of the rows the same unit as `u` and shown in `U`. -/
theorem units_sum (xs : List LedgerRecord) (hg : ∀ r ∈ xs, Good r) (u : BillingUnit) :
    ∀ U : List BillingUnit, U.Nodup → (∀ v ∈ U, NormU v) →
      rsum ((U.filter fun v => sameUnit v u).map fun v => chargeSum xs fun r => sameUnit r.record.unit v)
        = chargeSum xs fun r => sameUnit r.record.unit u && Decidable.decide (unitOf r.record.unit ∈ U)
  | [], _, _ => by
    rw [chargeSum_congr (q := fun _ => false) (by intro r _; simp), chargeSum_false]; rfl
  | v :: U, hn, hv => by
    have hvU : v ∉ U := (List.nodup_cons.1 hn).1
    have ih := units_sum xs hg u U (List.nodup_cons.1 hn).2 (fun w hw => hv w (by simp [hw]))
    have nv : NormU v := hv v (by simp)
    rw [chargeSum_split xs _ (fun r => Decidable.decide (unitOf r.record.unit = v))]
    have e2 : chargeSum xs (fun r => (sameUnit r.record.unit u && Decidable.decide (unitOf r.record.unit ∈ v :: U)) &&
        !Decidable.decide (unitOf r.record.unit = v)) =
        chargeSum xs (fun r => sameUnit r.record.unit u && Decidable.decide (unitOf r.record.unit ∈ U)) := by
      apply chargeSum_congr
      intro r _
      by_cases h : unitOf r.record.unit = v
      · subst h; simp [hvU]
      · simp [h]
    rw [e2, ← ih]
    have e1 : chargeSum xs (fun r => (sameUnit r.record.unit u && Decidable.decide (unitOf r.record.unit ∈ v :: U)) &&
        Decidable.decide (unitOf r.record.unit = v)) =
        if sameUnit v u = true then chargeSum xs (fun r => sameUnit r.record.unit v)
        else chargeSum xs (fun _ => false) := by
      split
      · rename_i hvu
        apply chargeSum_congr
        intro r hr
        have gu := (hg r hr).2.2
        by_cases h : unitOf r.record.unit = v
        · have := (sameUnit_iff gu nv).2 h
          rw [← sameUnit_unitOf gu, h]; simp [hvu, this]
        · have : sameUnit r.record.unit v = false := by
            cases hs : sameUnit r.record.unit v
            · rfl
            · exact absurd ((sameUnit_iff gu nv).1 hs) h
          simp [h, this]
      · rename_i hvu
        apply chargeSum_congr
        intro r hr
        have gu := (hg r hr).2.2
        by_cases h : unitOf r.record.unit = v
        · rw [← sameUnit_unitOf gu, h]; simp [hvu]
        · simp [h]
    rw [e1]
    by_cases hvu : sameUnit v u = true
    · simp [hvu, List.filter_cons, rsum_cons]
    · simp [hvu, List.filter_cons, chargeSum_false, zero_add']

/-- The sum of a unit's charge entries. -/
def entrySum (cs : List UnitCharge) (u : BillingUnit) : Ratio :=
  rsum ((cs.filter fun c => sameUnit c.unit u).map (·.charge))

/-- The charge entries of the sums of good rows the same unit as `u` add up to the charges of the
rows the same unit as `u`. -/
theorem entry_sum (xs : List LedgerRecord) (hg : ∀ r ∈ xs, Good r) (u : BillingUnit) :
    req (entrySum (sums xs).charges u) (chargeSum xs fun r => sameUnit r.record.unit u) := by
  have hall : (∀ v ∈ units xs, NormU v) := fun v hv =>
    units_norm xs hg v ((mem_sortUniq unitLt v _).1 hv)
  have hcore := units_sum xs hg u (units xs) (nodup_sortUniq unitLt unitLt_strict _ (units_norm xs hg)) hall
  have hfull : chargeSum xs (fun r => sameUnit r.record.unit u && Decidable.decide (unitOf r.record.unit ∈ units xs))
      = chargeSum xs (fun r => sameUnit r.record.unit u) := by
    apply chargeSum_congr
    intro r hr
    have : unitOf r.record.unit ∈ units xs :=
      (mem_sortUniq unitLt _ _).2 (List.mem_map.2 ⟨r, hr, rfl⟩)
    simp [this]
  rw [hfull] at hcore
  rw [← hcore, entrySum, sums_eq]
  simp only [List.filter_map, List.map_map, Function.comp_def]
  apply req_trans (b := rsum ((List.filter (fun v => sameUnit v u) (units xs)).map
      fun v => chargeSum xs fun r => sameUnit r.record.unit v))
  · apply rsum_den_pos
    intro x hx
    rcases List.mem_map.1 hx with ⟨v, _, rfl⟩
    exact chargeSum_den_pos xs hg _
  · apply req_rsum
    intro v _
    exact (norm_facts (chargeSum_den_pos xs hg _)).1
  · exact req_refl _

/-- Consecutive periods split the rows of their union. -/
theorem period_split (xs : List LedgerRecord) {a b c : Nat} (hab : a ≤ b) (hbc : b ≤ c) :
    (xs.filter (inPeriod a c)).Perm (xs.filter (inPeriod a b) ++ xs.filter (inPeriod b c)) := by
  induction xs with
  | nil => simp
  | cons r rs ih =>
    simp only [List.filter_cons]
    by_cases h1 : r.time < b
    · by_cases h0 : a ≤ r.time
      · have e1 : inPeriod a c r = true := by simp [inPeriod]; omega
        have e2 : inPeriod a b r = true := by simp [inPeriod]; omega
        have e3 : inPeriod b c r = false := by simp [inPeriod]; omega
        rw [e1, e2, e3]; simp only [ite_true, Bool.false_eq_true, ite_false, List.cons_append]
        exact ih.cons r
      · have e1 : inPeriod a c r = false := by simp [inPeriod]; omega
        have e2 : inPeriod a b r = false := by simp [inPeriod]; omega
        have e3 : inPeriod b c r = false := by simp [inPeriod]; omega
        rw [e1, e2, e3]; simp only [Bool.false_eq_true, ite_false]
        exact ih
    · by_cases h2 : r.time < c
      · have e1 : inPeriod a c r = true := by simp [inPeriod]; omega
        have e2 : inPeriod a b r = false := by simp [inPeriod]; omega
        have e3 : inPeriod b c r = true := by simp [inPeriod]; omega
        rw [e1, e2, e3]; simp only [ite_true, Bool.false_eq_true, ite_false]
        exact (ih.cons r).trans List.perm_middle.symm
      · have e1 : inPeriod a c r = false := by simp [inPeriod]; omega
        have e2 : inPeriod a b r = false := by simp [inPeriod]; omega
        have e3 : inPeriod b c r = false := by simp [inPeriod]; omega
        rw [e1, e2, e3]; simp only [Bool.false_eq_true, ite_false]
        exact ih

end Report

end Spec
