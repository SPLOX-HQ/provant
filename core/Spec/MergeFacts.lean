import Spec.ReportFacts
import Spec.ReportMerge
/-
Facts about the merge of reports, for the proof that the specification obeys the laws: which inputs
have no zero denominator, sums lists of the same value (`SV`) add to the same sums (`canon`), and
the merge depends on its parts only through those values (`merge_cong`).
-/
namespace Spec

namespace Report

/-! ## Inputs with no zero denominator -/

def GoodC (c : UnitCharge) : Prop := 0 < c.charge.den ∧ GoodU c.unit
def GoodS (s : ReportSums) : Prop := 0 < s.cost.den ∧ ∀ c ∈ s.charges, GoodC c
def GoodP (p : ReportPart) : Prop := (∀ g ∈ p.groups, GoodS g.sums) ∧ GoodS p.total

theorem unitZero_false (u : BillingUnit) : unitZero u = false ↔ GoodU u := by
  cases u <;> simp [unitZero, GoodU] <;> omega

theorem chargesZero_none (pre : String) (j : Nat) (cs : List UnitCharge) :
    chargesZero pre j cs = none ↔ ∀ c ∈ cs, GoodC c := by
  induction cs generalizing j with
  | nil => simp [chargesZero]
  | cons c cs ih =>
    simp only [chargesZero, List.mem_cons, forall_eq_or_imp]
    by_cases h1 : c.charge.den = 0
    · simp [h1, GoodC]
    · by_cases h2 : unitZero c.unit = true
      · have : ¬ GoodU c.unit := fun h => by rw [(unitZero_false _).2 h] at h2; simp at h2
        simp [h1, h2, this, GoodC]
      · have h2' : unitZero c.unit = false := by simpa using h2
        have g2 := (unitZero_false _).1 h2'
        simp only [h1, h2', if_false, Bool.false_eq_true, ih]
        exact ⟨fun h => ⟨⟨Nat.pos_of_ne_zero h1, g2⟩, h⟩, fun h => h.2⟩

theorem sumsZero_none (pre : String) (s : ReportSums) : sumsZero pre s = none ↔ GoodS s := by
  unfold sumsZero GoodS
  by_cases h : s.cost.den = 0
  · simp [h]
  · simp [h, chargesZero_none]; omega

theorem groupsZero_none (i j : Nat) (gs : List ReportGroup) :
    groupsZero i j gs = none ↔ ∀ g ∈ gs, GoodS g.sums := by
  induction gs generalizing j with
  | nil => simp [groupsZero]
  | cons g gs ih =>
    simp only [groupsZero, List.mem_cons, forall_eq_or_imp]
    cases h : sumsZero ("parts[" ++ toString i ++ "].groups[" ++ toString j ++ "].sums") g.sums with
    | some p =>
      have : ¬ GoodS g.sums := fun hg => by rw [(sumsZero_none _ _).2 hg] at h; cases h
      simp [this]
    | none => simp [(sumsZero_none _ _).1 h, ih]

theorem partsZero_none (i : Nat) (ps : List ReportPart) :
    partsZero i ps = none ↔ ∀ p ∈ ps, GoodP p := by
  induction ps generalizing i with
  | nil => simp [partsZero]
  | cons p ps ih =>
    simp only [partsZero, List.mem_cons, forall_eq_or_imp]
    cases h : groupsZero i 0 p.groups with
    | some e =>
      have : ¬ ∀ g ∈ p.groups, GoodS g.sums := fun hg => by rw [(groupsZero_none _ _ _).2 hg] at h; cases h
      simp [this, GoodP]
    | none =>
      cases h2 : sumsZero ("parts[" ++ toString i ++ "].total") p.total with
      | some e =>
        have : ¬ GoodS p.total := fun hg => by rw [(sumsZero_none _ _).2 hg] at h2; cases h2
        simp [this, GoodP]
      | none =>
        simp only [ih]
        exact ⟨fun hps => ⟨⟨(groupsZero_none _ _ _).1 h, (sumsZero_none _ _).1 h2⟩, hps⟩, fun h' => h'.2⟩

theorem partsZero_append_some {i : Nat} {ps : List ReportPart} {x : String} (qs : List ReportPart)
    (h : partsZero i ps = some x) : partsZero i (ps ++ qs) = some x := by
  induction ps generalizing i with
  | nil => simp [partsZero] at h
  | cons p ps ih =>
    simp only [List.cons_append, partsZero] at *
    split at h
    · simpa [*] using h
    · split at h
      · exact h
      · exact ih h

/-! ## Charge entries read as rows -/

def rowOf (c : UnitCharge) : LedgerRecord :=
  ⟨⟨"", "", "", none, "", "", "", ⟨⟨0, 0, 0, 0, 0⟩, 0, ⟨0, 1⟩, []⟩, ⟨0, 1⟩, none, c.charge, c.unit,
    .count, none, [], none, [], ⟨false, false⟩⟩, 0⟩

def chRows (cs : List UnitCharge) : List LedgerRecord := cs.map rowOf

theorem good_chRows {cs : List UnitCharge} (h : ∀ c ∈ cs, GoodC c) : ∀ r ∈ chRows cs, Good r := by
  intro r hr
  rcases List.mem_map.1 hr with ⟨c, hc, rfl⟩
  exact ⟨by simp [rowOf], (h c hc).1, (h c hc).2⟩

theorem addSums_charges (ss : List ReportSums) :
    (addSums ss).charges = (sums (chRows (ss.flatMap (·.charges)))).charges := by
  simp [addSums, sums, chRows, List.filter_map, List.map_map, Function.comp_def, rowOf]

theorem chargeSum_append (A B : List LedgerRecord) (p : LedgerRecord → Bool) :
    chargeSum (A ++ B) p = Ratio.add (chargeSum A p) (chargeSum B p) := by
  unfold chargeSum; rw [List.filter_append, List.map_append, rsum_append]

theorem unitOf_normU {u : BillingUnit} (h : NormU u) : unitOf u = u := by
  cases u <;> simp [unitOf]; exact norm_lowest h

/-! ## Rows of the same value -/

/-- Two lists of rows show the same units and the same charge per unit. -/
def CV (A B : List LedgerRecord) : Prop :=
  (∀ v, v ∈ A.map (fun r => unitOf r.record.unit) ↔ v ∈ B.map (fun r => unitOf r.record.unit)) ∧
  ∀ u, req (chargeSum A fun r => sameUnit r.record.unit u) (chargeSum B fun r => sameUnit r.record.unit u)

theorem CV_refl (A : List LedgerRecord) : CV A A := ⟨fun _ => Iff.rfl, fun _ => req_refl _⟩

theorem CV_symm {A B : List LedgerRecord} (h : CV A B) : CV B A :=
  ⟨fun v => (h.1 v).symm, fun u => req_symm (h.2 u)⟩

theorem CV_trans {A B C : List LedgerRecord} (hB : ∀ r ∈ B, Good r) (h1 : CV A B) (h2 : CV B C) :
    CV A C :=
  ⟨fun v => (h1.1 v).trans (h2.1 v), fun u => req_trans (chargeSum_den_pos B hB _) (h1.2 u) (h2.2 u)⟩

theorem CV_append {A B C D : List LedgerRecord} (h1 : CV A B) (h2 : CV C D) : CV (A ++ C) (B ++ D) := by
  refine ⟨fun v => ?_, fun u => ?_⟩
  · simp only [List.map_append, List.mem_append]; rw [h1.1 v, h2.1 v]
  · rw [chargeSum_append, chargeSum_append]; exact req_add (h1.2 u) (h2.2 u)

theorem CV_perm {A B : List LedgerRecord} (p : A.Perm B) : CV A B := by
  refine ⟨fun v => (p.map _).mem_iff, fun u => ?_⟩
  unfold chargeSum; rw [rsum_perm ((p.filter _).map _)]; exact req_refl _

theorem charges_canon {A B : List LedgerRecord} (hA : ∀ r ∈ A, Good r) (hB : ∀ r ∈ B, Good r)
    (h : CV A B) : (sums A).charges = (sums B).charges := by
  rw [sums_eq, sums_eq]
  have hu : units A = units B := by
    apply sorted_unique unitLt unitLt_strict _ _
      (fun y hy => units_norm A hA y ((mem_sortUniq unitLt y _).1 hy))
      (fun y hy => units_norm B hB y ((mem_sortUniq unitLt y _).1 hy))
      (pairwise_sortUniq unitLt unitLt_strict _ (units_norm A hA))
      (pairwise_sortUniq unitLt unitLt_strict _ (units_norm B hB))
    intro z; rw [mem_sortUniq, mem_sortUniq]; exact h.1 z
  simp only
  rw [hu]
  apply List.map_congr_left
  intro u _
  rw [norm_unique (chargeSum_den_pos A hA _) (chargeSum_den_pos B hB _) (h.2 u)]

theorem chargeSum_chRows (cs : List UnitCharge) (u : BillingUnit) :
    chargeSum (chRows cs) (fun r => sameUnit r.record.unit u) = entrySum cs u := by
  simp [chargeSum, entrySum, chRows, List.filter_map, List.map_map, Function.comp_def, rowOf]

theorem CV_sums (X : List LedgerRecord) (hX : ∀ r ∈ X, Good r) : CV (chRows (sums X).charges) X := by
  refine ⟨fun v => ?_, fun u => ?_⟩
  · have e : (chRows (sums X).charges).map (fun r => unitOf r.record.unit) = (units X).map unitOf := by
      simp [chRows, sums_eq, rowOf, List.map_map, Function.comp_def]
    rw [e]
    have e2 : (units X).map unitOf = units X := by
      conv => rhs; rw [← List.map_id (units X)]
      apply List.map_congr_left
      intro w hw
      exact unitOf_normU (units_norm X hX w ((mem_sortUniq unitLt w _).1 hw))
    rw [e2]; unfold units; exact mem_sortUniq unitLt v _
  · rw [chargeSum_chRows]; exact entry_sum X hX u

theorem good_sums {X : List LedgerRecord} (hX : ∀ r ∈ X, Good r) : GoodS (sums X) := by
  rw [sums_eq]
  refine ⟨(norm_facts (rsum_den_pos _ ?_)).2.1, ?_⟩
  · intro x hx; rcases List.mem_map.1 hx with ⟨r, hr, rfl⟩; exact (hX r hr).1
  · intro c hc
    rcases List.mem_map.1 hc with ⟨u, hu, rfl⟩
    exact ⟨(norm_facts (chargeSum_den_pos X hX _)).2.1,
      goodU_of_normU (units_norm X hX u ((mem_sortUniq unitLt u _).1 hu))⟩

/-! ## Lists of sums of the same value -/

def nreq (xs : List ReportSums) : Nat := (xs.map (·.requests)).foldr Nat.add 0
def ntok (xs : List ReportSums) : UsageRecord := xs.foldr (fun s acc => addTokens s.tokens acc) ⟨0, 0, 0, 0, 0⟩
def cval (xs : List ReportSums) : Ratio := rsum (xs.map (·.cost))
def chs (xs : List ReportSums) : List LedgerRecord := chRows (xs.flatMap (·.charges))
def GoodSs (xs : List ReportSums) : Prop := ∀ s ∈ xs, GoodS s

/-- Same requests, tokens, cost value, units and charge value per unit. -/
def SV (xs ys : List ReportSums) : Prop :=
  nreq xs = nreq ys ∧ ntok xs = ntok ys ∧ req (cval xs) (cval ys) ∧ CV (chs xs) (chs ys)

theorem good_chs {xs : List ReportSums} (h : GoodSs xs) : ∀ r ∈ chs xs, Good r := by
  apply good_chRows
  intro c hc
  rcases List.mem_flatMap.1 hc with ⟨s, hs, hc⟩
  exact (h s hs).2 c hc

theorem cval_den {xs : List ReportSums} (h : GoodSs xs) : 0 < (cval xs).den := by
  apply rsum_den_pos
  intro x hx; rcases List.mem_map.1 hx with ⟨s, hs, rfl⟩; exact (h s hs).1

theorem canon {xs ys : List ReportSums} (hx : GoodSs xs) (hy : GoodSs ys) (h : SV xs ys) :
    addSums xs = addSums ys := by
  have hc : (addSums xs).charges = (addSums ys).charges := by
    rw [addSums_charges, addSums_charges]
    exact charges_canon (good_chs hx) (good_chs hy) h.2.2.2
  have e1 : (addSums xs).requests = (addSums ys).requests := h.1
  have e2 : (addSums xs).tokens = (addSums ys).tokens := h.2.1
  have e3 : (addSums xs).cost = (addSums ys).cost := norm_unique (cval_den hx) (cval_den hy) h.2.2.1
  revert hc e1 e2 e3
  generalize addSums xs = a
  generalize addSums ys = b
  intro hc e1 e2 e3
  cases a; cases b; simp_all

theorem SV_refl (xs : List ReportSums) : SV xs xs := ⟨rfl, rfl, req_refl _, CV_refl _⟩

theorem SV_symm {xs ys : List ReportSums} (h : SV xs ys) : SV ys xs :=
  ⟨h.1.symm, h.2.1.symm, req_symm h.2.2.1, CV_symm h.2.2.2⟩

theorem SV_trans {xs ys zs : List ReportSums} (hy : GoodSs ys) (h1 : SV xs ys) (h2 : SV ys zs) :
    SV xs zs :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, req_trans (cval_den hy) h1.2.2.1 h2.2.2.1,
    CV_trans (good_chs hy) h1.2.2.2 h2.2.2.2⟩

theorem nreq_append (a c : List ReportSums) : nreq (a ++ c) = nreq a + nreq c := by
  induction a with
  | nil => simp [nreq]
  | cons x a ih => simp only [nreq, List.cons_append, List.map_cons, List.foldr_cons] at *; rw [ih]; simp [Nat.add_assoc]

theorem ntok_append (a c : List ReportSums) : ntok (a ++ c) = addTokens (ntok a) (ntok c) := by
  induction a with
  | nil => simp only [ntok, List.nil_append, List.foldr_nil, addTokens]; simp
  | cons x a ih =>
    simp only [ntok, List.cons_append, List.foldr_cons] at *
    rw [ih]; simp only [addTokens]; congr 1 <;> omega

theorem cval_append (a c : List ReportSums) : cval (a ++ c) = Ratio.add (cval a) (cval c) := by
  unfold cval; rw [List.map_append, rsum_append]

theorem chs_append (a c : List ReportSums) : chs (a ++ c) = chs a ++ chs c := by
  simp [chs, chRows, List.flatMap_append]

theorem SV_append {a b c d : List ReportSums} (h1 : SV a b) (h2 : SV c d) : SV (a ++ c) (b ++ d) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [nreq_append, nreq_append, h1.1, h2.1]
  · rw [ntok_append, ntok_append, h1.2.1, h2.2.1]
  · rw [cval_append, cval_append]; exact req_add h1.2.2.1 h2.2.2.1
  · rw [chs_append, chs_append]; exact CV_append h1.2.2.2 h2.2.2.2

theorem SV_perm {xs ys : List ReportSums} (p : xs.Perm ys) : SV xs ys := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact foldr_perm Nat.add (fun a b s => Nat.add_left_comm a b s) 0 (p.map _)
  · exact foldr_perm (fun s acc => addTokens s.tokens acc) (fun a b s => addTokens_swap _ _ s) _ p
  · unfold cval; rw [rsum_perm (p.map _)]; exact req_refl _
  · exact CV_perm ((p.flatMap_right _).map _)

theorem addTokens_zero (t : UsageRecord) : addTokens t ⟨0, 0, 0, 0, 0⟩ = t := by
  cases t; simp [addTokens]

theorem add_zero' (a : Ratio) : Ratio.add a Ratio.zero = a := by
  cases a; simp [Ratio.add, Ratio.zero]

theorem good_addSums {xs : List ReportSums} (hx : GoodSs xs) : GoodS (addSums xs) := by
  refine ⟨(norm_facts (cval_den hx)).2.1, ?_⟩
  rw [addSums_charges]
  exact (good_sums (good_chs hx)).2

theorem SV_addSums {xs : List ReportSums} (hx : GoodSs xs) : SV [addSums xs] xs := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [nreq, addSums]
  · show addTokens (addSums xs).tokens ⟨0, 0, 0, 0, 0⟩ = ntok xs
    rw [addTokens_zero]; rfl
  · show req (Ratio.add (addSums xs).cost Ratio.zero) (cval xs)
    rw [add_zero']; exact (norm_facts (cval_den hx)).1
  · have : chs [addSums xs] = chRows (sums (chs xs)).charges := by
      have e := addSums_charges xs
      simp only [chs, List.flatMap_cons, List.flatMap_nil, List.append_nil] at e ⊢
      rw [e]
    rw [this]; exact CV_sums _ (good_chs hx)

theorem addSums_sums {X : List LedgerRecord} (hX : ∀ r ∈ X, Good r) : addSums [sums X] = sums X := by
  have hc : (addSums [sums X]).charges = (sums X).charges := by
    rw [addSums_charges]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact charges_canon (good_chRows (good_sums hX).2) hX (CV_sums X hX)
  have e1 : (addSums [sums X]).requests = (sums X).requests := by simp [addSums]
  have e2 : (addSums [sums X]).tokens = (sums X).tokens := addTokens_zero _
  have e3 : (addSums [sums X]).cost = (sums X).cost := by
    show (Ratio.add (sums X).cost Ratio.zero).norm = (sums X).cost
    rw [add_zero']; exact norm_lowest (norm_facts (rsum_den_pos _ (by
      intro x hx; rcases List.mem_map.1 hx with ⟨r, hr, rfl⟩; exact (hX r hr).1))).2
  revert hc e1 e2 e3
  generalize addSums [sums X] = a
  generalize sums X = b
  intro hc e1 e2 e3
  cases a; cases b; simp_all

theorem SV_sums_nil : SV [sums []] [] := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · show req (Ratio.add (sums []).cost Ratio.zero) Ratio.zero
    unfold req; decide
  · refine ⟨fun v => ?_, fun u => ?_⟩
    · simp [chs, chRows, sums, sortUniq]
    · simp [chs, chRows, sums, sortUniq, chargeSum]; exact req_refl _

theorem SV_sums_append {A B : List LedgerRecord} (hA : ∀ r ∈ A, Good r) (hB : ∀ r ∈ B, Good r) :
    SV [sums (A ++ B)] [sums A, sums B] := by
  have hAB : ∀ r ∈ A ++ B, Good r := fun r hr => by
    rcases List.mem_append.1 hr with h | h
    · exact hA r h
    · exact hB r h
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [nreq, sums]
  · show addTokens (sums (A ++ B)).tokens _ = addTokens (sums A).tokens (addTokens (sums B).tokens _)
    simp only [List.foldr_nil]
    rw [addTokens_zero, addTokens_zero]; exact tokSum_append A B
  · have pA : ∀ X : List LedgerRecord, (∀ r ∈ X, Good r) → ∀ x ∈ X.map (·.record.cost), 0 < x.den :=
      fun X hX x hx => by rcases List.mem_map.1 hx with ⟨r, hr, rfl⟩; exact (hX r hr).1
    show req (Ratio.add (sums (A ++ B)).cost Ratio.zero)
      (Ratio.add (sums A).cost (Ratio.add (sums B).cost Ratio.zero))
    rw [add_zero', add_zero']
    simp only [sums_eq]
    apply req_trans (rsum_den_pos _ (pA _ hAB)) (norm_facts (rsum_den_pos _ (pA _ hAB))).1
    rw [List.map_append, rsum_append]
    exact req_add (req_symm (norm_facts (rsum_den_pos _ (pA _ hA))).1)
      (req_symm (norm_facts (rsum_den_pos _ (pA _ hB))).1)
  · have e1 : chs [sums (A ++ B)] = chRows (sums (A ++ B)).charges := by simp [chs]
    have e2 : chs [sums A, sums B] = chRows (sums A).charges ++ chRows (sums B).charges := by
      simp [chs, chRows]
    rw [e1, e2]
    apply CV_trans hAB (CV_sums _ hAB)
    exact CV_symm (CV_append (CV_sums A hA) (CV_sums B hB))

theorem goodSs_map_sums {Ls : List (List LedgerRecord)} (h : ∀ X ∈ Ls, ∀ r ∈ X, Good r) :
    GoodSs (Ls.map sums) := by
  intro s hs; rcases List.mem_map.1 hs with ⟨X, hX, rfl⟩; exact good_sums (h X hX)

theorem SV_sums_flatten : ∀ (Ls : List (List LedgerRecord)), (∀ X ∈ Ls, ∀ r ∈ X, Good r) →
    SV [sums Ls.flatten] (Ls.map sums)
  | [], _ => SV_sums_nil
  | X :: Ls, h => by
    have hX : ∀ r ∈ X, Good r := h X (by simp)
    have hL : ∀ Y ∈ Ls, ∀ r ∈ Y, Good r := fun Y hY => h Y (by simp [hY])
    have hF : ∀ r ∈ Ls.flatten, Good r := fun r hr => by
      rcases List.mem_flatten.1 hr with ⟨Y, hY, hr⟩; exact hL Y hY r hr
    simp only [List.flatten_cons, List.map_cons]
    apply SV_trans (ys := [sums X] ++ [sums Ls.flatten])
    · intro s hs; simp at hs; rcases hs with rfl | rfl
      · exact good_sums hX
      · exact good_sums hF
    · exact SV_sums_append hX hF
    · exact SV_append (SV_refl _) (SV_sums_flatten Ls hL)

/-! ## The merge through values -/

def selK (ps : List ReportPart) (k : Option String) : List ReportSums :=
  ((ps.flatMap (·.groups)).filter fun g => g.key == k).map (·.sums)
def tots (ps : List ReportPart) : List ReportSums := ps.map (·.total)
def keysOf (ps : List ReportPart) : List (Option String) := (ps.flatMap (·.groups)).map (·.key)

theorem selK_append (ps qs : List ReportPart) (k : Option String) :
    selK (ps ++ qs) k = selK ps k ++ selK qs k := by
  simp [selK, List.flatMap_append, List.filter_append]

theorem selK_cons (p : ReportPart) (qs : List ReportPart) (k : Option String) :
    selK (p :: qs) k = selK [p] k ++ selK qs k := selK_append [p] qs k

theorem keysOf_append (ps qs : List ReportPart) : keysOf (ps ++ qs) = keysOf ps ++ keysOf qs := by
  simp [keysOf, List.flatMap_append]

theorem selK_nil {ps : List ReportPart} {k : Option String} (h : k ∉ keysOf ps) : selK ps k = [] := by
  unfold selK
  rw [List.filter_eq_nil_iff.2]
  · rfl
  · intro g hg he
    apply h
    simp only [beq_iff_eq] at he
    exact List.mem_map.2 ⟨g, hg, he⟩

theorem goodSs_sel {ps : List ReportPart} (h : ∀ p ∈ ps, GoodP p) (k : Option String) :
    GoodSs (selK ps k) := by
  intro s hs
  rcases List.mem_map.1 hs with ⟨g, hg, rfl⟩
  rcases List.mem_flatMap.1 (List.mem_filter.1 hg).1 with ⟨p, hp, hg'⟩
  exact (h p hp).1 g hg'

theorem goodSs_tots {ps : List ReportPart} (h : ∀ p ∈ ps, GoodP p) : GoodSs (tots ps) := by
  intro s hs; rcases List.mem_map.1 hs with ⟨p, hp, rfl⟩; exact (h p hp).2

/-- The merge of parts as a part. -/
def mpart (ps : List ReportPart) : ReportPart :=
  ⟨(sortUniq keyLt (keysOf ps)).map fun k => ⟨k, addSums (selK ps k)⟩, addSums (tots ps)⟩

theorem mergeObs_good {ps : List ReportPart} (h : ∀ p ∈ ps, GoodP p) :
    mergeObs ps = .reported (mpart ps).groups (mpart ps).total := by
  have := (partsZero_none 0 ps).2 h
  unfold mergeObs; rw [this]; rfl

theorem mergeObs_bad {ps : List ReportPart} (h : ¬ ∀ p ∈ ps, GoodP p) :
    ∃ e, mergeObs ps = .ledgerError e := by
  unfold mergeObs
  cases hz : partsZero 0 ps with
  | some x => exact ⟨_, rfl⟩
  | none => exact absurd ((partsZero_none 0 ps).1 hz) h

theorem merge_cong {ps qs : List ReportPart} (hp : ∀ p ∈ ps, GoodP p) (hq : ∀ p ∈ qs, GoodP p)
    (hk : ∀ k, k ∈ keysOf ps ↔ k ∈ keysOf qs) (hs : ∀ k, SV (selK ps k) (selK qs k))
    (ht : SV (tots ps) (tots qs)) : mergeObs ps = mergeObs qs := by
  rw [mergeObs_good hp, mergeObs_good hq]
  have hK : sortUniq keyLt (keysOf ps) = sortUniq keyLt (keysOf qs) :=
    sorted_unique keyLt keyLt_strict _ _ (fun _ _ => trivial) (fun _ _ => trivial)
      (pairwise_sortUniq keyLt keyLt_strict _ (fun _ _ => trivial))
      (pairwise_sortUniq keyLt keyLt_strict _ (fun _ _ => trivial))
      (fun z => by rw [mem_sortUniq, mem_sortUniq]; exact hk z)
  simp only [mpart]
  rw [hK, canon (goodSs_tots hp) (goodSs_tots hq) ht]
  congr 1
  apply List.map_congr_left
  intro k _
  rw [canon (goodSs_sel hp k) (goodSs_sel hq k) (hs k)]

/-- The groups of a part made from distinct keys, selected by a key. -/
theorem sel_keys {F : Option String → ReportSums} (k : Option String) :
    ∀ K : List (Option String), K.Nodup →
      ((K.map fun k' => (⟨k', F k'⟩ : ReportGroup)).filter fun g => g.key == k).map (·.sums) =
        if k ∈ K then [F k] else []
  | [], _ => by simp
  | k0 :: K, hn => by
    have ih := sel_keys (F := F) k K (List.nodup_cons.1 hn).2
    simp only [List.map_cons, List.filter_cons]
    by_cases h : k0 = k
    · subst h
      have : k0 ∉ K := (List.nodup_cons.1 hn).1
      simp only [beq_self_eq_true, if_true, List.map_cons, ih, this, if_false, List.mem_cons, true_or]
    · have hb : (k0 == k) = false := by simpa using h
      simp only [hb, ih, List.mem_cons, Bool.false_eq_true, if_false]
      by_cases hk : k ∈ K
      · simp [hk]
      · simp [hk, Ne.symm h]

theorem selK_single {g : List ReportGroup} {t : ReportSums} (k : Option String) :
    selK [⟨g, t⟩] k = (g.filter fun g => g.key == k).map (·.sums) := by
  simp [selK]

theorem mpart_good {ps : List ReportPart} (h : ∀ p ∈ ps, GoodP p) : GoodP (mpart ps) := by
  refine ⟨fun g hg => ?_, good_addSums (goodSs_tots h)⟩
  rcases List.mem_map.1 hg with ⟨k, _, rfl⟩
  exact good_addSums (goodSs_sel h k)

theorem nodup_keys (L : List (Option String)) : (sortUniq keyLt L).Nodup :=
  nodup_sortUniq keyLt keyLt_strict L (fun _ _ => trivial)

theorem mpart_keys (ps : List ReportPart) (k : Option String) :
    k ∈ keysOf [mpart ps] ↔ k ∈ keysOf ps := by
  simp only [keysOf, mpart, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_map,
    Function.comp_def, List.map_id']
  exact mem_sortUniq keyLt k _

theorem mpart_sel {ps : List ReportPart} (h : ∀ p ∈ ps, GoodP p) (k : Option String) :
    SV (selK [mpart ps] k) (selK ps k) := by
  rw [mpart, selK_single, sel_keys k _ (nodup_keys _)]
  by_cases hk : k ∈ sortUniq keyLt (keysOf ps)
  · rw [if_pos hk]; exact SV_addSums (goodSs_sel h k)
  · rw [if_neg hk, selK_nil (fun h' => hk ((mem_sortUniq keyLt k _).2 h'))]; exact SV_refl _

theorem mpart_tots {ps : List ReportPart} (h : ∀ p ∈ ps, GoodP p) : SV (tots [mpart ps]) (tots ps) :=
  SV_addSums (goodSs_tots h)

/-! ## Report answers as parts -/

/-- What `report` answers for the rows of the period `rs`, as a part. -/
def rpart (rs : List LedgerRecord) (g : Grouping) : ReportPart :=
  ⟨(sortUniq keyLt (rs.map (keyOf g))).map fun k => ⟨k, sums (rs.filter fun r => keyOf g r == k)⟩,
    sums rs⟩

theorem reportObs_good {rows : List LedgerRecord} (start stop : Nat) (g : Grouping)
    (h : ∀ r ∈ rows, Good r) : reportObs rows start stop g =
      .reported (rpart (rows.filter (inPeriod start stop)) g).groups
        (rpart (rows.filter (inPeriod start stop)) g).total := by
  unfold reportObs; rw [(firstDefect_none 0 rows).2 h]; rfl

theorem reportObs_reported {rows : List LedgerRecord} {start stop : Nat} {g : Grouping}
    {G : List ReportGroup} {T : ReportSums} (h : reportObs rows start stop g = .reported G T) :
    (∀ r ∈ rows, Good r) ∧ (⟨G, T⟩ : ReportPart) = rpart (rows.filter (inPeriod start stop)) g := by
  cases hz : firstDefect 0 rows with
  | some e => unfold reportObs at h; rw [hz] at h; cases h
  | none =>
    have hg := (firstDefect_none 0 rows).1 hz
    refine ⟨hg, ?_⟩
    rw [reportObs_good start stop g hg] at h
    cases h; rfl

theorem good_filter {X : List LedgerRecord} (h : ∀ r ∈ X, Good r) (p : LedgerRecord → Bool) :
    ∀ r ∈ X.filter p, Good r := fun r hr => h r (List.mem_filter.1 hr).1

theorem rpart_good {rs : List LedgerRecord} (h : ∀ r ∈ rs, Good r) (g : Grouping) :
    GoodP (rpart rs g) := by
  refine ⟨fun x hx => ?_, good_sums h⟩
  rcases List.mem_map.1 hx with ⟨k, _, rfl⟩
  exact good_sums (good_filter h _)

theorem rpart_keys (rs : List LedgerRecord) (g : Grouping) (k : Option String) :
    k ∈ keysOf [rpart rs g] ↔ k ∈ rs.map (keyOf g) := by
  simp only [keysOf, rpart, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_map,
    Function.comp_def, List.map_id']
  exact mem_sortUniq keyLt k _

theorem rpart_sel (rs : List LedgerRecord) (g : Grouping) (k : Option String) :
    SV (selK [rpart rs g] k) [sums (rs.filter fun r => keyOf g r == k)] := by
  rw [rpart, selK_single, sel_keys k _ (nodup_keys _)]
  by_cases hk : k ∈ sortUniq keyLt (rs.map (keyOf g))
  · rw [if_pos hk]; exact SV_refl _
  · rw [if_neg hk]
    have : rs.filter (fun r => keyOf g r == k) = [] := by
      rw [List.filter_eq_nil_iff]
      intro r hr he
      simp only [beq_iff_eq] at he
      exact hk ((mem_sortUniq keyLt k _).2 (List.mem_map.2 ⟨r, hr, he⟩))
    rw [this]; exact SV_symm SV_sums_nil

theorem sortUniq_idem (L : List (Option String)) :
    sortUniq keyLt (sortUniq keyLt L) = sortUniq keyLt L :=
  sorted_unique keyLt keyLt_strict _ _ (fun _ _ => trivial) (fun _ _ => trivial)
    (pairwise_sortUniq keyLt keyLt_strict _ (fun _ _ => trivial))
    (pairwise_sortUniq keyLt keyLt_strict _ (fun _ _ => trivial))
    (fun z => mem_sortUniq keyLt z _)

/-- A report answer merged alone is itself. -/
theorem rpart_merge {rs : List LedgerRecord} (h : ∀ r ∈ rs, Good r) (g : Grouping) :
    mergeObs [rpart rs g] = .reported (rpart rs g).groups (rpart rs g).total := by
  have hp : ∀ p ∈ [rpart rs g], GoodP p := by simp [rpart_good h g]
  rw [mergeObs_good hp]
  have e : mpart [rpart rs g] = rpart rs g := by
    have hk : keysOf [rpart rs g] = sortUniq keyLt (rs.map (keyOf g)) := by
      simp [keysOf, rpart, List.map_map, Function.comp_def]
    simp only [mpart, hk, sortUniq_idem]
    have ht : addSums (tots [rpart rs g]) = sums rs := addSums_sums h
    rw [ht, rpart]
    congr 1
    apply List.map_congr_left
    intro k hk'
    rw [selK_single, sel_keys k _ (nodup_keys _), if_pos hk', addSums_sums (good_filter h _)]
  rw [e]

/-! ## The laws at the level of the specification -/

theorem merge_comm {ps qs : List ReportPart} (p : ps.Perm qs) {G : List ReportGroup} {T : ReportSums}
    (h : mergeObs ps = .reported G T) : mergeObs qs = .reported G T := by
  have hp : ∀ x ∈ ps, GoodP x := by
    refine Classical.byContradiction fun hb => ?_
    rcases mergeObs_bad hb with ⟨e, he⟩; rw [he] at h; cases h
  have hq : ∀ x ∈ qs, GoodP x := fun x hx => hp x (p.mem_iff.2 hx)
  rw [← h]
  refine (merge_cong hp hq (fun k => ?_) (fun k => ?_) ?_).symm
  · exact ((p.flatMap_right _).map _).mem_iff
  · exact SV_perm (((p.flatMap_right _).filter _).map _)
  · exact SV_perm (p.map _)

theorem merge_assoc {ps qs : List ReportPart} {G : List ReportGroup} {T : ReportSums}
    (h : mergeObs ps = .reported G T) (G' : List ReportGroup) (T' : ReportSums) :
    mergeObs (⟨G, T⟩ :: qs) = .reported G' T' ↔ mergeObs (ps ++ qs) = .reported G' T' := by
  have hp : ∀ x ∈ ps, GoodP x := by
    refine Classical.byContradiction fun hb => ?_
    rcases mergeObs_bad hb with ⟨e, he⟩; rw [he] at h; cases h
  have e : (⟨G, T⟩ : ReportPart) = mpart ps := by
    rw [mergeObs_good hp] at h; cases h; rfl
  rw [e]
  by_cases hq : ∀ x ∈ qs, GoodP x
  · have h1 : ∀ x ∈ mpart ps :: qs, GoodP x := by
      intro x hx; rcases List.mem_cons.1 hx with rfl | hx
      · exact mpart_good hp
      · exact hq x hx
    have h2 : ∀ x ∈ ps ++ qs, GoodP x := by
      intro x hx; rcases List.mem_append.1 hx with hx | hx
      · exact hp x hx
      · exact hq x hx
    have hk : ∀ k, k ∈ keysOf (mpart ps :: qs) ↔ k ∈ keysOf (ps ++ qs) := by
      intro k
      show k ∈ keysOf ([mpart ps] ++ qs) ↔ _
      rw [keysOf_append, keysOf_append, List.mem_append, List.mem_append, mpart_keys]
    have hs : ∀ k, SV (selK (mpart ps :: qs) k) (selK (ps ++ qs) k) := by
      intro k; rw [selK_cons, selK_append]; exact SV_append (mpart_sel hp k) (SV_refl _)
    have ht : SV (tots (mpart ps :: qs)) (tots (ps ++ qs)) := by
      have e : tots (ps ++ qs) = tots ps ++ tots qs := by simp [tots]
      rw [e]
      exact SV_append (mpart_tots hp) (SV_refl (tots qs))
    rw [merge_cong h1 h2 hk hs ht]
  · have b1 : ¬ ∀ x ∈ mpart ps :: qs, GoodP x := fun h' => hq fun x hx => h' x (by simp [hx])
    have b2 : ¬ ∀ x ∈ ps ++ qs, GoodP x := fun h' => hq fun x hx => h' x (by simp [hx])
    rcases mergeObs_bad b1 with ⟨e1, h1⟩
    rcases mergeObs_bad b2 with ⟨e2, h2⟩
    rw [h1, h2]; simp

def zeroPart : ReportPart := ⟨[], ⟨0, ⟨0, 0, 0, 0, 0⟩, ⟨0, 1⟩, []⟩⟩

theorem zeroPart_good : GoodP zeroPart := ⟨by simp [zeroPart], by simp [zeroPart, GoodS]⟩

theorem zeroPart_total : zeroPart.total = sums [] := by decide

theorem merge_nil : mergeObs [] = .reported [] zeroPart.total := by decide

theorem merge_unit_right (ps : List ReportPart) : mergeObs (ps ++ [zeroPart]) = mergeObs ps := by
  cases hz : partsZero 0 ps with
  | some x =>
    unfold mergeObs; rw [partsZero_append_some _ hz, hz]
  | none =>
    have hp := (partsZero_none 0 ps).1 hz
    have h2 : ∀ x ∈ ps ++ [zeroPart], GoodP x := by
      intro x hx; rcases List.mem_append.1 hx with hx | hx
      · exact hp x hx
      · simp at hx; subst hx; exact zeroPart_good
    have hk : ∀ k, k ∈ keysOf (ps ++ [zeroPart]) ↔ k ∈ keysOf ps := by
      intro k; rw [keysOf_append]; simp [keysOf, zeroPart]
    have hs : ∀ k, SV (selK (ps ++ [zeroPart]) k) (selK ps k) := by
      intro k; rw [selK_append]; simp [selK, zeroPart]; exact SV_refl _
    have ht : SV (tots (ps ++ [zeroPart])) (tots ps) := by
      have e : tots (ps ++ [zeroPart]) = tots ps ++ [sums []] := by simp [tots, zeroPart_total]
      rw [e]; conv => rhs; rw [← List.append_nil (tots ps)]
      exact SV_append (SV_refl _) SV_sums_nil
    exact merge_cong h2 hp hk hs ht

theorem merge_unit_left (ps : List ReportPart) (G : List ReportGroup) (T : ReportSums) :
    mergeObs (zeroPart :: ps) = .reported G T ↔ mergeObs ps = .reported G T := by
  by_cases hp : ∀ x ∈ ps, GoodP x
  · have h2 : ∀ x ∈ zeroPart :: ps, GoodP x := by
      intro x hx; rcases List.mem_cons.1 hx with rfl | hx
      · exact zeroPart_good
      · exact hp x hx
    have hk : ∀ k, k ∈ keysOf (zeroPart :: ps) ↔ k ∈ keysOf ps := by
      intro k
      show k ∈ keysOf ([zeroPart] ++ ps) ↔ _
      rw [keysOf_append]; simp [keysOf, zeroPart]
    have hs : ∀ k, SV (selK (zeroPart :: ps) k) (selK ps k) := by
      intro k; rw [selK_cons]; simp [selK, zeroPart]; exact SV_refl _
    have ht : SV (tots (zeroPart :: ps)) (tots ps) := by
      have e : tots (zeroPart :: ps) = [sums []] ++ tots ps := by simp [tots, zeroPart_total]
      rw [e]; conv => rhs; rw [← List.nil_append (tots ps)]
      exact SV_append SV_sums_nil (SV_refl _)
    rw [merge_cong h2 hp hk hs ht]
  · have b1 : ¬ ∀ x ∈ zeroPart :: ps, GoodP x := fun h' => hp fun x hx => h' x (by simp [hx])
    rcases mergeObs_bad b1 with ⟨e1, h1⟩
    rcases mergeObs_bad hp with ⟨e2, h2⟩
    rw [h1, h2]; simp

theorem keysOf_map_mem {α : Type} (f : α → ReportPart) (k : Option String) :
    ∀ L : List α, k ∈ keysOf (L.map f) ↔ ∃ c ∈ L, k ∈ keysOf [f c]
  | [] => by simp [keysOf]
  | c :: L => by
    have ih := keysOf_map_mem f k L
    show k ∈ keysOf ([f c] ++ L.map f) ↔ _
    rw [keysOf_append, List.mem_append, ih]; simp

/-- The merge of the reports of chunks is the report of all their rows. -/
theorem merge_concat (chunks : List (List LedgerRecord)) (rows : List LedgerRecord)
    (start stop : Nat) (g : Grouping) (hg : ∀ c ∈ chunks, ∀ r ∈ c, Good r)
    (hperm : rows.Perm chunks.flatten) :
    mergeObs (chunks.map fun c => rpart (c.filter (inPeriod start stop)) g) =
      reportObs rows start stop g := by
  have hrows : ∀ r ∈ rows, Good r := fun r hr => by
    rcases List.mem_flatten.1 (hperm.mem_iff.1 hr) with ⟨c, hc, hr⟩; exact hg c hc r hr
  let P := inPeriod start stop
  let rs := rows.filter P
  let Ls := chunks.map (·.filter P)
  have hLs : ∀ X ∈ Ls, ∀ r ∈ X, Good r := by
    intro X hX; rcases List.mem_map.1 hX with ⟨c, hc, rfl⟩; exact good_filter (hg c hc) _
  have hrsP : rs.Perm Ls.flatten := by
    have := hperm.filter P; rw [List.filter_flatten] at this; exact this
  have hrs : ∀ r ∈ rs, Good r := good_filter hrows _
  rw [reportObs_good start stop g hrows, ← rpart_merge hrs g]
  have hparts : ∀ x ∈ chunks.map (fun c => rpart (c.filter P) g), GoodP x := by
    intro x hx; rcases List.mem_map.1 hx with ⟨c, hc, rfl⟩; exact rpart_good (good_filter (hg c hc) _) g
  refine merge_cong hparts (by simp [rpart_good hrs g]) (fun k => ?_) (fun k => ?_) ?_
  · rw [keysOf_map_mem, rpart_keys]
    simp only [rpart_keys, List.mem_map]
    constructor
    · rintro ⟨c, hc, r, hr, rfl⟩
      refine ⟨r, List.mem_filter.2 ⟨hperm.mem_iff.2 (List.mem_flatten.2 ⟨c, hc, (List.mem_filter.1 hr).1⟩),
        (List.mem_filter.1 hr).2⟩, rfl⟩
    · rintro ⟨r, hr, rfl⟩
      have hm := List.mem_filter.1 hr
      rcases List.mem_flatten.1 (hperm.mem_iff.1 hm.1) with ⟨c, hc, hrc⟩
      exact ⟨c, hc, r, List.mem_filter.2 ⟨hrc, hm.2⟩, rfl⟩
  · let fk : LedgerRecord → Bool := fun r => keyOf g r == k
    have s1 : ∀ cs : List (List LedgerRecord), (∀ c ∈ cs, ∀ r ∈ c, Good r) →
        SV (selK (cs.map fun c => rpart (c.filter P) g) k) ((cs.map (·.filter P)).map fun X => sums (X.filter fk)) := by
      intro cs
      induction cs with
      | nil => intro _; exact SV_refl _
      | cons c cs ih =>
        intro h
        simp only [List.map_cons]
        rw [selK_cons]
        exact SV_append (rpart_sel _ g k) (ih fun c' hc' => h c' (by simp [hc']))
    have hmid : GoodSs ((Ls.map fun X => sums (X.filter fk))) := by
      intro s hs; rcases List.mem_map.1 hs with ⟨X, hX, rfl⟩; exact good_sums (good_filter (hLs X hX) _)
    have hfl : ∀ X ∈ Ls.map (·.filter fk), ∀ r ∈ X, Good r := by
      intro X hX; rcases List.mem_map.1 hX with ⟨Y, hY, rfl⟩; exact good_filter (hLs Y hY) _
    have s2 : SV (Ls.map fun X => sums (X.filter fk)) [sums (rs.filter fk)] := by
      have e : (Ls.map (·.filter fk)).flatten.Perm (rs.filter fk) := by
        rw [← List.filter_flatten]; exact (hrsP.filter fk).symm
      have := SV_symm (SV_sums_flatten (Ls.map (·.filter fk)) hfl)
      rw [List.map_map] at this
      rw [sums_perm e (fun r hr => by
        rcases List.mem_flatten.1 hr with ⟨X, hX, hr⟩; exact hfl X hX r hr)] at this
      exact this
    apply SV_trans hmid (s1 chunks hg)
    apply SV_trans (by intro s hs; simp at hs; subst hs; exact good_sums (good_filter hrs _)) s2
    exact SV_symm (rpart_sel rs g k)
  · show SV ((chunks.map fun c => rpart (c.filter P) g).map (·.total)) [(rpart rs g).total]
    have e1 : (chunks.map fun c => rpart (c.filter P) g).map (·.total) = Ls.map sums := by
      simp [Ls, rpart, List.map_map, Function.comp_def]
    rw [e1]
    have := SV_symm (SV_sums_flatten Ls hLs)
    rw [← sums_perm hrsP hrs] at this
    exact this

end Report

end Spec
