import Spec
import Spec.MergeFacts
import Std.Data.TreeMap
/-
The report and the merge of partial reports, each in one pass.

`report` (`reportFast`): the rows are checked by a tail loop (`defectLoop`); the rows of the period
are folded into a `Std.TreeMap` ordered by `keyLt` (`keyCmp`) from key to the group's sums, kept as a
`ReportSums` (`addRow`: count, tokens, cost in lowest terms, charges per shown unit in unit order,
each in lowest terms after each addition), and the total the same way; the map is read in key order.
Proof: `addRow (sums xs) r = sums (r :: xs)` for good rows (`addRow_sums`), the map holds for each
key the sums of its rows (`inv_fold`), and its list is the spec's groups by `sorted_unique`
(`toList_eq`). Contract: `report_eq`.

`reportMerge` (`mergeFast`) folds the groups and the totals of the parts the same way. Contract:
`reportMerge_eq`.
-/
namespace Impl
open Spec
open Spec.Report

namespace ReportFold

/-! ## The first defect, by a tail loop -/

/-- Whether a row has no defect, without building the error's path. -/
def okRow (r : LedgerRecord) : Bool :=
  r.record.cost.den != 0 && r.record.charge.den != 0 &&
    match r.record.unit with
    | .credits x => x.den != 0
    | _ => true

theorem okRow_eq (i : Nat) (r : LedgerRecord) : okRow r = (defect i r).isNone := by
  unfold okRow defect
  by_cases h1 : r.record.cost.den = 0
  · simp [h1]
  · by_cases h2 : r.record.charge.den = 0
    · simp [h1, h2]
    · cases hu : r.record.unit with
      | credits x => by_cases h3 : x.den = 0 <;> simp [h1, h2, h3]
      | _ => simp [h1, h2]

def defectLoop : Nat → List LedgerRecord → Option LedgerError
  | _, [] => none
  | i, r :: rs => if okRow r then defectLoop (i + 1) rs else defect i r

theorem defectLoop_eq : ∀ (i : Nat) (rows : List LedgerRecord), defectLoop i rows = firstDefect i rows
  | _, [] => rfl
  | i, r :: rs => by
    simp only [defectLoop, firstDefect, okRow_eq i r]
    cases defect i r with
    | some e => rfl
    | none => simp [defectLoop_eq (i + 1) rs]

/-! ## Adding one row to sums -/

/-- A charge `c` in shown unit `x` added to charge entries kept in unit order (`insertUniq`). -/
def insertCharge (x : BillingUnit) (c : Ratio) : List UnitCharge → List UnitCharge
  | [] => [⟨x, c.norm⟩]
  | e :: es =>
    if x = e.unit then ⟨e.unit, (Ratio.add c e.charge).norm⟩ :: es
    else if unitLt x e.unit then ⟨x, c.norm⟩ :: e :: es
    else e :: insertCharge x c es

/-- `insertCharge` by a loop: the entries passed kept reversed in `pre` (the recursion keeps a stack
frame per entry passed, and a report may have many units). -/
def insertChargeA (x : BillingUnit) (c : Ratio) (pre : List UnitCharge) : List UnitCharge → List UnitCharge
  | [] => pre.reverseAux [⟨x, c.norm⟩]
  | e :: es =>
    if x = e.unit then pre.reverseAux (⟨e.unit, (Ratio.add c e.charge).norm⟩ :: es)
    else if unitLt x e.unit then pre.reverseAux (⟨x, c.norm⟩ :: e :: es)
    else insertChargeA x c (e :: pre) es

theorem insertChargeA_eq (x : BillingUnit) (c : Ratio) : ∀ (pre l : List UnitCharge),
    insertChargeA x c pre l = pre.reverseAux (insertCharge x c l)
  | pre, [] => rfl
  | pre, e :: es => by
    simp only [insertChargeA, insertCharge]
    split
    · rfl
    · split
      · rfl
      · rw [insertChargeA_eq x c (e :: pre) es]; rfl

def insertChargeL (x : BillingUnit) (c : Ratio) (l : List UnitCharge) : List UnitCharge :=
  insertChargeA x c [] l

theorem insertChargeL_eq (x : BillingUnit) (c : Ratio) (l : List UnitCharge) :
    insertChargeL x c l = insertCharge x c l := by
  rw [insertChargeL, insertChargeA_eq]; rfl

/-- The sums with one more row. -/
def addRow (s : ReportSums) (r : LedgerRecord) : ReportSums :=
  { requests := s.requests + 1
    tokens := addTokens r.record.metered.tokens s.tokens
    cost := (Ratio.add r.record.cost s.cost).norm
    charges := insertChargeL (unitOf r.record.unit) r.record.charge s.charges }

theorem not_mem_of_lt {x y : BillingUnit} {ys : List BillingUnit} (hx : NormU x) (hy : NormU y)
    (hys : ∀ u ∈ ys, NormU u) (hp : ∀ z ∈ ys, unitLt y z = true) (h : unitLt x y = true) : x ∉ ys := by
  intro hm
  have h1 := unitLt_strict.trans _ _ _ hx hy (hys x hm) h (hp x hm)
  have h2 := unitLt_strict.asymm _ _ hx hx h1
  rw [h1] at h2; cases h2

theorem insertCharge_map (x : BillingUnit) (c : Ratio) (F G : BillingUnit → Ratio) (hx : NormU x) :
    ∀ L : List BillingUnit, (∀ u ∈ L, NormU u) → L.Pairwise (fun a b => unitLt a b = true) → L.Nodup →
      (∀ u ∈ L, u ≠ x → G u = F u) → (x ∈ L → G x = (Ratio.add c (F x)).norm) →
      (x ∉ L → G x = c.norm) →
      insertCharge x c (L.map fun u => ⟨u, F u⟩) = (insertUniq unitLt x L).map fun u => ⟨u, G u⟩
  | [], _, _, _, _, _, h3 => by
    simp [insertCharge, insertUniq, h3 (by simp)]
  | y :: ys, hn, hp, hd, h1, h2, h3 => by
    simp only [List.map_cons, insertCharge, insertUniq]
    rw [List.pairwise_cons] at hp
    have hyN : NormU y := hn y (by simp)
    have hysN : ∀ u ∈ ys, NormU u := fun u hu => hn u (by simp [hu])
    have hyd : y ∉ ys := (List.nodup_cons.1 hd).1
    by_cases e1 : x = y
    · subst e1
      simp only [ite_true, List.map_cons, List.cons.injEq, UnitCharge.mk.injEq, true_and]
      refine ⟨(h2 (by simp)).symm, ?_⟩
      apply List.map_congr_left
      intro u hu
      have : u ≠ x := fun h => hyd (h ▸ hu)
      rw [h1 u (by simp [hu]) this]
    · by_cases e2 : unitLt x y = true
      · simp only [e1, e2, ite_false, ite_true, List.map_cons, List.cons.injEq, UnitCharge.mk.injEq,
          true_and]
        have hxn : x ∉ ys := not_mem_of_lt hx hyN hysN hp.1 e2
        refine ⟨(h3 (by simp [e1, hxn])).symm, (h1 y (by simp) (Ne.symm e1)).symm, ?_⟩
        apply List.map_congr_left
        intro u hu
        have : u ≠ x := fun h => hxn (h ▸ hu)
        rw [h1 u (by simp [hu]) this]
      · simp only [e1, e2, ite_false, Bool.false_eq_true, List.map_cons, List.cons.injEq,
          UnitCharge.mk.injEq, true_and]
        refine ⟨(h1 y (by simp) (Ne.symm e1)).symm, ?_⟩
        exact insertCharge_map x c F G hx ys hysN hp.2 (List.nodup_cons.1 hd).2
          (fun u hu hne => h1 u (by simp [hu]) hne)
          (fun hm => h2 (by simp [hm]))
          (fun hm => h3 (by simp [e1, hm]))

theorem chargeSum_cons (r : LedgerRecord) (xs : List LedgerRecord) (p : LedgerRecord → Bool) :
    chargeSum (r :: xs) p = if p r then Ratio.add r.record.charge (chargeSum xs p) else chargeSum xs p := by
  unfold chargeSum
  cases h : p r <;> simp [h, rsum_cons]

theorem ratio_add_zero (c : Ratio) : Ratio.add c Ratio.zero = c := by
  cases c; simp [Ratio.add, Ratio.zero]

theorem norm_add_norm {c s : Ratio} (hc : 0 < c.den) (hs : 0 < s.den) :
    (Ratio.add c s.norm).norm = (Ratio.add c s).norm := by
  have hn := norm_facts hs
  apply norm_unique (add_den_pos hc hn.2.1) (add_den_pos hc hs)
  exact req_add (req_refl c) hn.1

theorem rsum_costs_pos (xs : List LedgerRecord) (hg : ∀ r ∈ xs, Good r) :
    0 < (rsum (xs.map (·.record.cost))).den := by
  apply rsum_den_pos
  intro x hx
  rcases List.mem_map.1 hx with ⟨r, hr, rfl⟩
  exact (hg r hr).1

theorem addRow_sums (r : LedgerRecord) (xs : List LedgerRecord) (hr : Good r) (hg : ∀ x ∈ xs, Good x) :
    addRow (sums xs) r = sums (r :: xs) := by
  have hg' : ∀ x ∈ r :: xs, Good x := by
    intro x hx; rcases List.mem_cons.1 hx with rfl | hx
    · exact hr
    · exact hg x hx
  rw [sums_eq, sums_eq]
  simp only [addRow, insertChargeL_eq]
  have hu : units (r :: xs) = insertUniq unitLt (unitOf r.record.unit) (units xs) := rfl
  congr 1
  · simp only [List.map_cons, rsum_cons]
    exact norm_add_norm hr.1 (rsum_costs_pos xs hg)
  · rw [hu]
    have hx : NormU (unitOf r.record.unit) := normU_unitOf hr.2.2
    have hall : ∀ v ∈ units xs, NormU v := fun v hv =>
      units_norm xs hg v ((mem_sortUniq unitLt v _).1 hv)
    apply insertCharge_map _ _ _ _ hx (units xs) hall
      (pairwise_sortUniq unitLt unitLt_strict _ (units_norm xs hg))
      (nodup_sortUniq unitLt unitLt_strict _ (units_norm xs hg))
    · intro u hu hne
      rw [chargeSum_cons]
      have : sameUnit r.record.unit u = false := by
        cases hs : sameUnit r.record.unit u
        · rfl
        · exact absurd ((sameUnit_iff hr.2.2 (hall u hu)).1 hs).symm hne
      simp [this]
    · intro _
      rw [chargeSum_cons]
      have : sameUnit r.record.unit (unitOf r.record.unit) = true :=
        (sameUnit_iff hr.2.2 hx).2 rfl
      simp only [this, ite_true]
      exact (norm_add_norm hr.2.1 (chargeSum_den_pos xs hg _)).symm
    · intro hn
      rw [chargeSum_cons]
      have : sameUnit r.record.unit (unitOf r.record.unit) = true :=
        (sameUnit_iff hr.2.2 hx).2 rfl
      simp only [this, ite_true]
      have hz : chargeSum xs (fun r' => sameUnit r'.record.unit (unitOf r.record.unit)) = Ratio.zero := by
        rw [chargeSum_congr (q := fun _ => false), chargeSum_false]
        intro r' hr'
        cases hs : sameUnit r'.record.unit (unitOf r.record.unit)
        · rfl
        · exact absurd ((mem_sortUniq unitLt _ _).2 (List.mem_map.2 ⟨r', hr',
            (sameUnit_iff (hg r' hr').2.2 hx).1 hs⟩)) hn
      rw [hz, ratio_add_zero]

/-! ## The map from keys to sums -/

/-- Key order as a comparison: `keyLt`, equal otherwise. -/
def keyCmp (a b : Option String) : Ordering :=
  if keyLt a b then .lt else if keyLt b a then .gt else .eq

theorem keyLt_irrefl (a : Option String) : keyLt a a = false := by
  cases h : keyLt a a
  · rfl
  · have := keyLt_strict.asymm a a trivial trivial h; rw [h] at this; cases this

theorem keyCmp_eq_iff {a b : Option String} : keyCmp a b = .eq ↔ a = b := by
  unfold keyCmp
  constructor
  · intro h
    refine Classical.byContradiction fun hne => ?_
    rcases keyLt_strict.total a b trivial trivial hne with h1 | h1
    · simp [h1] at h
    · have := keyLt_strict.asymm b a trivial trivial h1
      simp [h1, this] at h
  · intro h; subst h; simp [keyLt_irrefl]

theorem keyCmp_isLE {a b : Option String} : (keyCmp a b).isLE = true ↔ keyLt a b = true ∨ a = b := by
  unfold keyCmp
  by_cases h1 : keyLt a b = true
  · simp [h1]
  · by_cases h2 : keyLt b a = true
    · simp only [h1, h2, ite_false, ite_true, Bool.false_eq_true, false_or]
      simp only [Ordering.isLE]
      constructor
      · intro h; cases h
      · intro h; subst h; rw [keyLt_irrefl] at h2; cases h2
    · simp only [h1, h2, ite_false, Bool.false_eq_true, false_or]
      simp only [Ordering.isLE, true_iff]
      refine Classical.byContradiction fun hne => ?_
      rcases keyLt_strict.total a b trivial trivial hne with h | h
      · exact h1 h
      · exact h2 h

instance : Std.TransCmp keyCmp where
  eq_swap {a b} := by
    unfold keyCmp
    by_cases h1 : keyLt a b = true
    · have := keyLt_strict.asymm a b trivial trivial h1
      simp [h1, this]
    · by_cases h2 : keyLt b a = true
      · simp [h1, h2]
      · simp [h1, h2]
  isLE_trans {a b c} h1 h2 := by
    rw [keyCmp_isLE] at *
    rcases h1 with h1 | rfl
    · rcases h2 with h2 | rfl
      · exact Or.inl (keyLt_strict.trans _ _ _ trivial trivial trivial h1 h2)
      · exact Or.inl h1
    · exact h2

instance : Std.LawfulEqCmp keyCmp where
  compare_self := keyCmp_eq_iff.2 rfl
  eq_of_compare h := keyCmp_eq_iff.1 h

abbrev Groups := Std.TreeMap (Option String) ReportSums keyCmp

/-- One row of the period: added to its group and to the total. -/
def step (g : Grouping) (acc : Groups × ReportSums) (r : LedgerRecord) : Groups × ReportSums :=
  (acc.1.alter (keyOf g r) (fun o => some (addRow (o.getD (sums [])) r)), addRow acc.2 r)

/-- Every row: those of the period folded in, the others passed over. -/
def stepIf (start stop : Nat) (g : Grouping) (acc : Groups × ReportSums) (r : LedgerRecord) :
    Groups × ReportSums :=
  if inPeriod start stop r then step g acc r else acc

theorem foldl_stepIf (start stop : Nat) (g : Grouping) (rows : List LedgerRecord) (acc : Groups × ReportSums) :
    rows.foldl (stepIf start stop g) acc = (rows.filter (inPeriod start stop)).foldl (step g) acc := by
  induction rows generalizing acc with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.foldl_cons, List.filter_cons, stepIf]
    cases h : inPeriod start stop r <;> simp [ih]

/-- What the map and the total are after the rows `p`. -/
def Inv (g : Grouping) (p : List LedgerRecord) (acc : Groups × ReportSums) : Prop :=
  (∀ k, acc.1[k]? = if k ∈ p.map (keyOf g) then some (sums (p.filter fun r => keyOf g r == k)) else none)
  ∧ acc.2 = sums p

theorem sums_snoc (xs : List LedgerRecord) (r : LedgerRecord) (hr : Good r) (hg : ∀ x ∈ xs, Good x) :
    addRow (sums xs) r = sums (xs ++ [r]) := by
  rw [addRow_sums r xs hr hg]
  apply sums_perm (List.perm_append_singleton r xs).symm
  intro x hx; rcases List.mem_cons.1 hx with rfl | hx
  · exact hr
  · exact hg x hx

theorem inv_step (g : Grouping) (p : List LedgerRecord) (r : LedgerRecord) (acc : Groups × ReportSums)
    (hg : ∀ x ∈ p ++ [r], Good x) (h : Inv g p acc) : Inv g (p ++ [r]) (step g acc r) := by
  have hr : Good r := hg r (by simp)
  have hp : ∀ x ∈ p, Good x := fun x hx => hg x (by simp [hx])
  refine ⟨?_, ?_⟩
  · intro k
    simp only [step]
    rw [Std.TreeMap.getElem?_alter]
    by_cases hk : keyOf g r = k
    · subst hk
      simp only [keyCmp_eq_iff.2 rfl, ite_true, List.map_append, List.mem_append, List.map_cons,
        List.map_nil, List.mem_cons, List.not_mem_nil, or_false, or_true, List.filter_append,
        List.filter_cons, beq_self_eq_true, List.filter_nil]
      rw [h.1]
      have hpg : ∀ x ∈ p.filter (fun x => keyOf g x == keyOf g r), Good x :=
        fun x hx => hp x (List.mem_filter.1 hx).1
      split
      · simp only [Option.getD_some, Option.some.injEq]
        exact sums_snoc _ r hr hpg
      · rename_i hn
        have : p.filter (fun x => keyOf g x == keyOf g r) = [] := by
          rw [List.filter_eq_nil_iff]
          intro x hx he
          exact hn (List.mem_map.2 ⟨x, hx, by simpa using he⟩)
        simp only [Option.getD_none, Option.some.injEq]
        rw [this]; exact sums_snoc [] r hr (by simp)
    · have hc : keyCmp (keyOf g r) k ≠ .eq := fun he => hk (keyCmp_eq_iff.1 he)
      simp only [hc, ite_false, h.1, List.map_append, List.mem_append, List.map_cons, List.map_nil,
        List.mem_cons, List.not_mem_nil, or_false, List.filter_append, List.filter_cons]
      have hk' : ¬ k = keyOf g r := fun e => hk e.symm
      have hb : (keyOf g r == k) = false := by simpa using hk
      simp [hk', hb]
  · simp only [step]; rw [h.2]; exact sums_snoc p r hr hp

theorem inv_fold (g : Grouping) : ∀ (l p : List LedgerRecord) (acc : Groups × ReportSums),
    (∀ x ∈ p ++ l, Good x) → Inv g p acc → Inv g (p ++ l) (l.foldl (step g) acc)
  | [], p, acc, _, h => by simpa using h
  | r :: l, p, acc, hg, h => by
    simp only [List.foldl_cons]
    have := inv_fold g l (p ++ [r]) (step g acc r) (by simpa using hg)
      (inv_step g p r acc (fun x hx => hg x (by simp at hx ⊢; rcases hx with hx | hx <;> simp [hx])) h)
    simpa using this

theorem inv_nil (g : Grouping) : Inv g [] ((∅ : Groups), sums []) := by
  refine ⟨?_, rfl⟩
  intro k; simp

/-- The pair order the map's list is sorted in. -/
def pairLt (a b : Option String × ReportSums) : Bool := keyLt a.1 b.1

theorem pairLt_strict (S : Option String → ReportSums) :
    StrictOn pairLt (fun p : Option String × ReportSums => p.2 = S p.1) where
  total a b ha hb hne := by
    have : a.1 ≠ b.1 := by
      intro he; apply hne
      rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
      simp only at he ha hb; subst he; subst ha; subst hb; rfl
    exact keyLt_strict.total _ _ trivial trivial this
  trans a b c _ _ _ h1 h2 := keyLt_strict.trans _ _ _ trivial trivial trivial h1 h2
  asymm a b _ _ h := keyLt_strict.asymm _ _ trivial trivial h

theorem toList_of (K : List (Option String)) (S : Option String → ReportSums) (m : Groups)
    (h : ∀ k, m[k]? = if k ∈ K then some (S k) else none) :
    m.toList = (sortUniq keyLt K).map fun k => (k, S k) := by
  have hmem : ∀ k v, (k, v) ∈ m.toList ↔ k ∈ K ∧ v = S k := by
    intro k v
    rw [Std.TreeMap.mem_toList_iff_getElem?_eq_some, h k]
    split
    · rename_i hk; simp [hk, eq_comm]
    · rename_i hk; simp [hk]
  apply sorted_unique pairLt (pairLt_strict S)
  · intro p hp
    rcases p with ⟨k, v⟩
    exact ((hmem k v).1 hp).2
  · intro p hp
    rcases List.mem_map.1 hp with ⟨k, _, rfl⟩
    rfl
  · exact (Std.TreeMap.ordered_keys_toList (t := m)).imp fun {a b} hab => by
      simp only [pairLt]
      unfold keyCmp at hab
      by_cases h1 : keyLt a.1 b.1 = true
      · exact h1
      · by_cases h2 : keyLt b.1 a.1 = true <;> simp [h1, h2] at hab
  · rw [List.pairwise_map]
    exact (pairwise_sortUniq keyLt keyLt_strict _ (fun _ _ => trivial)).imp fun h => h
  · intro p
    rcases p with ⟨k, v⟩
    rw [hmem]
    constructor
    · rintro ⟨hk, rfl⟩
      exact List.mem_map.2 ⟨k, (mem_sortUniq keyLt k _).2 hk, rfl⟩
    · intro hm
      rcases List.mem_map.1 hm with ⟨k', hk', he⟩
      simp only [Prod.mk.injEq] at he
      rcases he with ⟨rfl, rfl⟩
      exact ⟨(mem_sortUniq keyLt _ _).1 hk', rfl⟩

theorem toList_eq (g : Grouping) (rs : List LedgerRecord) (m : Groups)
    (h : ∀ k, m[k]? = if k ∈ rs.map (keyOf g) then some (sums (rs.filter fun r => keyOf g r == k)) else none) :
    m.toList = (sortUniq keyLt (rs.map (keyOf g))).map fun k => (k, sums (rs.filter fun r => keyOf g r == k)) :=
  toList_of _ (fun k => sums (rs.filter fun r => keyOf g r == k)) m h

/-! ## The merge: the groups of the parts folded into the map -/

/-- Whether every amount of the parts has a denominator other than 0, without building paths. -/
def okC (c : UnitCharge) : Bool := c.charge.den != 0 && !unitZero c.unit
def okS (s : ReportSums) : Bool := s.cost.den != 0 && s.charges.all okC
def okP (p : ReportPart) : Bool := p.groups.all (fun g => okS g.sums) && okS p.total

theorem okS_good {s : ReportSums} (h : okS s = true) : GoodS s := by
  simp only [okS, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true] at h
  refine ⟨Nat.pos_of_ne_zero h.1, fun c hc => ?_⟩
  have := h.2 c hc
  simp only [okC, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at this
  exact ⟨Nat.pos_of_ne_zero this.1, (unitZero_false _).1 this.2⟩

theorem okP_good {p : ReportPart} (h : okP p = true) : GoodP p := by
  simp only [okP, Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨fun g hg => okS_good (h.1 g hg), okS_good h.2⟩

theorem addSums_cons (s : ReportSums) (ss : List ReportSums) (hs : GoodS s) (hss : GoodSs ss) :
    addSums (s :: ss) = addSums [s, addSums ss] := by
  have h1 : GoodSs (s :: ss) := by
    intro x hx; rcases List.mem_cons.1 hx with rfl | hx
    · exact hs
    · exact hss x hx
  have h2 : GoodSs [s, addSums ss] := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hs
    · exact good_addSums hss
  exact canon h1 h2 (SV_symm (SV_append (SV_refl [s]) (SV_addSums hss)))

/-- One group of a part added to the group of its key. -/
def mstep (m : Groups) (g : ReportGroup) : Groups :=
  m.alter g.key (fun o => some (addSums [g.sums, o.getD (addSums [])]))

def MInv (p : List ReportGroup) (m : Groups) : Prop :=
  ∀ k, m[k]? = if k ∈ p.map (·.key) then
    some (addSums ((p.reverse.filter fun g => g.key == k).map (·.sums))) else none

theorem minv_step (p : List ReportGroup) (g : ReportGroup) (m : Groups)
    (hg : ∀ x ∈ p ++ [g], GoodS x.sums) (h : MInv p m) : MInv (p ++ [g]) (mstep m g) := by
  have hgs : GoodS g.sums := hg g (by simp)
  have hp : ∀ k, GoodSs ((p.reverse.filter fun g => g.key == k).map (·.sums)) := by
    intro k s hs
    rcases List.mem_map.1 hs with ⟨x, hx, rfl⟩
    exact hg x (by simp [(List.mem_reverse.1 (List.mem_filter.1 hx).1)])
  intro k
  simp only [mstep]
  rw [Std.TreeMap.getElem?_alter]
  by_cases hk : g.key = k
  · subst hk
    simp only [keyCmp_eq_iff.2 rfl, ite_true, List.map_append, List.mem_append, List.map_cons,
      List.map_nil, List.mem_cons, List.not_mem_nil, or_false, or_true, List.reverse_append,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append, List.filter_cons,
      beq_self_eq_true]
    rw [h g.key, addSums_cons _ _ hgs (hp g.key)]
    split
    · simp
    · rename_i hn
      have : (p.reverse.filter fun x => x.key == g.key) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx he
        exact hn (List.mem_map.2 ⟨x, List.mem_reverse.1 hx, by simpa using he⟩)
      simp [this]
  · have hc : keyCmp g.key k ≠ .eq := fun he => hk (keyCmp_eq_iff.1 he)
    have hk' : ¬ k = g.key := fun e => hk e.symm
    have hb : (g.key == k) = false := by simpa using hk
    simp only [hc, ite_false, h k, List.map_append, List.mem_append, List.map_cons, List.map_nil,
      List.mem_cons, List.not_mem_nil, or_false, List.reverse_append, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.singleton_append, List.filter_cons, hb, hk']
    simp

theorem minv_fold : ∀ (l p : List ReportGroup) (m : Groups),
    (∀ x ∈ p ++ l, GoodS x.sums) → MInv p m → MInv (p ++ l) (l.foldl mstep m)
  | [], p, m, _, h => by simpa using h
  | g :: l, p, m, hg, h => by
    simp only [List.foldl_cons]
    have := minv_fold l (p ++ [g]) (mstep m g) (by simpa using hg)
      (minv_step p g m (fun x hx => hg x (by simp at hx ⊢; rcases hx with hx | hx <;> simp [hx])) h)
    simpa using this

/-- The totals of the parts added, from the last. -/
def tstep (acc : ReportSums) (p : ReportPart) : ReportSums := addSums [p.total, acc]

theorem tfold : ∀ (l q : List ReportPart), (∀ x ∈ q ++ l, GoodS x.total) →
    l.foldl tstep (addSums (q.reverse.map (·.total))) = addSums ((q ++ l).reverse.map (·.total))
  | [], q, _ => by simp
  | x :: l, q, hg => by
    simp only [List.foldl_cons]
    have hq : GoodSs (q.reverse.map (·.total)) := by
      intro s hs
      rcases List.mem_map.1 hs with ⟨y, hy, rfl⟩
      exact hg y (by simp [List.mem_reverse.1 hy])
    have e : tstep (addSums (q.reverse.map (·.total))) x = addSums ((q ++ [x]).reverse.map (·.total)) := by
      simp only [tstep, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.singleton_append, List.map_cons]
      exact (addSums_cons _ _ (hg x (by simp)) hq).symm
    rw [e]
    have := tfold l (q ++ [x]) (by simpa using hg)
    simpa using this

end ReportFold

open ReportFold in
/-- The `report` command in one pass: the rows checked by a tail loop, then the rows of the period
folded into the map from key to sums and the total, the map read in key order. -/
def reportFast (rows : List LedgerRecord) (start stop : Nat) (g : Grouping) : Obs :=
  match defectLoop 0 rows with
  | some e => .ledgerError e
  | none =>
    let acc := rows.foldl (stepIf start stop g) ((∅ : Groups), sums [])
    .reported (acc.1.toList.map fun p => ⟨p.1, p.2⟩) acc.2

open ReportFold in
theorem reportFast_eq (rows : List LedgerRecord) (start stop : Nat) (g : Grouping) :
    reportFast rows start stop g = Report.reportObs rows start stop g := by
  unfold reportFast Report.reportObs
  rw [defectLoop_eq]
  cases hd : firstDefect 0 rows with
  | some e => rfl
  | none =>
    simp only
    have hg := (firstDefect_none 0 rows).1 hd
    let rs := rows.filter (inPeriod start stop)
    have hgs : ∀ x ∈ [] ++ rs, Good x := by
      intro x hx
      have hx' : x ∈ rs := by simpa using hx
      exact hg x (List.mem_filter.1 hx').1
    have hi := inv_fold g rs [] _ hgs (inv_nil g)
    simp only [List.nil_append] at hi
    rw [foldl_stepIf, hi.2, toList_eq g rs _ hi.1, List.map_map]
    rfl

/-- The `report` command. -/
def report (rows : List LedgerRecord) (start stop : Nat) (g : Grouping) : Obs :=
  reportFast rows start stop g

theorem report_eq (rows : List LedgerRecord) (start stop : Nat) (g : Grouping) :
    report rows start stop g = Report.reportObs rows start stop g := reportFast_eq rows start stop g

open ReportFold in
/-- The `reportMerge` command in one pass: the amounts checked by a loop (the path of a defect
from `mergeObs` itself); the groups of the parts folded, from the last, into the map from key to
sums, each added to the sums so far; the totals the same way; the map read in key order. -/
def mergeFast (parts : List ReportPart) : Obs :=
  if parts.all okP then
    let m := (parts.flatMap (·.groups)).reverse.foldl mstep (∅ : Groups)
    .reported (m.toList.map fun p => ⟨p.1, p.2⟩) (parts.reverse.foldl tstep (addSums []))
  else Report.mergeObs parts

open ReportFold in
theorem mergeFast_eq (parts : List ReportPart) : mergeFast parts = Report.mergeObs parts := by
  unfold mergeFast
  split
  · rename_i hok
    have hg : ∀ p ∈ parts, GoodP p := fun p hp => okP_good (List.all_eq_true.1 hok p hp)
    rw [mergeObs_good hg]
    simp only [mpart]
    let gs := parts.flatMap (·.groups)
    have hgs : ∀ x ∈ [] ++ gs.reverse, GoodS x.sums := by
      intro x hx
      have hx' : x ∈ gs := by simpa using hx
      rcases List.mem_flatMap.1 hx' with ⟨p, hp, hxp⟩
      exact (hg p hp).1 x hxp
    have hi := minv_fold gs.reverse [] ∅ hgs (by intro k; simp)
    simp only [MInv, List.nil_append, List.reverse_reverse, List.map_reverse, List.mem_reverse] at hi
    have ht := tfold parts.reverse [] (by
      intro x hx
      have hx' : x ∈ parts := by simpa using hx
      exact (hg x hx').2)
    simp only [List.reverse_nil, List.map_nil, List.nil_append, List.reverse_reverse] at ht
    rw [ht, toList_of (gs.map (·.key)) (fun k => addSums ((gs.filter fun g => g.key == k).map (·.sums))) _ hi,
      List.map_map]
    rfl
  · rfl

/-- The `reportMerge` command. -/
def reportMerge (parts : List ReportPart) : Obs :=
  mergeFast parts

theorem reportMerge_eq (parts : List ReportPart) : reportMerge parts = Report.mergeObs parts :=
  mergeFast_eq parts

end Impl
