import Spec
import Impl.Router
import Std.Data.HashSet
/-
The billing section's check in one pass per list: the names of plans, accounts, users, keys, prices
and costs are inserted into a hash set sized for the list while each element is checked against the
sets built before it (users against plans and accounts, keys against users and routes); a name
already in the set is a duplicate. The config's routes and models are put in a hash set once. When
this check says "valid", `Spec.Billing.check` is `none` (`okB_sound`); otherwise the exact
first-error computation runs, so the first error in document order and its path strings are built
only then.

Contract: `checkFastB_eq : checkFastB c b = Spec.Billing.check c b`.
-/
namespace Impl.BillingCheck
open Spec Spec.Billing

/-! ## `first` -/

theorem first_nil : first [] = none := rfl

theorem first_cons {x : Option BillingError} {l : List (Option BillingError)} (hx : x = none)
    (hl : first l = none) : first (x :: l) = none := by
  subst hx
  simpa [first] using hl

theorem first_app {a b : List (Option BillingError)} (ha : first a = none) (hb : first b = none) :
    first (a ++ b) = none := by
  simp only [first, List.head?_eq_none_iff] at ha hb ⊢
  simp [List.filterMap_append, ha, hb]

theorem first_all {l : List (Option BillingError)} (h : ∀ x ∈ l, x = none) : first l = none := by
  have : l.filterMap id = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro a ha
    simp [h a ha]
  simp [first, this]

theorem first_map {α : Type} {f : α → Option BillingError} {l : List α} (h : ∀ a ∈ l, f a = none) :
    first (l.map f) = none := by
  apply first_all
  intro x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  exact h a ha

/-! ## Duplicates -/

theorem take_not_contains (l : List String) (n : String) (i : Nat) (hn : l.Nodup)
    (hi : l[i]? = some n) : (l.take i).contains n = false := by
  have hl : l = l.take i ++ l.drop i := (List.take_append_drop i l).symm
  have hd : n ∈ l.drop i := by
    rw [List.mem_iff_getElem?]
    exact ⟨0, by simp [hi]⟩
  rw [hl, List.nodup_append] at hn
  apply Bool.eq_false_iff.mpr
  intro hc
  exact hn.2.2 _ (List.contains_iff_mem.mp hc) _ hd rfl

theorem dup_nodup (path : String → String) (names : List String) (hn : names.Nodup) :
    dup path names = none := by
  apply first_map
  intro ⟨n, i⟩ hi
  have hi' := List.mk_mem_zipIdx_iff_getElem?.mp hi
  simp only [take_not_contains names n i hn hi', Bool.false_eq_true, ↓reduceIte]

/-! ## Small lists without duplicates -/

/-- No name twice, for the short lists of a limit set. -/
def nodupL : List String → Bool
  | [] => true
  | a :: t => !t.contains a && nodupL t

theorem nodupL_sound : ∀ (l : List String), nodupL l = true → l.Nodup
  | [], _ => List.nodup_nil
  | a :: t, h => by
    simp only [nodupL, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨?_, nodupL_sound t h.2⟩
    intro hm
    have := List.contains_iff_mem.mpr hm
    rw [h.1] at this
    exact Bool.false_ne_true this

/-! ## One pass: names into a hash set, duplicates and per-element checks together -/

/-- Inserts the names `f a` of `l` into `s` while `ok a` holds: `none` at the first element that
fails `ok` or whose name is in the set already. -/
@[specialize] def scan {α : Type} (f : α → String) (ok : α → Bool) (s : Std.HashSet String) :
    List α → Option (Std.HashSet String)
  | [] => some s
  | a :: t =>
    if ok a then
      let r := s.containsThenInsert (f a)
      if r.1 then none else scan f ok r.2 t
    else none

theorem scan_sound {α : Type} (f : α → String) (ok : α → Bool) :
    ∀ (l : List α) (s s' : Std.HashSet String), scan f ok s l = some s' →
      (l.map f).Nodup ∧ (∀ a ∈ l, ok a = true) ∧ (∀ a ∈ l, s.contains (f a) = false) ∧
      ∀ n, s'.contains n = true → s.contains n = true ∨ ∃ a ∈ l, f a = n
  | [], s, s', h => by
    simp only [scan, Option.some.injEq] at h
    subst h
    exact ⟨List.nodup_nil, by simp, by simp, fun n hn => Or.inl hn⟩
  | a :: t, s, s', h => by
    simp only [scan, Std.HashSet.containsThenInsert_fst, Std.HashSet.containsThenInsert_snd] at h
    by_cases hok : ok a = true
    · simp only [hok, ↓reduceIte] at h
      by_cases hc : s.contains (f a) = true
      · simp only [hc, ↓reduceIte] at h
        cases h
      · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨hn, hall, hnot, hmem⟩ := scan_sound f ok t _ s' h
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [List.map_cons, List.nodup_cons]
          refine ⟨?_, hn⟩
          intro hm
          obtain ⟨b, hb, hfb⟩ := List.mem_map.mp hm
          have := hnot b hb
          rw [Std.HashSet.contains_insert, hfb] at this
          simp at this
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hok
          · exact hall x hx
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · simpa using hc
          · have := hnot x hx
            rw [Std.HashSet.contains_insert, Bool.or_eq_false_iff] at this
            exact this.2
        · intro n hn'
          rcases hmem n hn' with h1 | ⟨b, hb, hfb⟩
          · rw [Std.HashSet.contains_insert, Bool.or_eq_true] at h1
            rcases h1 with h1 | h1
            · exact Or.inr ⟨a, List.mem_cons_self, by simpa using h1⟩
            · exact Or.inl h1
          · exact Or.inr ⟨b, List.mem_cons_of_mem _ hb, hfb⟩
    · simp only [hok, Bool.false_eq_true, ↓reduceIte] at h
      cases h

/-- `scan` from an empty set sized for the list. -/
@[specialize] def scan0 {α : Type} (f : α → String) (ok : α → Bool) (l : List α) : Option (Std.HashSet String) :=
  scan f ok (Std.HashSet.emptyWithCapacity l.length) l

theorem scan0_sound {α : Type} {f : α → String} {ok : α → Bool} {l : List α}
    {s : Std.HashSet String} (h : scan0 f ok l = some s) :
    (l.map f).Nodup ∧ (∀ a ∈ l, ok a = true) ∧ ∀ n, s.contains n = true → l.any (f · == n) = true := by
  obtain ⟨hn, hall, _, hmem⟩ := scan_sound f ok l _ s h
  refine ⟨hn, hall, fun n hc => ?_⟩
  rcases hmem n hc with h1 | ⟨a, ha, rfl⟩
  · simp at h1
  · exact List.any_eq_true.mpr ⟨a, ha, by simp⟩

theorem scan0_isSome {α : Type} {f : α → String} {ok : α → Bool} {l : List α}
    (h : (scan0 f ok l).isSome = true) : (l.map f).Nodup ∧ ∀ a ∈ l, ok a = true := by
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨hn, hall, _⟩ := scan0_sound hs
  exact ⟨hn, hall⟩

/-! ## The config's routes and models -/

def routeSet (c : Config) : Std.HashSet String := Std.HashSet.ofList (c.routes.map (·.name))

def modelSet (c : Config) : Std.HashSet String := Std.HashSet.ofList (c.models.map (·.name))

theorem route_of {c : Config} {r : String} (h : (routeSet c).contains r = true) :
    (c.route? r).isSome := Impl.CheckFast.find_of_contains c.routes (·.name) r h

theorem model_of {c : Config} {r : String} (h : (modelSet c).contains r = true) :
    (c.model? r).isSome := Impl.CheckFast.find_of_contains c.models (·.name) r h

/-! ## The parts -/

def rOk (r : Ratio) : Bool := r.den != 0

theorem ratio_none (p : String) (r : Ratio) (h : rOk r = true) : ratio p r = none := by
  simp only [rOk, bne_iff_ne, ne_eq] at h
  simp [ratio, h]

theorem ratios_none (p : String) (l : List Ratio) (h : l.all rOk = true) : ratios p l = none := by
  apply first_map
  intro r hr
  exact ratio_none p r (List.all_eq_true.mp h r hr)

def windowOk : WindowKind → Bool
  | .rollingHours 0 | .rollingDays 0 => false
  | _ => true

def limitOk (l : LimitCfg) : Bool := windowOk l.window && rOk l.amount

theorem limit_none (p : String) (l : LimitCfg) (h : limitOk l = true) : limit p l = none := by
  simp only [limitOk, Bool.and_eq_true] at h
  apply first_cons _ (first_cons (ratio_none _ _ h.2) first_nil)
  have h1 := h.1
  revert h1
  cases l.window with
  | rollingHours n => cases n <;> simp [windowOk]
  | rollingDays n => cases n <;> simp [windowOk]
  | _ => simp [windowOk]

def limitsOk : List LimitCfg → Bool
  | [] => true
  | ls => nodupL (ls.map (·.name)) && ls.all limitOk

theorem limits_none (p : String) (ls : List LimitCfg) (h : limitsOk ls = true) : limits p ls = none := by
  cases ls with
  | nil => rfl
  | cons l t =>
    simp only [limitsOk, Bool.and_eq_true, List.all_eq_true] at h
    apply first_cons (dup_nodup _ _ (nodupL_sound _ h.1))
    apply first_map
    intro ⟨l', i⟩ hi
    exact limit_none _ l' (h.2 l' (List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp hi)))

def routesOk (R : Std.HashSet String) : Option (List String) → Bool
  | some rs => rs.all R.contains
  | none => true

theorem routeList_none {c : Config} (p : String) (o : Option (List String))
    (h : routesOk (routeSet c) o = true) : routeList c p o = none := by
  cases o with
  | none => rfl
  | some rs =>
    simp only [routesOk, List.all_eq_true] at h
    apply first_map
    intro r hr
    simp [route_of (h r hr)]

def optIn (s : Std.HashSet String) : Option String → Bool
  | some n => s.contains n
  | none => true

def planOk (R : Std.HashSet String) (p : PlanCfg) : Bool :=
  limitsOk p.limits && routesOk R p.routes && rOk p.overdraft

def accountOk (a : AccountCfg) : Bool := limitsOk a.limits && rOk a.overdraft

def userOk (P A : Std.HashSet String) (u : UserCfg) : Bool :=
  P.contains u.plan && optIn A u.account && limitsOk u.limits

def keyOk (U R : Std.HashSet String) (k : UserKeyCfg) : Bool := U.contains k.user && routesOk R k.routes

def priceOk (S : Std.HashSet String) (e : NamedPrice) : Bool :=
  S.contains e.name && (priceRatios e.price.tokens ++ extraRatios e.price.extras).all rOk

def costOk (M : Std.HashSet String) (e : ModelCost) : Bool :=
  M.contains e.model && (extraRatios e.extras).all rOk

/-- A limit name some plan or user (scope user), or some account (scope account) defines. -/
def limitNamed (b : Billing) : Scope → String → Bool
  | .user, l => b.plans.any (·.limits.any (·.name == l)) || b.users.any (·.limits.any (·.name == l))
  | .account, l => b.accounts.any (·.limits.any (·.name == l))

def guardOk (b : Billing) : Scope × String × BudgetTest → Bool
  | (sc, l, t) =>
    limitNamed b sc l
    && (match t with
      | .remainingBelow r | .usedAtLeast r => rOk r
      | .reached => true)

theorem guard_none (b : Billing) (p : String) (g : Scope × String × BudgetTest)
    (h : guardOk b g = true) : guardCheck b p g = none := by
  obtain ⟨sc, l, t⟩ := g
  simp only [guardOk, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  cases sc <;> cases t <;> simp_all [guardCheck, limitNamed, rOk, ratio, List.any_eq_true] <;> grind

def guardsOk (b : Billing) (r : RouteCfg) : Bool := ((conds r.strategy).flatMap budgets).all (guardOk b)

def unitOk : BillingUnit → Bool
  | .credits r => r.den != 0 && r.num != 0
  | _ => true

/-- `true`: the billing section passes the check. -/
def okB (c : Config) (b : Billing) : Bool :=
  unitOk b.unit &&
  let R := routeSet c
  match scan0 (·.name) (planOk R) b.plans with
  | none => false
  | some P =>
    match scan0 (·.id) accountOk b.accounts with
    | none => false
    | some A =>
      match scan0 (·.id) (userOk P A) b.users with
      | none => false
      | some U =>
        (scan0 (·.key) (keyOk U R) b.keys).isSome && optIn P b.defaultPlan
        && rOk b.prices.markupPercent
        && (let M := modelSet c
            (scan0 (·.name) (priceOk M) b.prices.models).isSome
            && (scan0 (·.name) (priceOk R) b.prices.routes).isSome
            && (scan0 (·.model) (costOk M) b.costs).isSome)
        && c.routes.all (guardsOk b)

theorem okB_sound (c : Config) (b : Billing) (h : okB c b = true) : check c b = none := by
  simp only [okB, Bool.and_eq_true] at h
  obtain ⟨h1, h⟩ := h
  split at h
  · cases h
  rename_i P hP
  split at h
  · cases h
  rename_i A hA
  split at h
  · cases h
  rename_i U hU
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hK, h10⟩, h11⟩, ⟨⟨hMP, hRP⟩, hC⟩⟩, h18⟩ := h
  obtain ⟨h2, h3, hPm⟩ := scan0_sound hP
  obtain ⟨h4, h5, hAm⟩ := scan0_sound hA
  obtain ⟨h6, h7, hUm⟩ := scan0_sound hU
  obtain ⟨h8, h9⟩ := scan0_isSome hK
  obtain ⟨h12, h13⟩ := scan0_isSome hMP
  obtain ⟨h14, h15⟩ := scan0_isSome hRP
  obtain ⟨h16, h17⟩ := scan0_isSome hC
  rw [List.all_eq_true] at h18
  unfold check
  refine first_app (first_app (first_app (first_app (first_app (first_app (first_app (first_app (first_app (first_app (first_app (first_app (first_app (first_app (first_cons ?_ (first_cons (dup_nodup _ _ h2) first_nil))
    (first_map ?_))
    (first_cons (dup_nodup _ _ h4) first_nil))
    (first_map ?_))
    (first_cons (dup_nodup _ _ h6) first_nil))
    (first_map ?_))
    (first_cons (dup_nodup _ _ h8) first_nil))
    (first_map ?_))
    (first_cons ?_ (first_cons (ratio_none _ _ h11) (first_cons (dup_nodup _ _ h12) first_nil))))
    (first_map ?_))
    (first_cons (dup_nodup _ _ h14) first_nil))
    (first_map ?_))
    (first_cons (dup_nodup _ _ h16) first_nil))
    (first_map ?_))
    (first_map ?_)
  · revert h1
    cases b.unit with
    | credits r => simp only [unitOk, Bool.and_eq_true, bne_iff_ne, ne_eq]; intro h; simp [h.1, h.2]
    | _ => intro _; rfl
  · intro p hp
    have h := h3 p hp
    simp only [planOk, Bool.and_eq_true] at h
    exact first_cons (limits_none _ _ h.1.1) (first_cons (routeList_none _ _ h.1.2)
      (first_cons (ratio_none _ _ h.2) first_nil))
  · intro a ha
    have h := h5 a ha
    simp only [accountOk, Bool.and_eq_true] at h
    exact first_cons (limits_none _ _ h.1) (first_cons (ratio_none _ _ h.2) first_nil)
  · intro u hu
    have h := h7 u hu
    simp only [userOk, Bool.and_eq_true] at h
    obtain ⟨⟨hp, ha⟩, hl⟩ := h
    refine first_cons ?_ (first_cons ?_ (first_cons (limits_none _ _ hl) first_nil))
    · simp [hPm u.plan hp]
    · revert ha
      cases u.account with
      | none => intro _; rfl
      | some a => intro ha; simp [hAm a ha]
  · intro k hk
    have h := h9 k hk
    simp only [keyOk, Bool.and_eq_true] at h
    refine first_cons ?_ (first_cons (routeList_none _ _ h.2) first_nil)
    simp [hUm k.user h.1]
  · revert h10
    cases b.defaultPlan with
    | none => intro _; rfl
    | some p => intro hp; simp [hPm p hp]
  · intro e he
    have h := h13 e he
    simp only [priceOk, Bool.and_eq_true] at h
    refine first_cons ?_ (first_cons (ratios_none _ _ h.2) first_nil)
    simp [model_of h.1]
  · intro e he
    have h := h15 e he
    simp only [priceOk, Bool.and_eq_true] at h
    refine first_cons ?_ (first_cons (ratios_none _ _ h.2) first_nil)
    simp [route_of h.1]
  · intro e he
    have h := h17 e he
    simp only [costOk, Bool.and_eq_true] at h
    refine first_cons ?_ (first_cons (ratios_none _ _ h.2) first_nil)
    simp [model_of h.1]
  · intro r hr
    have h := h18 r hr
    simp only [guardsOk, List.all_eq_true] at h
    apply first_map
    intro g hg
    exact guard_none b _ g (h g hg)

/-- The billing check: the one-pass hash-set check, and when it finds a problem, the exact first
problem in document order. -/
def checkFastB (c : Config) (b : Billing) : Option BillingError :=
  if okB c b then none else check c b

theorem checkFastB_eq (c : Config) (b : Billing) : checkFastB c b = check c b := by
  unfold checkFastB
  split
  · exact (okB_sound c b ‹_›).symm
  · rfl

end Impl.BillingCheck
