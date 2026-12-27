import Impl.Limits.Wait
/-
The wait for a resting deployment against the health rule of the router, Spec Know.unhealthy.
-/
namespace Limits
open Spec Spec.Limits Impl.Limits
open Impl.DecideFast (mapOf mapOf_get)

/-- In the order of both ends. -/
def Ordered (ss : List (Nat × Nat)) : Prop := ss.Pairwise fun p q => p.1 ≤ q.1 ∧ p.2 ≤ q.2

def Holds (ss : List (Nat × Nat)) (x : Nat) : Prop := ∃ s ∈ ss, s.1 ≤ x ∧ x < s.2

theorem free_before (x : Nat) : ∀ ss : List (Nat × Nat), (∀ s ∈ ss, x < s.1) → free x ss = x
  | [], _ => rfl
  | (a, b) :: ss, h => by
    have ha : x < a := h (a, b) (by simp)
    rw [free, ite_eq_right (by omega), free_before x ss fun s hs => h s (by simp [hs])]

theorem free_spec : ∀ (ss : List (Nat × Nat)) (x : Nat), Ordered ss →
    x ≤ free x ss ∧ (∀ m, x ≤ m → m < free x ss → Holds ss m) ∧ ¬Holds ss (free x ss)
  | [], x, _ => by simp [free, Holds]
  | (a, b) :: ss, x, h => by
    obtain ⟨ha, hs⟩ := List.pairwise_cons.mp h
    rw [free]
    split
    · rename_i hx
      obtain ⟨le, inside, out⟩ := free_spec ss b hs
      refine ⟨by omega, fun m hm hf => ?_, ?_⟩
      · by_cases hb : m < b
        · exact ⟨(a, b), by simp, by simp; omega⟩
        · obtain ⟨s, hs, h⟩ := inside m (by omega) hf
          exact ⟨s, by simp [hs], h⟩
      · rintro ⟨s, hs, h⟩
        rcases List.mem_cons.mp hs with rfl | hs
        · simp at h; omega
        · exact out ⟨s, hs, h⟩
    · rename_i hx
      obtain ⟨le, inside, out⟩ := free_spec ss x hs
      refine ⟨le, fun m hm hf => ?_, ?_⟩
      · obtain ⟨s, hs, h⟩ := inside m hm hf
        exact ⟨s, by simp [hs], h⟩
      · rintro ⟨s, hs, h⟩
        rcases List.mem_cons.mp hs with rfl | hs
        · by_cases hxa : x < a
          · rw [free_before x ss fun s hs => Nat.lt_of_lt_of_le hxa (ha s hs).1] at h
            simp at h; omega
          · simp at h; omega
        · exact out ⟨s, hs, h⟩

/-- In a list in order, more than `a` items are at most `x` exactly when the item at `a` is. -/
theorem below (x : Nat) : ∀ (l : List Nat) (a : Nat), l.Pairwise (· ≤ ·) →
    (a < (l.filter fun t => decide (t ≤ x)).length ↔ ∃ y, l[a]? = some y ∧ y ≤ x)
  | [], a, _ => by simp
  | u :: l, a, h => by
    obtain ⟨hu, hl⟩ := List.pairwise_cons.mp h
    by_cases hx : u ≤ x
    · rw [List.filter_cons_of_pos (by simpa using hx)]
      cases a with
      | zero => simp [hx]
      | succ a => simpa using below x l a hl
    · have none : (l.filter fun t => decide (t ≤ x)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro t ht
        have := hu t ht
        simp; omega
      rw [List.filter_cons_of_neg (by simpa using hx), none]
      simp only [List.length_nil, Nat.not_lt_zero, false_iff, not_exists, not_and]
      intro y hy
      rcases List.mem_cons.mp (List.mem_of_getElem? hy) with rfl | hy
      · exact hx
      · have := hu y hy; omega

theorem holds_iff (l : List Nat) (a c x : Nat) :
    Holds ((l.drop a).zip (l.map (· + c))) x ↔
      ∃ i y z, l[a + i]? = some y ∧ l[i]? = some z ∧ y ≤ x ∧ x < z + c := by
  constructor
  · rintro ⟨⟨y, z⟩, hs, h⟩
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hs
    rw [List.getElem?_zip_eq_some, List.getElem?_drop, List.getElem?_map] at hi
    obtain ⟨hy, hz⟩ := hi
    obtain ⟨z', hz', rfl⟩ := Option.map_eq_some_iff.mp hz
    exact ⟨i, y, z', hy, hz', h⟩
  · rintro ⟨i, y, z, hy, hz, h⟩
    refine ⟨(y, z + c), List.mem_of_getElem? (i := i) ?_, h⟩
    rw [List.getElem?_zip_eq_some, List.getElem?_drop, List.getElem?_map]
    exact ⟨hy, by simp [hz]⟩

/-- More than `a` of the items are recent at `x` exactly when a span holds `x`. -/
theorem counted (a c x : Nat) : ∀ l : List Nat, l.Pairwise (· ≤ ·) →
    (a < (l.filter fun t => decide (t ≤ x ∧ x - t < c)).length ↔
      Holds ((l.drop a).zip (l.map (· + c))) x)
  | [], _ => by simp [Holds]
  | t :: l, h => by
    obtain ⟨ht, hl⟩ := List.pairwise_cons.mp h
    by_cases old : x < t + c
    · -- every item is younger than the first
      have all : (t :: l).filter (fun t => decide (t ≤ x ∧ x - t < c)) = (t :: l).filter fun t => decide (t ≤ x) := by
        apply List.filter_congr
        intro u hu
        have : t ≤ u := by
          rcases List.mem_cons.mp hu with rfl | hu
          · exact Nat.le_refl _
          · exact ht u hu
        simp; omega
      rw [all, below x _ a h, holds_iff]
      constructor
      · rintro ⟨y, hy, le⟩
        exact ⟨0, y, t, by simpa using hy, by simp, le, old⟩
      · rintro ⟨i, y, _, hy, _, le, _⟩
        obtain ⟨hi, hy⟩ := List.getElem?_eq_some_iff.mp hy
        have ha : a < (t :: l).length := by omega
        refine ⟨(t :: l)[a], by simp, Nat.le_trans ?_ le⟩
        rw [← hy]
        by_cases hz : i = 0
        · subst hz; simp
        · exact List.pairwise_iff_getElem.mp h a (a + i) ha hi (by omega)
    · rw [List.filter_cons_of_neg (by simp; omega), counted a c x l hl, holds_iff, holds_iff]
      constructor
      · rintro ⟨i, y, z, hy, hz, h⟩
        exact ⟨i + 1, y, z, by simpa [← Nat.add_assoc] using hy, by simpa using hz, h⟩
      · rintro ⟨i, y, z, hy, hz, le, lt⟩
        cases i with
        | zero => simp at hz; subst hz; omega
        | succ i => exact ⟨i, y, z, by simpa [← Nat.add_assoc] using hy, by simpa using hz, le, lt⟩

theorem spans_ordered (r : HealthCfg) (fs : List Nat) : Ordered (spans r fs) := by
  have sorted : (fs.mergeSort).Pairwise (· ≤ ·) := by
    have := List.pairwise_mergeSort (le := fun a b : Nat => decide (a ≤ b))
      (by simp; omega) (by simp; omega) fs
    simpa using this
  unfold Ordered spans
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [List.length_zip, List.length_drop, List.length_map] at hi hj
  simp only [List.getElem_zip, List.getElem_drop, List.getElem_map]
  have := List.pairwise_iff_getElem.mp sorted
  exact ⟨this _ _ (by omega) (by omega) (by omega), Nat.add_le_add_right (this _ _ (by omega) (by omega) hij) _⟩

/-- The failures the health rule counts at `x` are too many exactly inside the spans. -/
theorem spans_holds (r : HealthCfg) (fs : List Nat) (x : Nat) :
    Holds (spans r fs) x ↔
      r.allowedFails < (fs.filter fun t => decide (t ≤ x ∧ x - t < r.cooldownSeconds)).length := by
  have sorted : (fs.mergeSort).Pairwise (· ≤ ·) := by
    have := List.pairwise_mergeSort (le := fun a b : Nat => decide (a ≤ b))
      (by simp; omega) (by simp; omega) fs
    simpa using this
  rw [← ((List.mergeSort_perm fs _).filter _).length_eq]
  exact (counted _ _ _ _ sorted).symm

/-- The row rests at `x`. -/
def RowRests (r : HealthCfg) (e : HealthEntry) (x : Nat) : Prop :=
  (∃ p, e.pausedUntil = some p ∧ x < p) ∨ Holds (spans r e.failures) x

theorem back_spec (r : HealthCfg) (now : Nat) (e : HealthEntry) :
    now ≤ back r now e ∧ (∀ m, now ≤ m → m < back r now e → RowRests r e m) ∧
      ¬RowRests r e (back r now e) := by
  obtain ⟨le, inside, out⟩ := free_spec (spans r e.failures) (max now (e.pausedUntil.getD 0)) (spans_ordered _ _)
  refine ⟨by unfold back; omega, fun m hm hb => ?_, ?_⟩
  · by_cases hp : m < e.pausedUntil.getD 0
    · cases h : e.pausedUntil with
      | none => simp [h] at hp
      | some p => exact .inl ⟨p, h, by simpa [h] using hp⟩
    · exact .inr (inside m (by omega) hb)
  · rintro (⟨p, h, lt⟩ | h)
    · unfold back at lt
      simp only [h, Option.getD_some] at lt le
      omega
    · exact out h

theorem rests_iff (K : Know) (d : String) :
    Rests K d ↔ ∃ e dep, K.entry d = some e ∧ K.config.deployment? d = some dep ∧
      RowRests K.config.health e K.now := by
  unfold Rests Know.unhealthy RowRests
  simp only [spans_holds]
  cases he : K.entry d with
  | none => simp
  | some e =>
    cases hd : K.config.deployment? d with
    | none => simp
    | some dep =>
      cases hp : e.pausedUntil with
      | none =>
        simp only [Know.unhealthy.rest, gt_iff_lt]
        repeat' split
        all_goals simp_all
      | some p =>
        simp only [Know.unhealthy.rest, gt_iff_lt]
        repeat' split
        all_goals simp_all

/-- Once a deployment no longer rests, only the last minute's rate can still pass it over. -/
theorem returned {K : Know} {d : String} (h : ¬Rests K d) {r : SkipReason} (hr : K.unhealthy d = some r) :
    r = .overRpm ∨ r = .overTpm := by
  have kinds : (∃ t, r = .paused t) ∨ (∃ n, r = .failing n) ∨ r = .overRpm ∨ r = .overTpm := by
    unfold Know.unhealthy at hr
    simp only [Know.unhealthy.rest] at hr
    repeat' split at hr
    all_goals cases hr
    all_goals simp
  rcases kinds with ⟨t, rfl⟩ | ⟨n, rfl⟩ | k
  · exact absurd (.inl ⟨t, hr⟩) h
  · exact absurd (.inr ⟨n, hr⟩) h
  · exact k

theorem left_iff (r : HealthCfg) (now : Nat) (e : HealthEntry) (n : Nat) :
    left r now e = some n ↔ RowRests r e now ∧ now + n = back r now e := by
  obtain ⟨le, inside, out⟩ := back_spec r now e
  unfold left
  dsimp only
  split
  · rename_i h
    simp only [reduceCtorEq, false_iff, not_and]
    intro hr
    rw [show back r now e = now by omega] at out
    exact absurd hr out
  · simp only [Option.some.injEq]
    exact ⟨fun h => ⟨inside now (Nat.le_refl _) (by omega), by omega⟩, fun h => by omega⟩

/-- The waits are those of the deployments that rest. -/
theorem mem_waits (K : Know) (n : Nat) :
    n ∈ (K.config.deployments.filterMap fun d =>
        ((mapOf (·.deployment) K.health)[d.id]?).bind (left K.config.health K.now)) ↔
      ∃ d e, K.entry d = some e ∧ Rests K d ∧ K.now + n = back K.config.health K.now e := by
  have entry : ∀ d : String, (mapOf (·.deployment) K.health)[d]? = K.entry d := fun d => mapOf_get _ _ _
  simp only [List.mem_filterMap, entry, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨dep, hd, e, he, hn⟩
    obtain ⟨hr, hn⟩ := (left_iff _ _ _ _).mp hn
    have known : (K.config.deployment? dep.id).isSome := by
      rw [Config.deployment?, List.find?_isSome]
      exact ⟨dep, hd, by simp⟩
    obtain ⟨dep', hd'⟩ := Option.isSome_iff_exists.mp known
    exact ⟨dep.id, e, he, (rests_iff K _).mpr ⟨e, dep', he, hd', hr⟩, hn⟩
  · rintro ⟨d, e, he, hr, hn⟩
    obtain ⟨e', dep, he', hd, hr⟩ := (rests_iff K d).mp hr
    cases he.symm.trans he'
    have id : dep.id = d := by simpa using List.find?_some hd
    exact ⟨dep, List.mem_of_find?_eq_some hd, e, id ▸ he, (left_iff _ _ _ _).mpr ⟨hr, hn⟩⟩

theorem rests_later (K : Know) (d : String) (m : Nat) (e : HealthEntry) (he : K.entry d = some e)
    (h : Rests K d) : Rests (later K m) d ↔ RowRests K.config.health e (K.now + m) := by
  obtain ⟨e', dep, he', hd, -⟩ := (rests_iff K d).mp h
  cases he.symm.trans he'
  rw [rests_iff]
  constructor
  · rintro ⟨e'', _, h1, _, h3⟩
    cases (show K.entry d = some e'' from h1).symm.trans he
    exact h3
  · exact fun h => ⟨e, dep, he, hd, h⟩

theorem longest_pos (h : HealthCfg) : 1 ≤ longest h := by unfold longest; split <;> omega

theorem rest_pos {c : Config} {health : List HealthEntry} {now n : Nat} (h : rest c health now = some n) :
    1 ≤ n := by
  unfold rest at h
  obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨d, -, hs⟩ := List.mem_filterMap.mp (List.min?_mem hw)
  obtain ⟨e, -, hs⟩ := Option.bind_eq_some_iff.mp hs
  unfold left at hs
  dsimp only at hs
  have := longest_pos c.health
  split at hs
  · cases hs
  · cases hs; omega

theorem rest_none (K : Know) : rest K.config K.health K.now = none ↔ ∀ d, ¬Rests K d := by
  unfold rest
  simp only [Option.map_eq_none_iff, List.min?_eq_none_iff, List.eq_nil_iff_forall_not_mem, mem_waits]
  constructor
  · intro h d hr
    obtain ⟨e, dep, he, hd, -⟩ := (rests_iff K d).mp hr
    obtain ⟨le, -, -⟩ := back_spec K.config.health K.now e
    exact h (back K.config.health K.now e - K.now) ⟨d, e, he, hr, by omega⟩
  · rintro h n ⟨d, e, -, hr, -⟩
    exact h d hr

theorem rest_some (K : Know) (n : Nat) (h : rest K.config K.health K.now = some n) :
    n ≤ longest K.config.health ∧
      (∀ m, m < n → ∀ d, Rests K d → Rests (later K m) d) ∧
      (n < longest K.config.health → ∃ d, Rests K d ∧ ¬Rests (later K n) d) := by
  unfold rest at h
  obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨mem, least⟩ := List.min?_eq_some_iff.mp hw
  obtain ⟨d, e, he, hr, hn⟩ := (mem_waits K w).mp mem
  refine ⟨by omega, fun m hm d hr => ?_, fun lt => ⟨d, hr, ?_⟩⟩
  · obtain ⟨e, dep, he, hd, -⟩ := (rests_iff K d).mp hr
    obtain ⟨le, inside, -⟩ := back_spec K.config.health K.now e
    have := least (back K.config.health K.now e - K.now) ((mem_waits K _).mpr ⟨d, e, he, hr, by omega⟩)
    exact (rests_later K d m e he hr).mpr (inside _ (by omega) (by omega))
  · rw [rests_later K d _ e he hr, show min w (longest K.config.health) = w by omega, hn]
    exact (back_spec K.config.health K.now e).2.2

theorem number_den {h : String} {x : Ratio} (hx : number h = some x) : 0 < x.den := by
  have den (c : Prop) [Decidable c] (a b k : Nat) : 0 < (if c then (⟨a, 1⟩ : Ratio) else ⟨b, 10 ^ k⟩).den := by
    split
    · exact Nat.one_pos
    · exact Nat.pow_pos (by decide)
  unfold number at hx
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_left_eq_some, Option.some.injEq] at hx
  obtain ⟨_, -, -, rfl⟩ := hx
  exact den _ _ _ _

theorem asks_den {h : String} {x : Ratio} (hx : asks h = some (.seconds x)) : 0 < x.den := by
  unfold asks at hx
  dsimp only at hx
  split at hx
  · cases hx
  · cases hn : number h.trimAscii.copy with
    | none => simp [hn] at hx
    | some y =>
      simp only [hn, Option.map_some, Option.orElse_eq_orElse, Option.orElse_eq_or, Option.some_or,
        Option.some.injEq, Asks.seconds.injEq] at hx
      exact hx ▸ number_den hn

/-- `delay` is the one number of seconds that meets what is asked. -/
theorem delay_met {h : String} {a : Asks} (ha : asks h = some a) (now n : Nat) :
    a.Met now n ↔ n = delay now a := by
  cases a with
  | moment t => simp only [Asks.Met, delay]; omega
  | seconds x =>
    have pos := asks_den ha
    simp only [Asks.Met, delay]
    have lower : ∀ n, x.num ≤ n * x.den ↔ (x.num + x.den - 1) / x.den ≤ n := by
      intro n
      rw [Nat.div_le_iff_le_mul_add_pred pos, Nat.mul_comm x.den n]
      omega
    have upper : ∀ n, 1 ≤ n → ((n - 1) * x.den < x.num ↔ n ≤ (x.num + x.den - 1) / x.den) := by
      intro n hn
      rw [Nat.le_div_iff_mul_le pos, Nat.sub_mul]
      have : 1 * x.den ≤ n * x.den := Nat.mul_le_mul_right _ hn
      omega
    rw [lower]
    constructor
    · rintro ⟨one, le, rfl | gt⟩
      · omega
      · have := (upper n one).mp gt; omega
    · rintro rfl
      refine ⟨by omega, by omega, ?_⟩
      by_cases one : max 1 ((x.num + x.den - 1) / x.den) = 1
      · exact .inl one
      · exact .inr ((upper _ (by omega)).mpr (by omega))

theorem attempt_iff (status : Nat) (header : String) (now n : Nat) :
    wait (.attempt status header now) = some n ↔
      status ≠ 200 ∧ n < never ∧ ∃ a, asks header = some a ∧ a.Met now n := by
  unfold wait
  dsimp only
  split
  · simp_all
  · rename_i hs
    simp only [Option.filter_eq_some_iff, Option.map_eq_some_iff, decide_eq_true_eq, ne_eq, hs, not_false_eq_true, true_and]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, lt⟩
      exact ⟨lt, a, ha, (delay_met ha now _).mpr rfl⟩
    · rintro ⟨lt, a, ha, met⟩
      exact ⟨⟨a, ha, ((delay_met ha now n).mp met).symm⟩, lt⟩

theorem asked_iff (attempts : List (Nat × Nat)) (c : Config) (health : List HealthEntry) (now n : Nat) :
    wait (.route 429 attempts c health now) = some n ↔
      n ≠ 0 ∧ (429, n) ∈ attempts ∧ ∀ m, m ≠ 0 → (429, m) ∈ attempts → n ≤ m := by
  have mem : ∀ m, m ∈ (attempts.filterMap fun (s, n) => if s = 429 ∧ n ≠ 0 then some n else none) ↔
      m ≠ 0 ∧ (429, m) ∈ attempts := by
    intro m
    simp only [List.mem_filterMap, Prod.exists, Option.ite_none_right_eq_some, Option.some.injEq]
    constructor
    · rintro ⟨_, _, h, ⟨rfl, hn⟩, rfl⟩; exact ⟨hn, h⟩
    · rintro ⟨hn, h⟩; exact ⟨_, _, h, ⟨rfl, hn⟩, rfl⟩
  simp only [wait, ↓reduceIte, List.min?_eq_some_iff, mem, and_assoc, and_imp]

end Limits
