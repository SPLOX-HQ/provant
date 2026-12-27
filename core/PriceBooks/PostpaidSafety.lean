import PriceBooks.Calculation
import PriceBooks.Postpaid
/- Postpaid safety for arbitrary finite deliveries, using the executable price_books arithmetic. -/
namespace PriceBooks.Postpaid
open Spec.PriceBooks

/-- No saturating subtraction can turn inconsistent details into a billable observation. -/
theorem normalize_iff (e : Evidence) (u : Buckets) : normalize e = some u ↔ Measured e u := by
  cases e with
  | measured m =>
    cases u
    simp only [normalize, Measured]
    split
    · simp only [Option.some.injEq, Buckets.mk.injEq]
      constructor <;> rintro ⟨_, _, _, _, _⟩ <;> omega
    · simp only [reduceCtorEq, false_iff]
      rintro ⟨_, _, _, _, _⟩; omega
  | _ => simp [normalize, Measured]

private theorem none_iff (e : Evidence) : normalize e = none ↔ ¬ ∃ u, Measured e u := by
  simp only [← normalize_iff]
  cases normalize e <;> simp

theorem dispatch (s : State) (op : Op) :
    (step Impl.priceBooks s op).reply = .dispatched ↔ ∃ p, s = .pinned p ∧ op = .dispatch p := by
  cases s <;> cases op <;> simp [step]
  all_goals split <;> first | simp_all | split <;> simp

private theorem step_pin {p : Intent} {s : State} (h : s.pin = some p) (op : Op) :
    (step Impl.priceBooks s op).state.pin = some p := by
  cases s <;> cases h <;> cases op <;> simp only [step] <;> try rfl
  all_goals split <;> first | rfl | split <;> rfl

/-- From intent onwards, even another authenticated intent cannot replace the original. -/
theorem pinned (s : State) (p : Intent) (ops : List Op) (h : s.pin = some p) :
    (run (step Impl.priceBooks) s ops).1.pin = some p := by
  suffices ∀ log : Log, log.1.pin = some p →
      (ops.foldl (deliver (step Impl.priceBooks)) log).1.pin = some p from this (s, []) h
  induction ops with
  | nil => exact fun _ h => h
  | cons op ops ih => exact fun _ h => ih _ (step_pin h op)

private theorem frozen (s : State) (ops : List Op)
    (stop : ∀ op, deliver (step Impl.priceBooks) (s, []) op = (s, [])) :
    run (step Impl.priceBooks) s ops = (s, []) := by
  unfold run
  induction ops with
  | nil => rfl
  | cons op ops ih => rw [List.foldl_cons, stop op, ih]

theorem paid_final (r : Receipt) (ops : List Op) :
    run (step Impl.priceBooks) (.paid r) ops = (.paid r, []) :=
  frozen _ _ (by intro op; cases op <;> rfl)

theorem review_final (p : Intent) (ops : List Op) :
    run (step Impl.priceBooks) (.review p) ops = (.review p, []) :=
  frozen _ _ (by intro op; cases op <;> rfl)

theorem measured (p : Intent) (e : Evidence) (u : Buckets) (h : Measured e u) :
    step Impl.priceBooks (.sent p) (.observe e) =
      ⟨.ready (invoice Impl.priceBooks p u), .accepted, []⟩ := by
  simp [step, (normalize_iff _ _).mpr h]

/-- Unknown, estimated, ambiguous or inconsistent: later deliveries cannot revive this id. -/
theorem review (p : Intent) (e : Evidence) (ops : List Op) (h : ¬ ∃ u, Measured e u) :
    run (step Impl.priceBooks) (.sent p) (.observe e :: ops) = (.review p, []) := by
  have first : deliver (step Impl.priceBooks) (.sent p, []) (.observe e) = (.review p, []) := by
    simp [deliver, step, (none_iff e).mpr h]
  rw [run, List.foldl_cons, first]
  exact review_final p ops

theorem reject (b d : Bill) (c : Choice) (rated : Prices b.usage b.intent.books b.amounts)
    (bad : d ≠ b ∨ b.intent.books[c.index]? = none) :
    step Impl.priceBooks (.ready b) (.commit d c) = ⟨.ready b, .rejected, []⟩ := by
  rcases bad with bad | bad
  · simp [step, bad]
  · simp [step, (prices_iff _ _ _).mp rated, Impl.priceBooks, bad]

theorem fulfills : Fulfills Prices (step Impl.priceBooks) := by
  intro p e u ns c book n valid rated offered price
  have nonempty : p.books ≠ [] := by intro nil; simp [nil] at offered
  have amount : ns[c.index]? = some n := by
    rw [(prices_iff _ _ _).mp rated, Impl.priceBooks, List.getElem?_map, offered,
      (amount_iff _ _ _).mp price]
    rfl
  have billed : invoice Impl.priceBooks p u = ⟨p, u, ns⟩ := by
    rw [(prices_iff _ _ _).mp rated]; rfl
  simp [run, deliver, step, nonempty, (normalize_iff _ _).mpr valid, billed, amount]

/-- Go back from the returned amount to the actual offered book, including its rounding rule. -/
private theorem selected {b : Bill} {c : Choice} {n : Nat}
    (rated : Prices b.usage b.intent.books b.amounts) (idx : b.amounts[c.index]? = some n) :
    Selected c (receipt b c n) := by
  have found := idx
  rw [(prices_iff _ _ _).mp rated, Impl.priceBooks, List.getElem?_map] at found
  obtain ⟨book, lookup, actual⟩ := Option.map_eq_some_iff.mp found
  refine ⟨rfl, idx, ⟨book, lookup, (amount_iff _ _ _).mpr actual.symm⟩, ?_⟩
  cases c with
  | mk i available => cases available <;> simp [receipt, Nat.min_le_left]

/-- Each delivery either preserves the witness or extends it by precisely this operation.
In both cases account for every debit, independently of whether a reply was delivered. -/
private def Advance (s : State) (trace : List Op) (op : Op) (t : Result) : Prop :=
  s.debits ++ t.debits = t.state.debits ∧
  (Trace Prices t.state trace ∨ Trace Prices t.state (trace ++ [op]))

private theorem advance {s : State} {trace : List Op} (h : Trace Prices s trace) (op : Op) :
    Advance s trace op (step Impl.priceBooks s op) := by
  have skip (reply : Reply) : Advance s trace op ⟨s, reply, []⟩ := ⟨List.append_nil _, .inl h⟩
  cases h with
  | fresh =>
    cases op with
    | intent auth p =>
      simp only [step]; split
      next good =>
        obtain ⟨rfl, offered⟩ := good
        exact ⟨rfl, .inr (.pinned offered)⟩
      next => exact skip _
    | _ => exact skip _
  | pinned offered =>
    cases op with
    | dispatch q =>
      simp only [step]; split
      next eq => subst q; exact ⟨rfl, .inr (.sent offered)⟩
      next => exact skip _
    | _ => exact skip _
  | sent offered =>
    cases op with
    | observe e =>
      simp only [step]; split
      next u hu =>
        exact ⟨rfl, .inr (.ready ⟨offered, (normalize_iff _ _).mp hu, (prices_iff _ _ _).mpr rfl⟩)⟩
      next he => exact ⟨rfl, .inr (.review offered ((none_iff _).mp he))⟩
    | _ => exact skip _
  | ready rated =>
    cases op with
    | commit request c =>
      simp only [step]; split
      next eq =>
        subst request
        split
        next n hn => exact ⟨rfl, .inr (.paid rated (selected rated.2.2 hn))⟩
        next => exact skip _
      next => exact skip _
    | _ => exact skip _
  | review | paid => cases op <;> exact skip _

private theorem push {seen : List Op} {log : Log} (h : History Prices seen log) (op : Op) :
    History Prices (seen ++ [op]) (deliver (step Impl.priceBooks) log op) := by
  rcases h with ⟨debits, trace, sub, ok⟩
  obtain ⟨eq, witness⟩ := advance ok op
  refine ⟨?_, ?_⟩
  · simp only [deliver, debits]; exact eq
  · rcases witness with same | more
    · exact ⟨trace, sub.trans (List.sublist_append_left _ _), same⟩
    · exact ⟨_, sub.append_right [op], more⟩

theorem history (ops : List Op) : History Prices ops (run (step Impl.priceBooks) .fresh ops) := by
  suffices ∀ seen log, History Prices seen log →
      History Prices (seen ++ ops) (ops.foldl (deliver (step Impl.priceBooks)) log) from
    this [] (.fresh, []) ⟨rfl, [], List.Sublist.refl _, .fresh⟩
  induction ops with
  | nil => intro seen log h; simpa using h
  | cons op ops ih =>
    intro seen log h
    simpa [List.append_assoc] using ih _ _ (push h op)

theorem debit (ops : List Op) (r : Receipt) (posted : r ∈ (run (step Impl.priceBooks) .fresh ops).2) :
    Justified Impl.priceBooks ops r := by
  obtain ⟨debits, trace, sub, witness⟩ := history ops
  rw [debits] at posted
  generalize (run (step Impl.priceBooks) .fresh ops).1 = s at posted witness
  cases witness <;> simp only [State.debits, List.mem_singleton, List.not_mem_nil] at posted
  case paid rated chosen =>
    subst r
    exact ⟨_, _, sub, rated.2.1, (prices_iff _ _ _).mp rated.2.2, chosen⟩

theorem atMostOne (ops : List Op) : (run (step Impl.priceBooks) .fresh ops).2.length ≤ 1 := by
  rw [(history ops).1]
  cases (run (step Impl.priceBooks) .fresh ops).1 <;> simp [State.debits]

end PriceBooks.Postpaid
