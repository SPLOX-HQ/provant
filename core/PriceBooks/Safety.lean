import PriceBooks.Calculation
import PriceBooks.Settlement
/- The abstract transitions, instantiated with the executable price_books calculation. -/
namespace PriceBooks.Settlement
open Spec.PriceBooks

private theorem frozen (p : Calculator) (s : State) (ops : List Op)
    (stop : ∀ op, step p s op = (s, [])) : run (step p) s ops = (s, []) := by
  induction ops with
  | nil => rfl
  | cons x xs ih => simp [run, stop x, ih]

theorem paid_final (p : Calculator) (h : Hold) (c : Bill) (ops : List Op) :
    run (step p) (.paid h c) ops = (.paid h c, []) :=
  frozen p _ ops (by intro op; cases op <;> rfl)

theorem released_final (p : Calculator) (h : Option Hold) (ops : List Op) :
    run (step p) (.released h) ops = (.released h, []) :=
  frozen p _ ops (by intro op; cases op <;> rfl)

theorem review_final (p : Calculator) (h : Hold) (ops : List Op) :
    run (step p) (.review h) ops = (.review h, []) :=
  frozen p _ ops (by intro op; cases op <;> rfl)

/-- Even intervening reserve attempts with new prices cannot replace a live hold. A successful
commit ends the sequence of effects for this id, regardless of the remaining operations. -/
theorem after_hold (h : Hold) (ops : List Op) :
    AfterHold h (run (step Impl.priceBooks) (.held h) ops) := by
  induction ops with
  | nil => exact ⟨rfl, .inl rfl⟩
  | cons op ops ih =>
    cases op with
    | reserve => exact ih
    | review => simp [run, step, review_final, AfterHold, State.pin]
    | release => simp [run, step, released_final, AfterHold, State.pin]
    | commit c =>
      by_cases good : c.version = h.offer.version ∧ c.selected = h.offer.selected ∧
          c.amounts = Impl.priceBooks c.usage h.offer.books
      · cases atIndex : c.amounts[c.selected]? with
        | none => simp only [run, step, ite_eq_left good, atIndex]; exact ih
        | some n =>
          by_cases within : n ≤ h.cap
          · simp only [run, step, ite_eq_left good, atIndex, ite_eq_left within, paid_final, List.append_nil]
            exact ⟨rfl, .inr ⟨c, n, rfl, good.1, good.2.1, (prices_iff _ _ _).mpr good.2.2,
              atIndex, within⟩⟩
          · simp only [run, step, ite_eq_left good, atIndex, ite_eq_right within, review_final]
            exact ⟨rfl, .inl rfl⟩
      · simpa [run, step, good] using ih

private theorem prepend {ops : List Op} {r : Result} (safe : Safe ops r) (op : Op) :
    Safe (op :: ops) r := by
  rcases safe with unheld | ⟨h, available, rest, mem, valid, effects, tail⟩
  · exact .inl unheld
  · exact .inr ⟨h, available, rest, List.mem_cons_of_mem _ mem, valid, effects, tail⟩

/-- The entire effect history has one of three shapes: none, hold, hold then one exact debit.
The cap is the selected quote, and cannot exceed spendable funds at reservation. -/
theorem safe (ops : List Op) : Safe ops (run (step Impl.priceBooks) .fresh ops) := by
  induction ops with
  | nil => exact .inl ⟨.inl rfl, rfl⟩
  | cons op ops ih =>
    have skip := prepend ih op
    cases op with
    | commit | review => exact skip
    | release =>
      simp only [run, step, released_final]
      exact .inl ⟨.inr rfl, rfl⟩
    | reserve o available =>
      cases quote : (Impl.priceBooks o.upper o.books)[o.selected]? with
      | none => simpa [run, step, quote] using skip
      | some cap =>
        by_cases funds : cap ≤ available
        · simp only [run, step, quote, ite_eq_left funds]
          rw [Impl.priceBooks, List.getElem?_map] at quote
          obtain ⟨b, selected, hcap⟩ := Option.map_eq_some_iff.mp quote
          have valid : Reserved ⟨o, cap⟩ available :=
            ⟨funds, b, selected, (amount_iff _ _ _).mpr hcap.symm⟩
          exact .inr ⟨⟨o, cap⟩, available, _, List.mem_cons_self, valid, rfl, after_hold _ _⟩
        · simpa [run, step, quote, funds] using skip

theorem fulfills : Fulfills Impl.priceBooks (step Impl.priceBooks) := by
  intro o available u b cap n selected quote actual funds
  rw [amount_iff] at quote actual
  subst cap n
  refine ⟨?_, quote_bound u o.upper b, ?_⟩
  · simp [step, Impl.priceBooks, selected, funds]
  · simp [step, Impl.priceBooks, selected]

theorem pinned : Pinned (step Impl.priceBooks) := by
  rintro h available ops ⟨funds, b, selected, quote⟩
  have first := (fulfills h.offer available h.offer.upper b h.cap h.cap selected quote quote funds).1
  simp only [run, first]
  exact ⟨_, rfl, after_hold h ops⟩

theorem tombstone (ops : List Op) :
    run (step Impl.priceBooks) .fresh (.release :: ops) = (.released none, []) := by
  simp [run, step, released_final]

end PriceBooks.Settlement
