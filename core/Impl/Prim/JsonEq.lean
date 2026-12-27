import Spec
/-
Impl.Prim.JsonEq: equality of JSON values without a recursion that grows with their depth. The
derived `DecidableEq Json` descends into an array or an object with a call that is not a tail call,
one stack frame per level. `Json.beqI` compares on an explicit list of pairs still to compare
(`EqT`): every call is a tail call.
Contract: `Json.beqI_eq : Json.beqI a b = Decidable.decide (a = b)`.
-/
namespace Spec.Json

/-- A pair still to compare. -/
inductive EqT where
  | j (a b : Json)
  | is (a b : Json.Items)
  | ms (a b : Json.Members)

def EqT.holds : EqT → Prop
  | .j a b => a = b
  | .is a b => a = b
  | .ms a b => a = b

noncomputable def EqT.size : EqT → Nat
  | .j a b => sizeOf a + sizeOf b
  | .is a b => sizeOf a + sizeOf b
  | .ms a b => sizeOf a + sizeOf b

noncomputable def EqT.sizes : List EqT → Nat
  | [] => 0
  | t :: ts => t.size + EqT.sizes ts

/-- The pairs of `stk` are all equal. -/
def eqRun : List EqT → Bool
  | [] => true
  | .j .null .null :: ts => eqRun ts
  | .j (.bool x) (.bool y) :: ts => x == y && eqRun ts
  | .j (.num m e) (.num m' e') :: ts => (m == m' && e == e') && eqRun ts
  | .j (.str s) (.str s') :: ts => s == s' && eqRun ts
  | .j (.numLit s) (.numLit s') :: ts => s == s' && eqRun ts
  | .j (.arr x) (.arr y) :: ts => eqRun (.is x y :: ts)
  | .j (.obj x) (.obj y) :: ts => eqRun (.ms x y :: ts)
  | .j _ _ :: _ => false
  | .is .nil .nil :: ts => eqRun ts
  | .is (.cons h t) (.cons h' t') :: ts => eqRun (.j h h' :: .is t t' :: ts)
  | .is _ _ :: _ => false
  | .ms .nil .nil :: ts => eqRun ts
  | .ms (.cons k v t) (.cons k' v' t') :: ts => k == k' && eqRun (.j v v' :: .ms t t' :: ts)
  | .ms _ _ :: _ => false
termination_by stk => EqT.sizes stk
decreasing_by
  all_goals simp only [EqT.sizes, EqT.size, Json.arr.sizeOf_spec, Json.obj.sizeOf_spec,
    Json.Items.cons.sizeOf_spec, Json.Members.cons.sizeOf_spec, Json.null.sizeOf_spec,
    Json.bool.sizeOf_spec, Json.num.sizeOf_spec, Json.str.sizeOf_spec, Json.numLit.sizeOf_spec,
    Json.Items.nil.sizeOf_spec, Json.Members.nil.sizeOf_spec]
  all_goals omega

def AllHold (stk : List EqT) : Prop := ∀ t ∈ stk, t.holds

theorem allHold_cons (t : EqT) (ts : List EqT) : AllHold (t :: ts) ↔ t.holds ∧ AllHold ts := by
  simp [AllHold]

theorem eqRun_iff (stk : List EqT) : eqRun stk = true ↔ AllHold stk := by
  fun_induction eqRun stk <;> simp_all [EqT.holds, AllHold, and_assoc]
  case case9 a b ts _ _ _ _ _ _ _ =>
    intro h; subst h
    cases a with
    | bool x => cases x <;> simp_all
    | num m e => simp_all; rename_i hx; exact absurd rfl (hx _ _ _ _ rfl rfl rfl)
    | _ => simp_all
  case case12 a b ts _ _ =>
    intro h; subst h
    cases a with
    | nil => simp_all
    | cons => simp_all; rename_i hx; exact absurd rfl (hx _ _ _ _ rfl rfl rfl)
  case case15 a b ts _ _ =>
    intro h; subst h
    cases a with
    | nil => simp_all
    | cons => simp_all; rename_i hx; exact absurd rfl (hx _ _ _ _ _ _ rfl rfl rfl rfl rfl)

theorem beqI_aux (a b : Json) : eqRun [.j a b] = Decidable.decide (a = b) := by
  by_cases h : a = b
  · simp only [h, decide_true]
    exact (eqRun_iff _).mpr (by simp [AllHold, EqT.holds])
  · simp only [h, decide_false]
    cases hr : eqRun [.j a b] with
    | false => rfl
    | true => exact absurd ((eqRun_iff _).mp hr (.j a b) (by simp)) h

/-- `Decidable.decide (a = b)`, without a recursion that grows with the depth of `a` and `b`. -/
def beqI (a b : Json) : Bool := eqRun [.j a b]

theorem beqI_eq (a b : Json) : beqI a b = Decidable.decide (a = b) := beqI_aux a b

/-- `Decidable.decide (x = some y)` with `beqI`. -/
def optEqI (x : Option Json) (y : Json) : Bool :=
  match x with
  | some v => beqI v y
  | none => false

theorem optEqI_iff (x : Option Json) (y : Json) : optEqI x y = true ↔ x = some y := by
  cases x with
  | none => simp [optEqI]
  | some v => simp [optEqI, beqI_eq]

end Spec.Json
