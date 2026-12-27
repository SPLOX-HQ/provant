import Spec
import Impl.Prim.Json
import Impl.Prim.JsonEq
import Impl.Prim.Lenient
import Impl.Prim.Norm
import Impl.Mirror.Client
/-
Impl.Prim.Client: `Spec.Client.rebuild` (an assistant turn rebuilt from its `"provant"` member) by a
loop. The specification keeps one stack frame per part and measures what is left of the content text
at every text part (`cs.length`, quadratic in the number of parts); here the parts made so far are
pushed onto an Array, the length left is carried, the parts array is read by a loop
(`Items.toListR`), and a tool call's arguments are checked by `argsFitP`: the compact text by
`compactR`, the lenient reading by the machine `Lenient.readJsonR`, and equality on a stack
(`Json.beqI`, `Json.optEqI`); only when the two values differ are their normal forms compared, by
the machine `Json.sameI` (Impl/Prim/Norm.lean).
Contract: `rebuildR_eq : @rebuildR = @rebuild`.
-/
namespace Spec.Client
open Spec.Json

def argsFitP (a : String) (m : Json.Members) : Bool :=
  let c := argsTextR m
  Decidable.decide (a = c) ||
    match Stream.Lenient.readJsonR a with
    | some v => (Json.beqI v (.obj m) || Json.sameI v (.obj m)) || Json.optEqI (Stream.Lenient.readJsonR c) v
    | none => false

theorem beqI_or_same (v w : Json) : (Json.beqI v w || Json.sameI v w) = Json.same v w := by
  rw [Json.sameI_eq]
  rw [Json.beqI_eq]
  by_cases h : v = w
  · subst h; simp [Json.same]
  · simp [h]

theorem optEqI_dec (x : Option Json) (v : Json) : Json.optEqI x v = Decidable.decide (x = some v) := by
  cases h : Json.optEqI x v
  · have : ¬ x = some v := fun e => by rw [(Json.optEqI_iff x v).mpr e] at h; cases h
    simp [this]
  · simp [(Json.optEqI_iff x v).mp h]

theorem argsFitP_eq : @argsFitP = @argsFit := by
  funext a m
  simp only [argsFitP, argsFit, argsTextR_eq, Stream.Lenient.readJsonR_eq]
  cases Stream.Lenient.readJson a with
  | none => rfl
  | some v => simp only [beqI_or_same, optEqI_dec]

/-- A part's seal, read. -/
def sealOf (e : Json) : Option (Option Sealed) :=
  match e.field? "seal" with
  | none => some none
  | some j => (readSeal j).map some

/-- `getArr` with the items read by a loop. -/
def arrOf (e : Json) (k : String) : Option (List Json) :=
  match e.field? k with
  | some (.arr is) => some is.toListR
  | _ => none

theorem arrOf_eq (e : Json) (k : String) : arrOf e k = e.getArr k := by
  unfold arrOf Json.getArr
  cases e.field? k with
  | none => rfl
  | some v => cases v <;> simp [Json.items?, Json.Items.toListR_eq]

def rebuildA (acc : Array Part) (len : Nat) : List Json → List Char → List (String × String × String) → Option (List Part)
  | [], [], [] => some acc.toList
  | [], _ :: _, _ => none
  | [], [], _ :: _ => none
  | e :: es, cs, tcs =>
    match sealOf e with
    | none => none
    | some sealed =>
    let cb := e.getBool "cache_breakpoint" = some true
    let mk := fun (c : Common) => (⟨c, sealed, cb⟩ : Part)
    match e.getStr "type" with
    | some "text" =>
      match e.getNat "length" with
      | none => none
      | some n =>
        if n ≤ len then rebuildA (acc.push (mk (.text (String.ofList (cs.take n))))) (len - n) es (cs.drop n) tcs
        else none
    | some "tool_call" =>
      match tcs, e.getObj "arguments" with
      | (id, n, a) :: rest, some m =>
        if argsFitP a m then rebuildA (acc.push (mk (.toolCall id n m))) len es cs rest else none
      | _, _ => none
    | some "reasoning" =>
      match e.getStr "text" with
      | none => none
      | some t => rebuildA (acc.push (mk (.reasoning t))) len es cs tcs
    | some "artifact" => rebuildA (acc.push (mk .artifact)) len es cs tcs
    | some "tool_result" =>
      match (arrOf e "content").bind (·.mapM readItem), e.getStr "tool_call_id", e.getBool "is_error" with
      | some items, some id, some ie => rebuildA (acc.push (mk (.toolResult id items ie))) len es cs tcs
      | _, _, _ => none
    | some "image" =>
      match (e.field? "media").bind readMedia with
      | none => none
      | some md => rebuildA (acc.push (mk (.image md))) len es cs tcs
    | some "file" =>
      match (e.field? "media").bind readMedia, readOptStr (e.field? "name") with
      | some md, some nm => rebuildA (acc.push (mk (.file md nm))) len es cs tcs
      | _, _ => none
    | _ => none

theorem rebuildA_eq : ∀ (es : List Json) (acc : Array Part) (cs : List Char) (tcs : List (String × String × String)),
    rebuildA acc cs.length es cs tcs = (rebuild es cs tcs).map (acc.toList ++ ·)
  | [], acc, [], [] => by simp [rebuildA, rebuild]
  | [], acc, _ :: _, _ => by simp [rebuildA, rebuild]
  | [], acc, [], _ :: _ => by simp [rebuildA, rebuild]
  | e :: es, acc, cs, tcs => by
    rw [rebuildA, rebuild]
    unfold sealOf
    rcases hf : e.field? "seal" with _ | j
    · simp only [bind, Option.bind]
      generalize e.getStr "type" = ty
      split
      · -- text
        cases e.getNat "length" with
        | none => rfl
        | some n =>
          simp only []
          by_cases hn : n ≤ cs.length
          · simp only [hn, ite_true]
            rw [show cs.length - n = (cs.drop n).length by simp, rebuildA_eq es]
            cases rebuild es (cs.drop n) tcs <;> simp [strOf_eq]
          · simp [hn]
      · -- tool_call
        generalize e.getObj "arguments" = om
        rcases tcs with _ | ⟨⟨id, n, a⟩, rest⟩ <;> rcases om with _ | m
        · rfl
        · rfl
        · rfl
        · simp only []
          by_cases hf : argsFit a m = true
          · simp only [argsFitP_eq, hf, ite_true]
            rw [rebuildA_eq es]
            cases rebuild es cs rest <;> simp
          · simp [argsFitP_eq, hf]
      · -- reasoning
        cases e.getStr "text" with
        | none => rfl
        | some t =>
          simp only []
          rw [rebuildA_eq es]
          cases rebuild es cs tcs <;> simp
      · -- artifact
        rw [rebuildA_eq es]
        cases rebuild es cs tcs <;> simp
      · -- tool_result
        rw [arrOf_eq]
        cases e.getArr "content" with
        | none => rfl
        | some arr =>
          simp only []
          cases arr.mapM readItem with
          | none => rfl
          | some items =>
            simp only []
            cases e.getStr "tool_call_id" with
            | none => rfl
            | some id =>
              cases e.getBool "is_error" with
              | none => rfl
              | some ie =>
                simp only []
                rw [rebuildA_eq es]
                cases rebuild es cs tcs <;> simp
      · -- image
        simp only []
        cases e.field? "media" with
        | none => rfl
        | some mj =>
          simp only []
          cases readMedia mj with
          | none => rfl
          | some md =>
            simp only []
            rw [rebuildA_eq es]
            cases rebuild es cs tcs <;> simp
      · -- file
        simp only []
        cases e.field? "media" with
        | none => rfl
        | some mj =>
          simp only []
          cases readMedia mj with
          | none => rfl
          | some md =>
            simp only []
            cases readOptStr (e.field? "name") with
            | none => rfl
            | some nm =>
              simp only []
              rw [rebuildA_eq es]
              cases rebuild es cs tcs <;> simp
      · split <;> simp_all
    · rcases hr : readSeal j with _ | sl
      · simp [bind, Option.bind, Option.map, hf, hr]
      · simp only [bind, Option.bind, Option.map, hf, hr]
        generalize e.getStr "type" = ty
        split
        · -- text
          cases e.getNat "length" with
          | none => rfl
          | some n =>
            simp only []
            by_cases hn : n ≤ cs.length
            · simp only [hn, ite_true]
              rw [show cs.length - n = (cs.drop n).length by simp, rebuildA_eq es]
              cases rebuild es (cs.drop n) tcs <;> simp [strOf_eq]
            · simp [hn]
        · -- tool_call
          generalize e.getObj "arguments" = om
          rcases tcs with _ | ⟨⟨id, n, a⟩, rest⟩ <;> rcases om with _ | m
          · rfl
          · rfl
          · rfl
          · simp only []
            by_cases hf : argsFit a m = true
            · simp only [argsFitP_eq, hf, ite_true]
              rw [rebuildA_eq es]
              cases rebuild es cs rest <;> simp
            · simp [argsFitP_eq, hf]
        · -- reasoning
          cases e.getStr "text" with
          | none => rfl
          | some t =>
            simp only []
            rw [rebuildA_eq es]
            cases rebuild es cs tcs <;> simp
        · -- artifact
          rw [rebuildA_eq es]
          cases rebuild es cs tcs <;> simp
        · -- tool_result
          rw [arrOf_eq]
          cases e.getArr "content" with
          | none => rfl
          | some arr =>
            simp only []
            cases arr.mapM readItem with
            | none => rfl
            | some items =>
              simp only []
              cases e.getStr "tool_call_id" with
              | none => rfl
              | some id =>
                cases e.getBool "is_error" with
                | none => rfl
                | some ie =>
                  simp only []
                  rw [rebuildA_eq es]
                  cases rebuild es cs tcs <;> simp
        · -- image
          simp only []
          cases e.field? "media" with
          | none => rfl
          | some mj =>
            simp only []
            cases readMedia mj with
            | none => rfl
            | some md =>
              simp only []
              rw [rebuildA_eq es]
              cases rebuild es cs tcs <;> simp
        · -- file
          simp only []
          cases e.field? "media" with
          | none => rfl
          | some mj =>
            simp only []
            cases readMedia mj with
            | none => rfl
            | some md =>
              simp only []
              cases readOptStr (e.field? "name") with
              | none => rfl
              | some nm =>
                simp only []
                rw [rebuildA_eq es]
                cases rebuild es cs tcs <;> simp
        · split <;> simp_all

def rebuildR (es : List Json) (cs : List Char) (tcs : List (String × String × String)) : Option (List Part) :=
  rebuildA #[] cs.length es cs tcs

theorem rebuildR_eq : @rebuildR = @rebuild := by
  funext es cs tcs
  rw [rebuildR, rebuildA_eq]
  cases rebuild es cs tcs <;> simp

end Spec.Client
