import Impl.Mirror.Interactions
/-
Impl.Prim.Interactions: `Spec.Interactions.userSteps` by loops: the results made so far are pushed
onto an Array. Contract: `fR_eq : @fR = @f` for each.
-/
namespace Spec.Interactions
open Json

def userStepsA (x : Ctx) (k : Nat) (acc : Array Json) : List (Nat × Part) → List Json → Except Reject (Array Json)
  | [], run => pure (acc ++ (userInputR run).toArray)
  | (j, y) :: ys, run =>
    match y.common with
    | .toolResult id items e => do
      if e then unsupported "a tool result marked as an error" (some (.part k j))
      let name ← match callName x.turns k id with
        | some n => pure n
        | none => invalid "a tool result that answers no earlier tool call" (some (.part k j))
      userStepsA x k (acc ++ (userInputR run ++ [objOfR [("type", .str "function_result"), ("call_id", .str id),
        ("name", .str name), ("result", arrOfR (items.map resultItemR))]]).toArray) ys []
    | _ => do
      let i ← contentR k j y
      userStepsA x k acc ys (i :: run)

theorem userStepsA_eq (x : Ctx) (k : Nat) : ∀ (l : List (Nat × Part)) (acc : Array Json) (run : List Json),
    userStepsA x k acc l run = (userSteps x k l run).map (fun r => acc ++ r.toArray)
  | [], acc, run => by
    simp [userStepsA, userSteps, userInputR_eq, pure, Except.pure, Except.map]
  | (j, y) :: ys, acc, run => by
    rw [userStepsA, userSteps]
    simp only [userInputR_eq, objOfR_eq, arrOfR_eq, resultItemR_eq, contentR_eq]
    have ih := userStepsA_eq x k ys
    cases y.common <;> simp only [bind, Except.bind, pure, Except.pure] <;>
      (repeat' split) <;> simp_all [Except.map, unsupported, invalid]

def userStepsR (x : Ctx) (k : Nat) (l : List (Nat × Part)) (run : List Json) : Except Reject (List Json) :=
  (userStepsA x k #[] l run).map Array.toList

theorem userStepsR_eq : @userStepsR = @userSteps := by
  funext x k l run
  rw [userStepsR, userStepsA_eq]
  cases userSteps x k l run <;> simp [Except.map]

end Spec.Interactions
