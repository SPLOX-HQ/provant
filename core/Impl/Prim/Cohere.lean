import Impl.Mirror.Cohere
/-
Impl.Prim.Cohere: `Spec.Cohere.userMessages` by loops: the results made so far are pushed onto an
Array. Contract: `fR_eq : @fR = @f` for each.
-/
namespace Spec.Cohere
open Json

def userMessagesA (k : Nat) (acc : Array Json) : List (Nat × Part) → List Json → Except Reject (Array Json)
  | [], run => pure (acc ++ (userMessageR run).toArray)
  | (j, y) :: ys, run =>
    match y.common with
    | .toolResult id items _ => do
      let docs ← items.mapM fun i => match itemTextR i with
        | some t => pure (objOfR [("type", .str "document"), ("document", objOfR [("data", .str t)])])
        | none => unsupported "an image in a tool result" (some (.part k j))
      userMessagesA k (acc ++ (userMessageR run ++ [objOfR [("role", .str "tool"), ("tool_call_id", .str id),
        ("content", arrOfR docs)]]).toArray) ys []
    | _ => do
      let c ← userContentR k j y
      userMessagesA k acc ys (c :: run)

theorem userMessagesA_eq (k : Nat) : ∀ (l : List (Nat × Part)) (acc : Array Json) (run : List Json),
    userMessagesA k acc l run = (userMessages k l run).map (fun r => acc ++ r.toArray)
  | [], acc, run => by
    simp [userMessagesA, userMessages, userMessageR_eq, pure, Except.pure, Except.map]
  | (j, y) :: ys, acc, run => by
    rw [userMessagesA, userMessages]
    simp only [userMessageR_eq, objOfR_eq, arrOfR_eq, userContentR_eq, itemTextR_eq]
    have ih := userMessagesA_eq k ys
    cases hc : y.common <;> simp only [bind, Except.bind, pure, Except.pure]
    case toolResult id items e =>
      generalize (List.mapM (m := Except Reject) _ items : Except Reject (List Json)) = mm
      cases mm with
      | error e => simp [Except.map]
      | ok docs =>
        simp only []
        rw [ih]
        cases userMessages k ys [] <;> simp [Except.map]
    all_goals (repeat' split) <;> simp_all [Except.map, unsupported, invalid]

def userMessagesR (k : Nat) (l : List (Nat × Part)) (run : List Json) : Except Reject (List Json) :=
  (userMessagesA k #[] l run).map Array.toList

theorem userMessagesR_eq : @userMessagesR = @userMessages := by
  funext k l run
  rw [userMessagesR, userMessagesA_eq]
  cases userMessages k l run <;> simp [Except.map]

end Spec.Cohere
