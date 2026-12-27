import Impl.Mirror.Responses
/-
Impl.Prim.Responses: `Spec.Responses.userItems` by loops: the results made so far are pushed onto an
Array. Contract: `fR_eq : @fR = @f` for each.
-/
namespace Spec.Responses
open Json

def userItemsA (k : Nat) (acc : Array Json) : List (Nat × Part) → List Json → Except Reject (Array Json)
  | [], [] => pure acc
  | [], run => pure (acc.push (messageR "user" run.reverse))
  | (j, x) :: xs, run =>
    match x.common with
    | .toolResult id items _ =>
      userItemsA k (acc ++ ((if run.isEmpty then [] else [messageR "user" run.reverse])
        ++ [objOfR [("type", .str "function_call_output"), ("call_id", .str id), ("output", outputR items)]]).toArray) xs []
    | _ => do
      let i ← inputR k j x
      userItemsA k acc xs (i :: run)

theorem userItemsA_eq (k : Nat) : ∀ (l : List (Nat × Part)) (acc : Array Json) (run : List Json),
    userItemsA k acc l run = (userItems k l run).map (fun r => acc ++ r.toArray)
  | [], acc, [] => by simp [userItemsA, userItems, pure, Except.pure, Except.map]
  | [], acc, r :: run => by simp [userItemsA, userItems, messageR_eq, pure, Except.pure, Except.map]
  | (j, x) :: xs, acc, run => by
    rw [userItemsA, userItems]
    simp only [messageR_eq, objOfR_eq, outputR_eq, inputR_eq]
    have ih := userItemsA_eq k xs
    cases x.common <;> simp only [bind, Except.bind, pure, Except.pure] <;>
      (repeat' split) <;> simp_all [Except.map, unsupported, invalid]

def userItemsR (k : Nat) (l : List (Nat × Part)) (run : List Json) : Except Reject (List Json) :=
  (userItemsA k #[] l run).map Array.toList

theorem userItemsR_eq : @userItemsR = @userItems := by
  funext k l run
  rw [userItemsR, userItemsA_eq]
  cases userItems k l run <;> simp [Except.map]

end Spec.Responses
