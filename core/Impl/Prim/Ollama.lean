import Impl.Mirror.Ollama
/-
Impl.Prim.Ollama: `Spec.Ollama.userMessages` by loops: the results made so far are pushed onto an
Array. Contract: `fR_eq : @fR = @f` for each.
-/
namespace Spec.Ollama
open Json

def userMessagesA (x : Ctx) (k : Nat) (acc : Array Json) : List (Nat × Part) → List String → List String →
    Except Reject (Array Json)
  | [], ts, is => pure (acc ++ (userRunR ts is).toArray)
  | (j, y) :: ys, ts, is =>
    match y.common with
    | .toolResult id items _ => do
      let text ← match items.mapM itemTextR with
        | some t => pure ("\n".intercalate t)
        | none => unsupported "an image in a tool result" (some (.part k j))
      let name ← match callName x.turns k id with
        | some n => pure n
        | none => invalid "a tool result that answers no earlier tool call" (some (.part k j))
      userMessagesA x k (acc ++ (userRunR ts is ++ [objOfR [("role", .str "tool"), ("content", .str text),
        ("tool_name", .str name)]]).toArray) ys [] []
    | .text s => userMessagesA x k acc ys (s :: ts) is
    | .image (.inline _ d) => userMessagesA x k acc ys ts (d :: is)
    | .image (.url ..) => unsupported "an image by URL" (some (.part k j))
    | .file .. => unsupported "a file" (some (.part k j))
    | _ => invalid "a part a user message cannot hold" (some (.part k j))

theorem userMessagesA_eq (x : Ctx) (k : Nat) : ∀ (l : List (Nat × Part)) (acc : Array Json) (ts is : List String),
    userMessagesA x k acc l ts is = (userMessages x k l ts is).map (fun r => acc ++ r.toArray)
  | [], acc, ts, is => by
    rw [userMessagesA, userMessages, userRunR_eq]; simp [pure, Except.pure, Except.map]
  | (j, y) :: ys, acc, ts, is => by
    rw [userMessagesA, userMessages]
    simp only [objOfR_eq, itemTextR_eq, userRunR_eq]
    have ih := userMessagesA_eq x k ys
    cases y.common <;> simp only [bind, Except.bind, pure, Except.pure] <;>
      (repeat' split) <;> simp_all [Except.map, unsupported, invalid]

def userMessagesR (x : Ctx) (k : Nat) (l : List (Nat × Part)) (ts is : List String) : Except Reject (List Json) :=
  (userMessagesA x k #[] l ts is).map Array.toList

theorem userMessagesR_eq : @userMessagesR = @userMessages := by
  funext x k l ts is
  rw [userMessagesR, userMessagesA_eq]
  cases userMessages x k l ts is <;> simp [Except.map]

end Spec.Ollama
