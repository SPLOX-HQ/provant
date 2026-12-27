import Impl.Mirror.Chat
/-
Impl.Prim.Chat: `Spec.Chat.userMessages`, `collect` and `splitOn` by loops: the results made so far
are pushed onto an Array. Contract: `fR_eq : @fR = @f` for each.
-/
namespace Spec.Chat
open Json

/-- `userMessages` by a loop: the messages made so far are an Array. -/
def userMessagesA (x : Ctx) (k : Nat) (acc : Array Json) : List (Nat × Part) → List Json → Except Reject (Array Json)
  | [], run => pure (acc ++ (userMessageR run).toArray)
  | (j, y) :: ys, run =>
    match y.common with
    | .toolResult id items _ => do
      let text ← match items.mapM itemTextR with
        | some ts => pure ("\n".intercalate ts)
        | none => unsupported "an image in a tool result" (some (.part k j))
      let name ← match flavor x.p.module, callName x.turns k id with
        | .mistral, some n => pure [("name", Json.str n)]
        | .mistral, none => invalid "a tool result that answers no earlier tool call" (some (.part k j))
        | _, _ => pure []
      userMessagesA x k (acc ++ (userMessageR run ++ [objOfR ([("role", .str "tool"), ("tool_call_id", .str id)] ++ name
        ++ [("content", .str text)])]).toArray) ys []
    | _ => do
      let c ← userContentR k j y
      userMessagesA x k acc ys (c :: run)

theorem userMessagesA_eq (x : Ctx) (k : Nat) : ∀ (l : List (Nat × Part)) (acc : Array Json) (run : List Json),
    userMessagesA x k acc l run = (userMessages x k l run).map (fun r => acc ++ r.toArray)
  | [], acc, run => by
    simp [userMessagesA, userMessages, userMessageR_eq, pure, Except.pure, Except.map]
  | (j, y) :: ys, acc, run => by
    rw [userMessagesA, userMessages]
    simp only [userMessageR_eq, objOfR_eq, userContentR_eq, itemTextR_eq]
    have ih := userMessagesA_eq x k ys
    cases y.common <;> simp only [bind, Except.bind, pure, Except.pure] <;>
      (repeat' split) <;> simp_all [Except.map]

def userMessagesR (x : Ctx) (k : Nat) (l : List (Nat × Part)) (run : List Json) : Except Reject (List Json) :=
  (userMessagesA x k #[] l run).map Array.toList

theorem userMessagesR_eq : @userMessagesR = @userMessages := by
  funext x k l run
  rw [userMessagesR, userMessagesA_eq]
  cases userMessages x k l run <;> simp [Except.map]

/-- `collect` by a loop from the left: the text is appended to, the calls and own reasoning are
prepended and turned around at the end, and an error is kept until the end, where the last one is
the answer (the rightmost failing part, as in `collect`). -/
def collectF (x : Ctx) (k : Nat) (err : Option Reject) (text : String) (calls : List Json)
    (own' : List (String × String)) : List (Nat × Part) → Except Reject Assistant
  | [] =>
    match err with
    | some e => .error e
    | none => .ok ⟨text, calls.reverse, own'.reverse⟩
  | (j, y) :: ys =>
    match y.common, own y with
    | .text s, _ => collectF x k err (text ++ s) calls own' ys
    | .toolCall id n a, _ => collectF x k err text (callJsonR id n a :: calls) own' ys
    | .reasoning s, some g => collectF x k err text calls ((s, g) :: own') ys
    | .reasoning s, none => collectF x k err text calls ((s, "") :: own') ys
    | .artifact, _ => collectF x k err text calls own' ys
    | _, _ =>
      match (unsupported "an attachment or tool result in an assistant turn" (some (.part k j)) : Except Reject Unit) with
      | .error e => collectF x k (some e) text calls own' ys
      | .ok _ => collectF x k err text calls own' ys

theorem collectF_eq (x : Ctx) (k : Nat) : ∀ (l : List (Nat × Part)) (err : Option Reject) (text : String)
    (calls : List Json) (own' : List (String × String)),
    collectF x k err text calls own' l =
      match collect x k l with
      | .error e => .error e
      | .ok r =>
        match err with
        | some e => .error e
        | none => .ok ⟨text ++ r.text, calls.reverse ++ r.calls, own'.reverse ++ r.own⟩
  | [], err, text, calls, own' => by
    cases err <;> simp [collectF, collect, pure, Except.pure]
  | (j, y) :: ys, err, text, calls, own' => by
    rw [collectF]
    simp only [callJsonR_eq]
    rw [collect]
    have ih := collectF_eq x k ys
    simp only [bind, Except.bind, pure, Except.pure]
    cases hc : collect x k ys <;> cases y.common <;> cases own y <;>
      simp_all [unsupported, String.append_assoc]

def collectR (x : Ctx) (k : Nat) (l : List (Nat × Part)) : Except Reject Assistant :=
  collectF x k none "" [] [] l

theorem collectR_eq : @collectR = @collect := by
  funext x k l
  rw [collectR, collectF_eq]
  cases collect x k l <;> simp

/-- `splitOn` by a loop: the characters before the pattern are pushed onto an Array. -/
def splitOnA (pat : List Char) (pre : Array Char) : List Char → Option (List Char × List Char)
  | [] => if pat = [] then some (pre.toList, []) else none
  | c :: cs =>
    if pat.isPrefixOf (c :: cs) then some (pre.toList, (c :: cs).drop pat.length)
    else splitOnA pat (pre.push c) cs

theorem splitOnA_eq (pat : List Char) : ∀ (l : List Char) (pre : Array Char),
    splitOnA pat pre l = (splitOn pat l).map fun (a, b) => (pre.toList ++ a, b)
  | [], pre => by simp only [splitOnA, splitOn]; split <;> simp
  | c :: cs, pre => by
    rw [splitOnA, splitOn]
    split
    · simp
    · rw [splitOnA_eq pat cs]
      cases splitOn pat cs <;> simp

def splitOnR (pat : List Char) (l : List Char) : Option (List Char × List Char) := splitOnA pat #[] l

theorem splitOnR_eq : @splitOnR = @splitOn := by
  funext pat l
  rw [splitOnR, splitOnA_eq]
  cases splitOn pat l <;> simp

end Spec.Chat
