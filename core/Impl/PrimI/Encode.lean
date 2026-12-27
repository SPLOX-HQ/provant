import Impl.MirrorI.Encode
/-
Impl.PrimI.Encode: `Impl.Gem.parts` by a loop: the parts made so far are pushed onto an Array.
Contract: `partsR_eq : @partsR = @parts`.
-/
namespace Impl.Gem
open Spec Spec.Gemini Std

def partsA (co : Co) (k : Nat) (acc : Array GPart) : Bool → List (Nat × Part) → Except Reject (Array GPart)
  | _, [] => pure acc
  | seen, (j, y) :: ys => do
    let a ← partR co k j (!seen && isCall y) y
    partsA co k (acc ++ a.toArray) (seen || isCall y) ys

theorem partsA_eq (co : Co) (k : Nat) : ∀ (l : List (Nat × Part)) (acc : Array GPart) (seen : Bool),
    partsA co k acc seen l = (parts co k seen l).map (fun r => acc ++ r.toArray)
  | [], acc, seen => by simp [partsA, parts, pure, Except.pure, Except.map]
  | (j, y) :: ys, acc, seen => by
    rw [partsA, parts]
    simp only [partR_eq]
    simp only [bind, Except.bind, pure, Except.pure]
    cases part co k j (!seen && isCall y) y with
    | error e => simp [Except.map]
    | ok a =>
      simp only []
      rw [partsA_eq co k ys]
      cases parts co k (seen || isCall y) ys <;> simp [Except.map]

def partsR (co : Co) (k : Nat) (seen : Bool) (l : List (Nat × Part)) : Except Reject (List GPart) :=
  (partsA co k #[] seen l).map Array.toList

theorem partsR_eq : @partsR = @parts := by
  funext co k seen l
  rw [partsR, partsA_eq]
  cases parts co k seen l <;> simp [Except.map]

end Impl.Gem

namespace Impl.ChatF
open Spec Spec.Chat Spec.Json

/-- `userMessages` by a loop: the messages made so far are an Array (the recursion keeps one stack
frame per tool result of a user turn). -/
def userMessagesA (cn : Cn) (x : Ctx) (k : Nat) (acc : Array Json) :
    List (Nat × Part) → List Json → Except Reject (Array Json)
  | [], run => pure (acc ++ (userMessageR run).toArray)
  | (j, y) :: ys, run =>
    match y.common with
    | .toolResult id items _ => do
      let text ← match items.mapM itemTextR with
        | some ts => pure ("\n".intercalate ts)
        | none => unsupported "an image in a tool result" (some (.part k j))
      let name ← match flavor x.p.module, cn k id with
        | .mistral, some n => pure [("name", Json.str n)]
        | .mistral, none => invalid "a tool result that answers no earlier tool call" (some (.part k j))
        | _, _ => pure []
      userMessagesA cn x k (acc ++ (userMessageR run ++ [objOfR ([("role", .str "tool"), ("tool_call_id", .str id)] ++ name
        ++ [("content", .str text)])]).toArray) ys []
    | _ => do
      let c ← userContentR k j y
      userMessagesA cn x k acc ys (c :: run)

theorem userMessagesA_eq (cn : Cn) (x : Ctx) (k : Nat) : ∀ (l : List (Nat × Part)) (acc : Array Json) (run : List Json),
    userMessagesA cn x k acc l run = (userMessages cn x k l run).map (fun r => acc ++ r.toArray)
  | [], acc, run => by
    simp [userMessagesA, userMessages, userMessageR_eq, pure, Except.pure, Except.map]
  | (j, y) :: ys, acc, run => by
    rw [userMessagesA, userMessages]
    simp only [userMessageR_eq, objOfR_eq, userContentR_eq, itemTextR_eq]
    have ih := userMessagesA_eq cn x k ys
    cases y.common <;> simp only [bind, Except.bind, pure, Except.pure] <;>
      (repeat' split) <;> simp_all [Except.map]

def userMessagesR (cn : Cn) (x : Ctx) (k : Nat) (l : List (Nat × Part)) (run : List Json) :
    Except Reject (List Json) :=
  (userMessagesA cn x k #[] l run).map Array.toList

theorem userMessagesR_eq : @userMessagesR = @userMessages := by
  funext cn x k l run
  rw [userMessagesR, userMessagesA_eq]
  cases userMessages cn x k l run <;> simp [Except.map]

end Impl.ChatF
