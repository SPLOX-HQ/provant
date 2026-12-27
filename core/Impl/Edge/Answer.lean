import Impl.Edge.Stream
/-
Impl.Edge.Answer: a provider's whole answer, from the status and the text the host received, and the
answer of a route that failed.
-/
namespace Impl.Edge
open Spec Spec.Edge

/-- A status and a JSON body. -/
abbrev Reply := Nat × Json

/-- What becomes of a whole answer. -/
inductive Whole where
  | lost (f : Failure)
  | shown (status : Nat) (text : List Piece) (saved : Option Saved)

/-- How the core turns the provider's answer into the client's: `chat`, the answer of a chat request;
`responses`, that answer as a Responses client reads it (none: a chat client). -/
structure Translate where
  chat : Json → Reply
  responses : Option (Reply → Reply)

/-- The message of a chat answer. -/
def messageOf (reply : Json) : Option Members := do
  let ms ← members reply
  let c ← ((get "choices" ms).map items).bind List.head?
  within "message" (← members c)

/-- The first visible item stays first for a client that keeps no state: the gateway's own reasoning
item goes behind the others, as in a stream. -/
def visibleFirst (reply : Json) : Json :=
  match members reply with
  | none => reply
  | some ms => match (get "output" ms).map items with
    | some (first :: rest) =>
      let own := match members first with
        | some i => getStr "type" i = "reasoning" && (getStr "encrypted_content" i).startsWith blockHead
        | none => false
      if own && !rest.isEmpty then object (onMember "output" (fun _ => array (rest ++ [first])) ms) else reply
    | _ => reply

/-- An answer that is passed on with the gateway's block of it at its end. An answer the core cannot
read as a chat answer stays as it is. -/
def appended (c : Call) (t : Translate) (answer : Json) (ms : Members) : Json :=
  match (messageOf (t.chat answer).2).bind (within "provant") with
  | none => answer
  | some b =>
    let item := Stream.blockItem c.request (Impl.Json.run blockHead [.val (object b)])
    object ((ms.filter (·.1 ≠ "output")) ++ [("output", array (((get "output" ms).map items).getD [] ++ [item]))])

/-- A whole answer (`answered`, `body`) for the client. `passes`: it goes on as the provider wrote
it; `keeps`: with the gateway's block at its end; `keep`: the conversation is kept. -/
def whole (c : Call) (read : String → Option Json) (t : Translate) (passes keeps : Bool) (keep : Option Keep)
    (answered : Nat) (body : String) : Whole :=
  let lost := fun f => Whole.lost (attempt c read answered f)
  let give := fun (status : Nat) (text : String) (saved : Option Saved) => match answer c read text with
    | some ps => Whole.shown status ps saved
    | none => lost .malformed
  if answered ≠ 200 then lost (.status body)
  else match read body with
  | none => lost .malformed
  | some j =>
    if passes then match members j with
      | none => lost .malformed
      | some ms => match answerError ms with
        | some e => lost (.inside e)
        | none => give 200 (if keeps then Impl.Json.run "" [.val (appended c t j ms)] else body) none
    else
      let (status, reply) := t.chat j
      let error := ((members reply).bind (within "error")).getD []
      let origin := getStr "origin" ((within "provant" error).getD [])
      if 400 ≤ status ∧ (origin = "provider" ∨ 500 ≤ status) then lost (.core error)
      else match (match keep with
          | none => some (reply, none)
          | some k => if status = 200 then kept k reply else none) with
        | none => lost .malformed
        | some (reply, saved) => match t.responses with
          | none => give status (Impl.Json.run "" [.val reply]) saved
          | some f =>
            let (status, reply) := f (status, reply)
            give status (Impl.Json.run "" [.val (if status = 200 then visibleFirst reply else reply)]) saved

/-! ## A route that failed -/

/-- An error object of class and code `cls`, for `shapeError`. -/
def errorOf (cls message : String) : Json :=
  object [("error", object [("type", .str cls), ("code", .str cls), ("message", .str message)])]

/-- The answer to the client when no target answered it. `status`, `body`: the router's own;
`last`: the last attempt, when a provider was asked; `unsure`: that attempt may have been carried
out, so no other target is asked. An attempt the operator has a rule for is answered by that rule. -/
def failed (c : Call) (last : Option Failure) (unsure : Bool) (status : Nat) (body : Json) : Reply :=
  match last.bind (rule c.policy ·.status) with
  | some r => (r.status, r.body)
  | none =>
    if unsure then (502, shapeError c.redact 502
      (some (errorOf "upstream_indeterminate" "No further attempt: the outcome could not be confirmed.")) true) else
    let code := (last.map (·.code)).getD ""
    let redirected := last.any fun l => 300 ≤ l.seen ∧ l.seen < 400
    let status := if status = 500 ∧ (redirected ∨ code ≠ "") then 502 else status
    let named := if code = "" then body else match members body with
      | none => body
      | some ms => match within "error" ms with
        | none => body
        | some e => object (onMember "error" (fun _ => object
            ((e.filter fun m => m.1 ≠ "code" ∧ m.1 ≠ "message") ++
              [("code", .str code), ("message", .str (failMessage code))])) ms)
    (status, shapeError c.redact status (some named) true)

end Impl.Edge
