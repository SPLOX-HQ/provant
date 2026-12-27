import Impl.Edge.View
import Impl.Edge.Failure
/-
Impl.Edge.Turn: the answer of a conversation the gateway keeps. The client reads it without the
model's private state; the host stores the message and the state that `Saved` holds, and nothing
else of the answer.
-/
namespace Impl.Edge
open Spec Spec.Edge

/-- How a conversation is kept. -/
structure Keep where
  /-- The id of the turn, which the client reads as the answer's; empty: nothing is stored. -/
  id : String := ""
  /-- The account every seal of a stored answer names. -/
  account : String := ""
  /-- The client sends the whole transcript back, so the state is stored beside the message. -/
  replay : Bool := false
  /-- The client reads the reasoning's text. -/
  aloud : Bool := false

/-- What is stored of an answer. -/
structure Saved where
  answer : Members
  block : Option Json

/-! ## The private state -/

def privateKeys : List String :=
  ["provant", "reasoning_details", "reasoning_content", "encrypted_content", "signature", "thinking", "seal"]
def privateTypes : List String := ["reasoning", "thinking", "redacted_thinking", "artifact"]
/-- The members that hold a conversation's parts; a tool's own arguments and results are not read. -/
def carriers : List String :=
  ["messages", "input", "content", "tool_calls", "output", "item", "delta", "message", "choices", "response"]

/-- An object of a private type. -/
def isPrivate : Json → Bool
  | .obj ms => privateTypes.contains (getStr "type" ms.toList)
  | _ => false

/-- An object's `reasoning` is private state unless the object is a request's or an answer's own
settings. -/
def echoes (ms : Json.Members) : Bool :=
  isSet "role" ms.toList || (isSet "reasoning" ms.toList && !isSet "model" ms.toList)

mutual
/-- The value without the model's private state. -/
def strip : Json → Json
  | .obj ms => .obj (stripMembers (echoes ms) ms)
  | .arr is => .arr (stripItems is)
  | j => j
def stripMembers (echo : Bool) : Json.Members → Json.Members
  | .nil => .nil
  | .cons k v t =>
    if privateKeys.contains k || (echo && k = "reasoning") then stripMembers echo t
    else .cons k (if carriers.contains k then strip v else v) (stripMembers echo t)
def stripItems : Json.Items → Json.Items
  | .nil => .nil
  | .cons j t => if isPrivate j then stripItems t else .cons (strip j) (stripItems t)
end

/-! ## The message -/

/-- The seals of a block name the turn's account. -/
def sealedFor (k : Keep) (parts : List Json) : Bool :=
  parts.all fun p => match (members p).bind (get "seal") with
    | none => true
    | some s => ((members s).map (getStr "account")).getD "" = "scope:" ++ k.account

/-- What is stored of the message `ms`, whose state is `block`; none: it may not be kept. -/
def save (k : Keep) (block : Option Json) (ms : Members) : Option (Option Saved) := do
  let parts ← match (← (within "provant" ms)) |> get "parts" with | some (.arr is) => some is.toList | _ => none
  if getStr "role" ms ≠ "assistant" then none
  else if k.id = "" then some none
  else if !sealedFor k parts then none
  else if k.replay then block.map fun b => some ⟨ms.filter (·.1 ≠ "provant"), some b⟩
  else some (some ⟨ms, none⟩)

/-- The reasoning text of a block: never a seal, a signature or an artifact. -/
def spoken (block : Members) : String :=
  String.join (((get "parts" block).map items).getD [] |>.map fun p => match members p with
    | some ms => if getStr "type" ms = "reasoning" then getStr "text" ms else ""
    | none => "")

/-- The one visible reasoning text of a message; none: its two names disagree. -/
def echoed (ms : Members) : Option String :=
  [get "reasoning_content" ms, get "reasoning" ms].foldlM (fun text x => match x with
    | none | some .null | some (.str "") => some text
    | some (.str s) => if text = "" ∨ s = text then some s else none
    | some _ => none) ""

/-- The reasoning's text under both of its names. -/
def aloud (text : String) (ms : Members) : Members :=
  if text = "" then ms
  else ms.filter (fun m => m.1 ≠ "reasoning_content" ∧ m.1 ≠ "reasoning")
    ++ [("reasoning_content", .str text), ("reasoning", .str text)]

/-- `ms` with the turn's id. -/
def _root_.Impl.Edge.Keep.named (k : Keep) (ms : Members) : Members :=
  if k.id = "" then ms else (ms.filter (·.1 ≠ "id")) ++ [("id", .str k.id)]

/-- The first choice's member `k` (its message, or its delta) as `f` makes it. -/
def onChoice (k : String) (f : Members → Members) (ms : Members) : Members :=
  onMember "choices" (fun x => array ((items x).map fun c => match members c with
    | some c => object (onMember k (fun y => match members y with | some m => object (f m) | none => y) c)
    | none => c)) ms

/-- A whole chat answer for the client, and what is stored of it. -/
def kept (k : Keep) (reply : Json) : Option (Json × Option Saved) := do
  let ms ← members reply
  let [c] ← (get "choices" ms).map items | none
  let msg ← within "message" (← members c)
  let block := get "provant" msg
  let text := if k.replay && k.aloud then ((within "provant" msg).map spoken).getD "" else ""
  let msg := if text = "" then msg else msg.filter (·.1 ≠ "reasoning_content") ++ [("reasoning_content", .str text)]
  let saved ← save k block msg
  let shown ← members (strip (object (k.named ms)))
  pure (object (onChoice "message" (aloud text) shown), saved)

/-! ## A stream of it -/

/-- The answer gathered from the events shown to the client. -/
structure Turn where
  text : String := ""
  reasoning : String := ""
  calls : Array (Json × Json × String) := #[]
  block : Option Json := none
  /-- The answer's own end came: what follows waits for the charge. -/
  finish : Bool := false
  done : Bool := false
  saved : Option Saved := none

namespace Turn

def message (t : Turn) : Members :=
  [("role", .str "assistant"),
   ("content", if t.text = "" && !t.calls.isEmpty then .null else .str t.text)]
  ++ (t.block.map (("provant", ·))).toList
  ++ (if t.reasoning = "" then [] else [("reasoning_content", .str t.reasoning)])
  ++ (if t.calls.isEmpty then [] else [("tool_calls", array (t.calls.toList.map fun (id, name, args) =>
      object [("id", id), ("type", .str "function"), ("function", object [("name", name), ("arguments", .str args)])]))])

def close (t : Turn) (k : Keep) : Option Turn := do
  let saved ← save k t.block t.message
  pure { t with done := true, finish := true, saved }

/-- One tool call's delta; none: it is no call of this answer. -/
def call (t : Turn) (x : Json) : Option Turn := do
  let ms ← members x
  let i ← (get "index" ms).bind Json.nat?
  let f := (within "function" ms).getD []
  if t.calls.size < i then none else
  let calls := if i = t.calls.size then
    t.calls.push ((get "id" ms).getD .null, (get "name" f).getD .null, "") else t.calls
  let more := fun (c : Json × Json × String) => (c.1, c.2.1, c.2.2 ++ getStr "arguments" f)
  pure { t with calls := calls.modify i more }

def choice (t : Turn) (x : Json) : Option Turn := do
  let ms ← members x
  let d := (within "delta" ms).getD []
  let block := if (within "provant" d).isSome then get "provant" d else t.block
  let t := { t with text := t.text ++ getStr "content" d, block }
  let t ← (((get "tool_calls" d).map items).getD []).foldlM call t
  pure { t with finish := t.finish || isSet "finish_reason" ms }

/-- One item of a Responses answer. `read` reads the text of a block. -/
def item (read : String → Option Json) (t : Turn) (x : Json) : Turn :=
  match members x with
  | none => t
  | some ms =>
    let t := if (within "provant" ms).isSome then { t with block := get "provant" ms } else t
    match getStr "type" ms with
    | "reasoning" => match behind blockHead (getStr "encrypted_content" ms) with
      | some b => { t with block := read b }
      | none => t
    | "message" =>
      let texts := (((get "content" ms).map items).getD []).map fun p => getStr "text" ((members p).getD [])
      { t with text := t.text ++ String.join texts }
    | "function_call" =>
      let call := ((get "call_id" ms).getD .null, (get "name" ms).getD .null, getStr "arguments" ms)
      { t with calls := t.calls.push call }
    | _ => t

def written (name : String) (ms : Members) : String :=
  (Impl.Json.run ((if name = "" then "" else "event: " ++ name ++ "\n") ++ "data: ") [.val (object ms)]) ++ "\n\n"

/-- One event of a Responses stream: the event for the client, or nothing of it. -/
def response (k : Keep) (read : String → Option Json) (t : Turn) (ms : Members) : Option (Turn × Option String) := do
  let type := getStr "type" ms
  if type.contains "reasoning" || ((within "item" ms).map (getStr "type")).getD "" = "reasoning" then
    return (t, none)
  let t ← match within "response" ms with
    | some r => if type = "response.completed" then
        ((((get "output" r).map items).getD []).foldl (item read) t).close k else some t
    | none => some t
  let named := onMember "response" (fun x => match members x with | some r => object (k.named r) | none => x) ms
  pure (t, some (written type (← members (strip (object named)))))

/-- One event of a chat stream. -/
def chat (k : Keep) (t : Turn) (ms : Members) : Option (Turn × Option String) := do
  let cs := ((get "choices" ms).map items).getD []
  let delta := (cs.head?.bind members).bind (within "delta") |>.getD []
  if k.replay && (1 < cs.length || (isSet "provant" delta && t.block.isSome)) then none else
  let text ← if k.replay && k.aloud then echoed delta else some ""
  let t ← cs.foldlM choice { t with reasoning := t.reasoning ++ text }
  let shown ← members (strip (object (k.named ms)))
  pure (t, some (written "" (onChoice "delta" (aloud text) shown)))

/-- One event of the core's stream as the client may read it. none: the stream cannot go on. -/
def event (k : Keep) (kind : Kind) (read : String → Option Json) (t : Turn) (data : String) :
    Option (Turn × Option String) :=
  if t.done then none
  else if data = "[DONE]" then
    if t.finish then (t.close k).map (·, some "data: [DONE]\n\n") else none
  else match (read data).bind members with
  | none => none
  | some ms =>
    if isSet "error" ms || getStr "type" ms = "error" then none
    else match kind with
      | .responses => response k read t ms
      | .chat => chat k t ms

end Turn

end Impl.Edge
