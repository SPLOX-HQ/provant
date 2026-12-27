import Impl.Edge.Turn
import Impl.Edge.Request
import Impl.Limits.Fields
/-
Impl.Edge.Keep: a request of a conversation the gateway keeps: whether it is accepted and which turn it
goes on from, what is sent of the stored turns and of the client's messages, which targets may answer
it. The host reads the headers, makes the ids and the digests, and keeps the turns; Impl.Edge.Turn says
what is stored of an answer.
-/
namespace Impl.Edge
open Spec Spec.Edge

/-! ## What a client may not send -/

mutual
/-- The value has private state of a model where a conversation holds its parts, or a part that is one:
`strip` would take something out. -/
def held : Json → Bool
  | .obj ms => heldMembers (echoes ms) ms
  | .arr is => heldItems is
  | _ => false
def heldMembers (echo : Bool) : Json.Members → Bool
  | .nil => false
  | .cons k v t =>
    privateKeys.contains k || (echo && k = "reasoning") ||
      (carriers.contains k && ((items v).any isPrivate || held v)) || heldMembers echo t
def heldItems : Json.Items → Bool
  | .nil => false
  | .cons j t => held j || heldItems t
end

mutual
/-- A text somewhere in the value has an encoded state in it, the gateway's or a provider's. -/
def carries : Json → Bool
  | .str s => Request.privateText s
  | .arr is => carriesItems is
  | .obj ms => carriesMembers ms
  | _ => false
def carriesMembers : Json.Members → Bool
  | .nil => false
  | .cons _ v t => carries v || carriesMembers t
def carriesItems : Json.Items → Bool
  | .nil => false
  | .cons j t => carries j || carriesItems t
end

/-! ## A transcript with its reasoning -/

/-- How a client sends the whole transcript back: without the reasoning, or with the text it read. -/
inductive Replay where
  | silent
  | aloud
  deriving DecidableEq

def isAnswer (m : Json) : Bool := ((members m).map (getStr "role")).getD "" == "assistant"

/-- An answer without its reasoning's text, and that text; any other message as it is, and so is one
with two texts. The content of an answer that was all reasoning may be null. -/
def quiet (m : Json) : Json × String :=
  match members m with
  | none => (m, "")
  | some ms =>
    if !isAnswer m then (m, "") else
    match echoed ms with
    | none => (m, "")
    | some text =>
      let rest := Request.without ["reasoning_content", "reasoning"] ms
      let bare := text ≠ "" && get "content" rest = some .null && !isSet "tool_calls" rest
      (object (if bare then onMember "content" (fun _ => .str "") rest else rest), text)

/-- The message as the gateway stores it: the text under one name. -/
def heard (m : Json) : Json :=
  let (rest, text) := quiet m
  if text = "" then rest else object ((members rest).getD [] ++ [("reasoning_content", .str text)])

/-! ## The request -/

/-- What the id of a stored turn starts with. -/
def turnHead : Kind → String
  | .responses => "resp_pv_"
  | .chat => "chatcmpl-pv-"

def isTurnId (id : String) : Bool := id.startsWith (turnHead .responses) || id.startsWith (turnHead .chat)

/-- A request, and what came with it. -/
structure Asked where
  /-- none: an API whose answers are not kept. -/
  kind : Option Kind
  /-- The route keeps conversations. -/
  kept : Bool := false
  /-- The replay the operator allows. -/
  replay : Option Replay := none
  /-- The values of the headers X-Provant-Parent and X-Provant-Replay. -/
  parents : List String := []
  replays : List String := []
  /-- How many credentials and how many user names came in headers. -/
  credentials : Nat := 0
  users : Nat := 0
  /-- The body can be read in one way only. -/
  clear : Bool := false
  request : Members

/-- An accepted request. -/
structure Taken where
  /-- Its conversation is one the gateway keeps. -/
  kept : Bool := false
  /-- What the id of its turn starts with; empty: the turn is not stored. -/
  head : String := ""
  /-- The turn it goes on from; empty: none. -/
  parent : String := ""
  replay : Option Replay := none
  deriving DecidableEq

namespace Asked

/-- The end user a client names, if it does, is one that is stored. -/
def names (a : Asked) (k : String) : Bool :=
  match get k a.request with
  | none => true
  | some (.str s) => Impl.Limits.fits .identity s
  | some _ => false

/-- The replay the request asks for; none: one it cannot have. -/
def replayed (a : Asked) : Option (Option Replay) :=
  if a.replays = [] then some none
  else if a.kind = some .chat ∧ a.replays.length = 1 ∧ a.parents = [] ∧ get "store" a.request = some (.bool true) ∧
      a.credentials = 1 ∧ a.users ≤ 1 ∧ a.clear ∧ a.names "user" ∧ a.names "safety_identifier" then a.replay.map some
  else none

/-- The turn the request names, empty when it names none; none: it names one where it may not. -/
def parent (a : Asked) (kind : Kind) : Option String :=
  let named := isSet "previous_response_id" a.request
  let id := getStr "previous_response_id" a.request
  match kind, a.replays, a.parents with
  | .responses, _, [] => if named ∧ id = "" then none else some id
  | .chat, [], [] => if named then none else some ""
  | .chat, [], [id] => if named ∨ id = "" then none else some id
  | .chat, [id], [] =>
    if named then none
    else if id = "start" then some ""
    else if id.utf8ByteSize = (turnHead .chat).utf8ByteSize + 48 then some id
    else none
  | _, _, _ => none

/-- `store`; none: it is no boolean. -/
def store (a : Asked) : Option (Option Bool) :=
  match get "store" a.request with
  | none => some none
  | some (.bool b) => some (some b)
  | some _ => none

/-- The request without the members that only name its conversation. -/
def rest (a : Asked) : Members := Request.without ["previous_response_id", "store"] a.request

/-- The same without the reasoning's text that a replay may send back. -/
def bare (a : Asked) (replay : Option Replay) : Members :=
  if replay = some .aloud then onMember "messages" (fun x => match x with
    | .arr _ => array ((items x).map (quiet · |>.1))
    | _ => x) a.rest
  else a.rest

/-- none: the request is refused. -/
def taken (a : Asked) : Option Taken :=
  match a.kind, a.kept with
  | some kind, true => do
    let replay ← a.replayed
    let parent ← a.parent kind
    let store ← a.store
    if parent ≠ "" ∧ (!parent.startsWith (turnHead kind) ∨ store = some false) then none
    else if carries (object a.rest) || held (object (a.bare replay)) then none
    else pure { kept := true, head := if store = some true ∨ parent ≠ "" then turnHead kind else "", parent, replay }
  | _, _ =>
    if a.parents = [] ∧ a.replays = [] ∧ !isTurnId (getStr "previous_response_id" a.request) then some {} else none

end Asked

/-! ## The stored turns -/

/-- A stored turn: the messages its request added, and the answer. -/
structure Stored where
  input : List Json
  answer : Members
  /-- The deployment and the account that wrote the answer. -/
  source : String
  /-- The answer's state, where it stands beside the message. -/
  block : Option Json

/-- A turn as the host stored it; none: no conversation goes on from it. -/
def storedOf (replay : Bool) (row : Json) : Option Stored :=
  (members row).bind fun ms => (within "answer" ms).bind fun answer =>
    let source := getStr "source" ms
    let block := if replay then get "block" ms else none
    if getStr "role" answer ≠ "assistant" ∨ source = "" ∨ (replay ∧ block.isNone) then none
    else some ⟨((get "input" ms).map items).getD [], answer, source, block⟩

/-- A message without the state in it. -/
def visible (m : Json) : Json := ((members m).map fun ms => object (Request.without ["provant"] ms)).getD m

/-- The messages of a turn as its client has them. -/
def Stored.shown (t : Stored) : List Json := (t.input ++ [object t.answer]).map visible

/-- The messages of a turn as they are sent: the answer has its state in it, and no other text of it. -/
def Stored.sent (t : Stored) : List Json :=
  t.input ++ [object (match t.block with
    | none => t.answer
    | some b => Request.put "provant" b (Request.without ["reasoning_content"] t.answer))]

def Stored.calls (t : Stored) : List Json := ((get "tool_calls" t.answer).map items).getD []

/-- The text the client read of the answer's reasoning is all the text in its state. -/
def Stored.echoed (t : Stored) : Bool :=
  match t.block.bind members with
  | none => false
  | some b => (match get "parts" b with | some (.arr _) => true | _ => false) &&
      spoken b = getStr "reasoning_content" t.answer

/-- What decides where a conversation can go on. -/
structure Thread where
  /-- Who wrote an answer whose tool calls have no results yet; empty: there is none. -/
  owner : String := ""
  /-- The client sends the reasoning's text back: whether it is all the text of the stored state. -/
  echo : Option Bool := none
  deriving DecidableEq

def threadOf (replay : Option Replay) (past : List Stored) : Thread where
  owner := match past.getLast? with
    | some t => if t.calls.isEmpty then "" else t.source
    | none => ""
  echo := if replay = some .aloud then some (past.all Stored.echoed) else none

/-! ## The conversation -/

/-- What follows the messages `shown` in `told`; none: one of them is not there as it was. -/
def after : (shown told : List Json) → Option (List Json)
  | [], told => some told
  | _ :: _, [] => none
  | s :: shown, t :: told => if s.sameI t then after shown told else none

/-- First one result for each of the calls `open_`, then no answer: only the gateway adds one. -/
def follows (open_ : List String) : List Json → Bool
  | [] => open_.isEmpty
  | m :: rest =>
    let ms := (members m).getD []
    let role := getStr "role" ms
    if role = "tool" then
      let id := getStr "tool_call_id" ms
      open_.contains id && follows (open_.erase id) rest
    else ["system", "developer", "user"].contains role && open_.isEmpty && follows open_ rest

/-- A request on its way, with the turns it goes on from. -/
structure Course where
  kind : Kind
  replay : Option Replay := none
  /-- The turn it goes on from; empty: none. -/
  parent : String := ""
  /-- The turns up to that one, the first one first. -/
  turns : List Json := []
  /-- The request in its chat form. -/
  request : Members
  /-- The `instructions` of a Responses request: its chat form begins with them. -/
  instructions : Option Json := none

inductive Resumed where
  /-- The stored turns are not there, or cannot be used. -/
  | lost
  /-- What the client sent does not go on from them. -/
  | apart
  /-- `messages` are sent; `input` and `conditions` are stored with the answer. -/
  | on (messages input : List Json) (conditions : Option Members) (thread : Thread)

namespace Course

/-- The client's messages: the instructions, and the others. -/
def told (q : Course) : List Json × List Json :=
  let ms := ((get "messages" q.request).map items).getD []
  let ms := if q.replay = some .aloud then ms.map heard else ms
  match q.kind, q.instructions with
  | .responses, some (.str _) => (ms.take 1, ms.drop 1)
  | _, _ => ([], ms)

/-- The new ones among the messages `told`. A replay has the whole transcript; so has any chat request
with an answer in it. -/
def fresh (q : Course) (past : List Stored) (told : List Json) : Option (List Json) :=
  match q.kind, q.replay with
  | .responses, _ => some told
  | .chat, none => if past.isEmpty || !told.any isAnswer then some told else after (past.flatMap Stored.shown) told
  | .chat, some _ =>
    let calls := ((past.getLast?.map Stored.calls).getD []).map fun c => getStr "id" ((members c).getD [])
    if "" ∈ calls ∨ ¬ calls.Nodup then none else (after (past.flatMap Stored.shown) told).filter (follows calls)

def resume (q : Course) : Resumed :=
  if (q.parent = "") ≠ (q.turns = []) then .lost else
  match q.turns.mapM (storedOf q.replay.isSome) with
  | none => .lost
  | some past =>
    let (first, told) := q.told
    match q.fresh past told with
    | none => .apart
    | some input =>
      if input.isEmpty || (first ++ input).any (fun m => isPrivate m || held m) then .apart else
      .on (first ++ past.flatMap Stored.sent ++ input) input
        (if q.replay.isSome then none else some (Request.without ["messages"] q.request ++
          (if first.isEmpty then [] else q.instructions.toList.map (("instructions", ·)))))
        (threadOf q.replay past)

end Course

/-- What a client is told of its replay. -/
def Resumed.status (parent : Bool) : Resumed → String
  | .lost => "miss"
  | .apart => if parent then "mismatch" else "invalid"
  | .on .. => if parent then "hit" else "new"

/-! ## The target -/

/-- A deployment as one conversation has it. -/
structure Bound where
  account : String
  /-- The reasoning of another source is sent as the deployment says; else it is not sent. -/
  foreign : Bool

/-- The binding for a target of this `account` and `source`, whose deployment does `rule` with the
reasoning of others; none: the conversation cannot go on there. -/
def Thread.bound (t : Thread) (rule : ForeignReasoning) (account source : String) : Option Bound :=
  if account = "" ∨ source = "" then none
  else if t.owner ≠ "" ∧ t.owner ≠ source then none
  else if t.echo = some false ∧ rule ≠ .drop then none
  else some ⟨account, t.echo = some true⟩

/-- The deployment, bound. -/
def Bound.deployment (b : Bound) (d : DeploymentCfg) : DeploymentCfg :=
  { d with
    accountScope := some b.account, modelRule := some .exact
    foreignReasoning := if b.foreign then d.foreignReasoning else .drop }

end Impl.Edge
