import Impl.Edge.Json
import Impl.Prim.Norm
/-
Impl.Edge.Request: what of a client's request may reach a provider: the sealed state it brings back,
the members it may not supply, the operator's edits. Sealed values are opened in two steps: one
function lists those of a request, the host opens each, another takes the request and what was
opened, in the same order, and gives the new request. None: the request is refused.
Edge/Request.lean proves the laws of these functions.
-/
namespace Impl.Edge
open Spec Spec.Edge

/-- A sealed value of a request: its key, what it is bound to, its text without the prefix. -/
structure Sealed where
  key : Key
  aad : String
  text : String
  deriving DecidableEq

namespace Request

/-- `s` after its prefix `p`. -/
def cut (p s : String) : Option String := (s.dropPrefix? p).map (·.copy)

/-- `ms` without the members `ks`. -/
def without (ks : List String) (ms : Members) : Members := ms.filter fun m => !ks.contains m.1

/-- `ms` with `v` as its one member `k`. -/
def put (k : String) (v : Json) (ms : Members) : Members := (k, v) :: without [k] ms

/-- There is a member `k`, and it is not null. -/
def isSet (k : String) (ms : Members) : Bool :=
  match get k ms with
  | none | some .null => false
  | some _ => true

/-- The elements of the array `k`. -/
def listOf (k : String) (ms : Members) : Json.Items :=
  match get k ms with
  | some (.arr is) => is
  | _ => .nil

def typeOf (item : Members) : String := getStr "type" item

/-! ## Private state -/

/-- The items that are, or stand for, a provider's own state. -/
def privateTypes : List String := ["item_reference", "reasoning", "thinking", "redacted_thinking", "artifact"]

/-- The members that carry it. -/
def privateNames : List String :=
  ["provant", "seal", "signature", "encrypted_content", "reasoning_content", "reasoning_details", "thinking"]

/-- A block or an envelope of the gateway is in the text. -/
def privateText (s : String) : Bool :=
  s.contains "provant:" && (s.contains "provant:{" || s.contains "provant:native-v1:")

def privateMember (k : String) (v : Json) : Bool :=
  privateNames.contains k || k == "type" && (match v with | .str t => privateTypes.contains t | _ => false)

/-- One of the values left to look at has private state in it. What is under `parameters` describes
a tool's data: its names are not the protocol's. -/
def privateRun : List Impl.Json.Task → Bool
  | [] => false
  | .val (.str s) :: ts => privateText s || privateRun ts
  | .val (.arr is) :: ts => privateRun (.items true is :: ts)
  | .val (.obj ms) :: ts => privateRun (.members true ms :: ts)
  | .val .null :: ts => privateRun ts
  | .val (.bool _) :: ts => privateRun ts
  | .val (.num _ _) :: ts => privateRun ts
  | .val (.numLit _) :: ts => privateRun ts
  | .items _ .nil :: ts => privateRun ts
  | .items _ (.cons h t) :: ts => privateRun (.val h :: .items false t :: ts)
  | .members _ .nil :: ts => privateRun ts
  | .members _ (.cons k v t) :: ts =>
    if privateMember k v then true
    else if k = "parameters" then privateRun (.members false t :: ts)
    else privateRun (.val v :: .members false t :: ts)
termination_by ts => Impl.Json.tasksSize ts
decreasing_by
  all_goals simp only [Impl.Json.tasksSize, Impl.Json.Task.size, Json.arr.sizeOf_spec,
    Json.obj.sizeOf_spec, Json.Items.cons.sizeOf_spec, Json.Members.cons.sizeOf_spec,
    Json.Items.nil.sizeOf_spec, Json.Members.nil.sizeOf_spec, Json.null.sizeOf_spec,
    Json.bool.sizeOf_spec, Json.num.sizeOf_spec, Json.numLit.sizeOf_spec, Json.str.sizeOf_spec]
  all_goals omega

/-- Private state anywhere in a value. -/
def privateInput (j : Json) : Bool := privateRun [.val j]

/-! ## Native history

A provider that keeps no state gives its reasoning items sealed, and gets back only what opens. -/

/-- A sealed text is one line: a base64 reader skips line ends, so that another text would open too. -/
def oneLine (s : String) : Bool := s.all fun c => c != '\r' && c != '\n'

/-- The envelope of a reasoning item. -/
def envelope (item : Members) : Option String :=
  (cut "provant:native-v1:" (getStr "encrypted_content" item)).filter oneLine

/-- The members of a reasoning item its envelope is bound to, in the normal form of `canon`: the text
that is authenticated is the text of the members that are sent. -/
def bound (item : Members) : Members :=
  Json.sortFirst ((without ["encrypted_content", "status"] item).map fun m => (m.1, m.2.normI))

/-- The member that names an approval, by the type of the item. -/
def approvalIn : String → Option String
  | "mcp_approval_request" => some "id"
  | "mcp_approval_response" => some "approval_request_id"
  | "mcp_call" => some "approval_request_id"
  | _ => none

def approvalPrefix : String := "apv_pv1_"

/-- The approval an item names in `f` has to open: it has the gateway's form, or no other is given out. -/
def aliased (aliases : Bool) (f : String) (item : Members) : Bool :=
  isSet f item && (aliases || (getStr f item).startsWith approvalPrefix)

/-- The sealed text of an item, if it has one that may open. -/
def sealedText (aliases : Bool) (item : Members) : Option String :=
  if typeOf item = "reasoning" then envelope item
  else match approvalIn (typeOf item) with
    | none => none
    | some f =>
      if aliased aliases f item then
        (cut approvalPrefix (getStr f item)).filter fun t => decide (t.utf8ByteSize ≤ 1536) && oneLine t
      else none

def nativeSlot (aliases : Bool) (item : Members) : Option Sealed :=
  (sealedText aliases item).map fun t =>
    ⟨.native, if typeOf item = "reasoning" then escaped (Impl.Json.compactL (object (bound item))) else approvalPrefix, t⟩

def nativeScan (aliases : Bool) : Json.Items → List Sealed → List Sealed
  | .nil, found => found.reverse
  | .cons v t, found =>
    nativeScan aliases t (match (members v).bind (nativeSlot aliases) with
      | some s => s :: found
      | none => found)

/-- `held` is what a provider wrote: it has the encrypted content, and the status the client echoes
if it echoes one. -/
def original (item held : Members) : Bool :=
  getStr "encrypted_content" held != "" && match get "status" item, get "status" held with
    | none, _ => true
    | some a, some b => a.sameI b
    | some _, none => false

/-- The members of `held`, and those of `ms` it does not have. -/
def over (held ms : Members) : Members := without (held.map (·.1)) ms ++ held

/-- What becomes of an item of the input: `x` is sent for it, nothing is, the request is refused. -/
inductive Fate where
  | send (x : Json)
  | drop
  | refuse

/-- The fate of an item whose sealed text opened to `p`; none: it has none, or it did not open. -/
def nativeFate (aliases : Bool) (read : String → Option Json) (item : Members) (p : Option String) : Fate :=
  if typeOf item = "reasoning" then
    match (p.bind read).bind members with
    | none => .drop
    | some held => if original item held then .send (object (over held (bound item))) else .drop
  else if privateInput (object item) then .refuse
  else match approvalIn (typeOf item) with
    | none => .send (object (without ["id"] item))
    | some f =>
      if aliased aliases f item then
        match p with
        | none => .refuse
        | some name =>
          if name = "" ∨ 1024 < name.utf8ByteSize then .refuse
          else .send (object (put f (.str name) (without ["id"] item)))
      else if aliases && typeOf item != "mcp_call" then .refuse
      else .send (object (without ["id"] item))

/-- The items sent, `done` so far, last first; `names`: the approvals named by an alias, 256 at most. -/
def nativeWalk (aliases : Bool) (read : String → Option Json) :
    Json.Items → List (Option String) → Std.HashSet String → List Json → Option (List Json)
  | .nil, _, _, done => some done.reverse
  | .cons v t, opened, names, done =>
    match members v with
    | none => none
    | some item =>
      let slot := (sealedText aliases item).isSome
      let p := if slot then opened.head?.join else none
      let opened := if slot then opened.tail else opened
      let names := if aliases && typeOf item != "reasoning" then p.elim names names.insert else names
      if 256 < names.size then none else
      match nativeFate aliases read item p with
      | .refuse => none
      | .drop => nativeWalk aliases read t opened names done
      | .send x => nativeWalk aliases read t opened names (x :: done)

/-! ## Continuation state

The state a caller authorized outside the gateway brings back: the route of a message's block, and
the block of a reasoning item. Both are sealed for that caller; in the clear they are refused. -/

def routePrefix : String := "pv-route-v1:"

/-- The sealed route of an item, if it has a route. -/
def routeText (item : Members) : Option (Option String) :=
  match (get "provant" item).bind members with
  | none => some none
  | some b => if isSet "route" b then (cut routePrefix (getStr "route" b)).map some else some none

/-- The sealed block of a reasoning item, if it has a block. -/
def blockText (item : Members) : Option (Option String) :=
  if typeOf item = "reasoning" then
    match cut "provant:pv-route-v1:" (getStr "encrypted_content" item) with
    | some t => some (some t)
    | none => if (getStr "encrypted_content" item).startsWith "provant:{" then none else some none
  else some none

def found (aad : String) (t : Option String) (ss : List Sealed) : List Sealed :=
  t.elim ss fun t => ⟨.route, aad, t⟩ :: ss

/-- The sealed values of the items, after those of `ss`, last first. -/
def routeScan : Json.Items → List Sealed → Option (List Sealed)
  | .nil, ss => some ss
  | .cons v t, ss =>
    match members v with
    | none => routeScan t ss
    | some item =>
      match routeText item, blockText item with
      | some r, some b => routeScan t (found "item" b (found "route" r ss))
      | _, _ => none

/-- What a sealed text opened to, and the values of the next ones; none: it did not open. -/
def take (t : Option String) (opened : List (Option String)) : Option (Option String × List (Option String)) :=
  match t, opened with
  | none, opened => some (none, opened)
  | some _, some p :: opened => some (some p, opened)
  | some _, _ => none

/-- The item with its route `r` and its block `b`, as they opened. -/
def openItem (r b : Option String) (item : Members) : Members :=
  let item := match (get "provant" item).bind members with
    | none => item
    | some ms => put "provant" (object (r.elim ms fun p => put "route" (.str p) ms)) item
  b.elim item fun p => put "encrypted_content" (.str p) item

def routeWalk : Json.Items → List (Option String) → List Json → Option (List Json × List (Option String))
  | .nil, opened, done => some (done.reverse, opened)
  | .cons v t, opened, done =>
    match members v with
    | none => routeWalk t opened (v :: done)
    | some item =>
      match (routeText item).bind (take · opened) with
      | none => none
      | some (r, opened) =>
        match (blockText item).bind (take · opened) with
        | none => none
        | some (b, opened) => routeWalk t opened (object (openItem r b item) :: done)

/-- The request with the state in its array `k` opened, and the values of what follows. -/
def routeIn (k : String) (request : Members) (opened : List (Option String)) :
    Option (Members × List (Option String)) :=
  match get k request with
  | some (.arr is) => (routeWalk is opened []).map fun (xs, opened) => (put k (array xs) request, opened)
  | _ => some (request, opened)

/-! ## Names

A name matches an ASCII one whatever its case. Outside ASCII, `lower` takes in the two characters
whose lower case is an ASCII letter, `fold` the two that are the same letter under simple folding. -/

def lower (c : Char) : Char := if c = '\u0130' then 'i' else if c = '\u212a' then 'k' else c.toLower
def fold (c : Char) : Char := if c = '\u017f' then 's' else if c = '\u212a' then 'k' else c.toLower

/-- The members only the gateway sets. -/
def reserved : List String :=
  ["model", "provider", "user", "safety_identifier", "account", "payer", "pricing_version", "price_books",
   "settlement", "attributes", "gateway_secret", "deployment", "base_url", "api_key", "authorization"]

/-- The members that ask for several answers. -/
def candidates : List String := ["n", "best_of", "candidate_count"]

/-! ## The operator's edits -/

/-- The options an operator's hook may write. -/
def options : List String :=
  ["prompt_cache_key", "prompt_cache_retention", "safety_identifier", "metadata", "temperature", "top_p",
   "frequency_penalty", "presence_penalty", "seed", "parallel_tool_calls", "reasoning_effort", "verbosity"]

/-- Where an option stands in the body: a member of it, a member of its object `group`, nowhere. -/
inductive Place where
  | top (key : String)
  | under (group key : String)
  | nowhere

def place (responses : Bool) (key : String) : Place :=
  if !responses then .top key
  else match key with
    | "reasoning_effort" => .under "reasoning" "effort"
    | "verbosity" => .under "text" "verbosity"
    | "frequency_penalty" => .nowhere
    | "presence_penalty" => .nowhere
    | "seed" => .nowhere
    | _ => .top key

/-- `ms` without the member `k`, however it is spelled. -/
def unspelled (k : String) (ms : Members) : Members :=
  let name := k.map fold
  ms.filter fun m => m.1.map fold != name

/-- The member `k` of `ms` changed; none: no identity to write. -/
def change (who : Source → Option String) (k : String) (ms : Members) : Change → Option Members
  | .remove => some (unspelled k ms)
  | .add v => some (if (get k ms).isSome then ms else (k, v) :: unspelled k ms)
  | .set v => some ((k, v) :: unspelled k ms)
  | .identity s other => ((who s).or (other.bind who)).map fun v => (k, .str v) :: unspelled k ms

def edit (responses : Bool) (who : Source → Option String) (body : Members) (e : Edit) : Option Members :=
  if !options.contains e.key then none else
  match place responses e.key with
  | .nowhere => some body
  | .top k => change who k body e.change
  | .under g k =>
    if isSet g body then
      ((get g body).bind members).bind fun ms =>
        (change who k ms e.change).map fun ms => put g (object ms) body
    else if e.change = .remove then some body
    else (change who k [] e.change).map fun ms => put g (object ms) body

end Request
open Request

/-- The sealed values of the input a provider of native history wrote: envelopes and approvals. With
`aliases`, clients are given no approval but by a sealed name. -/
def nativeSlots (aliases : Bool) (request : Members) : List Sealed :=
  nativeScan aliases (listOf "input" (uniq request)) []

/-- The request to a provider of native history, `opened` being what the host opened of `nativeSlots`
(a value that is missing did not open) and `read` the reader of a JSON text. -/
def nativePrepare (aliases : Bool) (request : Members) (opened : List (Option String))
    (read : String → Option Json) : Option Members :=
  let request := uniq request
  if (get "store" request).any (· != .bool false) || isSet "previous_response_id" request
      || isSet "conversation" request || privateInput (object (without ["input"] request)) then none
  else match get "input" request with
    | some (.str s) => if privateText s then none else some (put "store" (.bool false) request)
    | some (.arr is) => (nativeWalk aliases read is opened ∅ []).map fun xs =>
        put "store" (.bool false) (put "input" (array xs) request)
    | _ => none

/-- The sealed continuation state of a request; none: some of it is in the clear. -/
def routeSlots (request : Members) : Option (List Sealed) :=
  ((routeScan (listOf "messages" (uniq request)) []).bind
    (routeScan (listOf "input" (uniq request)))).map (·.reverse)

/-- The request with its continuation state as it opened; none when any of it did not. -/
def routeOpen (request : Members) (opened : List (Option String)) : Option Members :=
  ((routeIn "messages" (uniq request) opened).bind fun (request, opened) =>
    routeIn "input" request opened).map (·.1)

/-- The caller supplies a member only the gateway sets. The model is the caller's, by its exact name. -/
def reservedField (request : Members) : Bool :=
  request.any fun m => m.1 != "model" && reserved.contains (m.1.map lower)

/-- The request asks for one answer. -/
def singleCandidate (request : Members) : Bool :=
  request.all fun m => !candidates.contains (m.1.map lower) || m.2 == .num 1 0

/-- An authenticated value of the caller; none when it is empty. -/
def identityOf (user account : String) (attributes : List (String × String)) (authorized : Bool)
    (s : Source) : Option String :=
  let v := match s with
    | .user => user
    | .account => account
    | .attribute name => (attributes.lookup name).getD ""
  if authorized && v != "" then some v else none

/-- The body of a request with the operator's edits, in the Responses form or in the chat form. -/
def applyEdits (responses : Bool) (who : Source → Option String) (edits : List Edit) (body : Members) :
    Option Members :=
  edits.foldlM (edit responses who) body

/-- The client's body for a provider of its own protocol, before the edits. -/
def passBody (model : String) (raw : Members) : Members :=
  let body := (uniq raw).filter fun m => m.1 != "stream" || m.2 == .bool true
  put "model" (.str model) (without ["provider"] body)

end Impl.Edge
