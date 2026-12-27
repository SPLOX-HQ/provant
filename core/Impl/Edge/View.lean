import Impl.Edge.Scrub
import Impl.MirrorI.Sha256
/-
Impl.Edge.View: a provider's answer, or one event of its stream, as the client reads it. A view only
narrows: it hides members and renames ids. The model's text, tool arguments and call ids are never
looked into; what stands beside them is a number, a truth value or a word of the protocol.
`none`: the document may not be shown at all.
-/
namespace Impl.Edge
open Spec Spec.Edge

/-! ## The protocol's own members: an allowlist never hides them -/

def frameKeys : List String :=
  ["id", "model", "object", "created", "created_at", "status", "choices", "output", "usage", "data", "error",
   "parallel_tool_calls", "tool_choice", "tools"]
def eventKeys : List String :=
  ["id", "model", "object", "created", "created_at", "status", "type", "sequence_number", "response",
   "response_id", "item", "item_id", "part", "output_index", "content_index", "summary_index", "index", "delta",
   "text", "name", "arguments", "call_id", "finish_reason", "choices", "usage", "refusal", "annotation",
   "annotation_index", "logprobs", "error", "input"]
def itemKeys : List String :=
  ["id", "type", "status", "role", "content", "summary", "encrypted_content", "name", "arguments", "call_id",
   "output", "input", "action", "result", "phase"]
def mcpKeys : List String := itemKeys ++ ["approval_request_id", "server_label"]
def ownKeys : List String := itemKeys ++ ["provant"]
def partKeys : List String := ["type", "text", "refusal", "annotations"]

/-- The members that hold a text: the model's, or the name of what it calls. -/
def textKeys : List String :=
  ["delta", "text", "refusal", "arguments", "name", "call_id", "server_label", "encrypted_content"]
/-- The members an answer, an event or an item tells its own state with. -/
def factKeys : List String :=
  ["object", "status", "truncation", "service_tier", "role", "phase", "finish_reason", "created", "created_at",
   "completed_at", "temperature", "top_p", "max_output_tokens", "max_tool_calls", "top_logprobs",
   "parallel_tool_calls", "store", "background"]

/-! ## Values beside the content

Another text where the protocol has a word or a number may be the provider's error: the client reads
null. -/

/-- `[A-Za-z][A-Za-z0-9._-]{0,127}`. -/
def eventName (s : String) : Bool :=
  match s.toList with
  | c :: t => c.isAlpha && t.length ≤ 127 && t.all fun c => c.isAlphanum || c = '.' || c = '_' || c = '-'
  | [] => false

/-- A word of the protocol, with nothing in it that no client may read. -/
def isWord (r : Redact) (s : String) : Bool := eventName s && Scrub.plain r s

def fact (r : Redact) : Json → Json
  | .str s => if isWord r s then .str s else .null
  | .num m e => .num m e
  | .bool b => .bool b
  | _ => .null

/-- An object of such values, their names words too. -/
def tally (r : Redact) (x : Json) : Json :=
  match members x with
  | some ms => object ((ms.filter fun m => isWord r m.1).map fun m => (m.1, fact r m.2))
  | none => fact r x

/-- A usage: its figures, and those of its details. -/
def figures (r : Redact) (v : View) (x : Json) : Json :=
  match members x with
  | some ms => object (((shown v.usage [] ms).filter fun m => isWord r m.1).map fun m => (m.1, tally r m.2))
  | none => .null

def textual : Json → Bool
  | .str _ | .null => true
  | _ => false

/-- A provider's own id or name, where the view leaves it. -/
def line (x : Json) : Json := if textual x then x else .null

/-- The start of a block of the gateway in a reasoning item's sealed content. -/
def blockHead : String := "provant:"
def nativeHead : String := "provant:native-v1:"
def routeHead : String := "pv-route-v1:"
def approvalHead : String := "apv_pv1_"

/-! ## Ids -/

/-- The public id of the item `raw`: the same in every event of a call, with the protocol's prefix and
nothing else of the provider's id. -/
def alias (request raw : String) : String :=
  let head := (["fc_", "rs_", "msg_"].find? fun p => raw.startsWith p).getD "item_"
  let hash := Impl.Sha256.ofCharsR (request ++ "\x00" ++ raw).toList
  head ++ String.ofList (hash.toList.take 32)

/-- The handle of an approval request: the client sends it back, so it is sealed, not hashed. -/
def handle (raw : String) : Option Doc :=
  if raw = "" ∨ 1024 < raw.utf8ByteSize then none else some (.seal .handle approvalHead approvalHead raw)

/-! ## Continuation state -/

/-- A part of a block, the seal that names who made it sealed for the caller. -/
def sealedPart (x : Json) : Doc :=
  match members x with
  | some ms => .obj (ms.map fun (k, v) => (k,
      if k = "seal" ∧ v ≠ .null then .seal .route routeHead "seal" (Impl.Json.run "" [.val v]) else .json v))
  | none => .json x

/-- A member of a block: its signed route, and the seals of its parts. -/
def blockMember (k : String) : Json → Doc
  | .str r => if k = "route" ∧ r ≠ "" then .seal .route routeHead "route" r else .json (.str r)
  | .arr is => if k = "parts" then .arr (is.toList.map sealedPart) else .json (.arr is)
  | x => .json x

/-- The block of a message, its state sealed for the caller. -/
def block (c : Call) (x : Json) : Doc :=
  match c.guarded, members x with
  | true, some ms => .obj (ms.map fun (k, v) => (k, blockMember k v))
  | _, _ => .json x

/-- A block of the gateway as a reasoning item's content, sealed for the caller. -/
def content (c : Call) (x : Json) : Doc :=
  match x with
  | .str s => if c.guarded && s.startsWith "provant:{" then .seal .route (blockHead ++ routeHead) "item" s else .json x
  | _ => .json x

/-! ## The parts of an answer -/

def isObject : Json → Bool
  | .obj _ => true
  | _ => false

/-- An object whose texts are texts. -/
def isPart (x : Json) : Bool :=
  match members x with
  | some ms => ms.all fun m => !textKeys.contains m.1 || textual m.2
  | none => false

def part (r : Redact) (v : View) (x : Json) : Json :=
  match members x with
  | some ms => object ((shown v.parts partKeys ms).map fun m => (m.1, if m.1 = "type" then fact r m.2 else m.2))
  | none => x

/-- The parts of an item, a list of objects by the protocol, or a text in their place. -/
def areParts : Json → Bool
  | .arr is => is.toList.all isPart
  | x => textual x

def parts (r : Redact) (v : View) : Json → Json
  | .arr is => array (is.toList.map (part r v))
  | x => x

/-- The members of an item that hold its parts, whatever the item's type. -/
def partsKeys : List String := ["content", "summary"]

/-- A member of an item has the kind of value the protocol gives it. -/
def itemFits (k : String) (x : Json) : Bool :=
  if partsKeys.contains k then areParts x else !textKeys.contains k || textual x

/-- A member of an item, whatever the item's type. -/
def itemValue (r : Redact) (v : View) (k : String) (x : Json) : Json :=
  if partsKeys.contains k then parts r v x
  else if k = "type" ∨ factKeys.contains k then fact r x
  else x

/-- A member of a provider's own reasoning item as its client reads it. -/
def reasoningMember (c : Call) (v : View) (k : String) (x : Json) : Json :=
  if k = "id" then if v.itemIds then .str (alias c.request (x.str?.getD "")) else line x
  else itemValue c.redact v k x

/-- A provider's own reasoning item: what its client does not read as the provider wrote it, and its
status, go into the seal with the reasoning, bound to what the client reads. -/
def reasoning (c : Call) (v : View) (ms : Members) : Doc :=
  let hidden := ms.filter fun m => !v.items.keeps itemKeys m.1
  let seen := shown v.items itemKeys ms
  let open_ := seen.filter fun m => m.1 ≠ "encrypted_content"
  let named := open_.map fun m => (m.1, reasoningMember c v m.1 m.2)
  let hidden := hidden ++ open_.filter fun m => reasoningMember c v m.1 m.2 ≠ m.2
  let show_ := named.map fun m => (m.1, Doc.json m.2)
  let secret := getStr "encrypted_content" seen
  if secret = "" ∨ secret.startsWith blockHead then .obj show_ else
  let bound := canon (object (named.filter fun m => m.1 ≠ "status"))
  let inside := object (("encrypted_content", .str secret) :: hidden ++ named.filter (·.1 = "status"))
  .obj (show_ ++ [("encrypted_content", .seal .native nativeHead bound (canon inside))])

/-! ## Output items -/

def isApproval (ms : Members) : Bool := getStr "type" ms == "mcp_approval_request"

/-- One member of an output item. -/
def itemMember (c : Call) (v : View) (type : String) (k : String) (x : Json) : Option Doc :=
  if k = "id" then
    if !v.itemIds then some (.json (line x))
    else if type = "mcp_approval_request" then if c.native then handle (x.str?.getD "") else none
    else some (.json (.str (alias c.request (x.str?.getD ""))))
  else if k = "approval_request_id" then
    if !v.itemIds ∨ x = .null then some (.json (line x)) else if c.native then handle (x.str?.getD "") else none
  else if k = "provant" then some (block c x)
  else some (.json (itemValue c.redact v k x))

/-- One member of a reasoning item that is not sealed: its id is its own, and a block of the gateway in
it is sealed for the caller. -/
def ownMember (c : Call) (v : View) (k : String) (x : Json) : Doc :=
  if k = "encrypted_content" then content c x
  else if k = "provant" then block c x
  else if k = "id" then .json (line x)
  else .json (itemValue c.redact v k x)

def each (f : String → Json → Option Doc) : Members → Option (List (String × Doc))
  | [] => some []
  | (k, x) :: t => do
    let d ← f k x
    let r ← each f t
    pure ((k, d) :: r)

/-- One output item: an object whose members hold what the protocol has there, or it may not be shown. -/
def item (c : Call) (v : View) (x : Json) : Option Doc :=
  match members x with
  | none => none
  | some ms =>
    let type := getStr "type" ms
    if !ms.all fun m => itemFits m.1 m.2 then none
    else if type = "reasoning" then
      if c.native then some (reasoning c v ms)
      else some (.obj ((shown v.items ownKeys ms).map fun m => (m.1, ownMember c v m.1 m.2)))
    else if v.itemIds ∧ type = "mcp_approval_request" ∧ (get "id" ms).isNone then none
    else
      let must := if ["mcp_approval_request", "mcp_call", "mcp_list_tools"].contains type then mcpKeys else itemKeys
      (each (itemMember c v type) (shown v.items must ms)).map .obj

def allItems (c : Call) (v : View) : List Json → Option (List Doc)
  | [] => some []
  | x :: t => do
    let d ← item c v x
    let r ← allItems c v t
    pure (d :: r)

/-- A choice of a chat answer: only the block of its message or delta is sealed. -/
def choice (c : Call) (x : Json) : Doc :=
  match c.guarded, members x with
  | true, some ms => .obj (ms.map fun (k, y) => (k,
      if k = "message" ∨ k = "delta" then
        match members y with
        | some m => .obj (m.map fun (a, z) => (a, if a = "provant" then block c z else .json z))
        | none => .json y
      else .json y))
  | _, _ => .json x

/-- The members of an event that are whole numbers by the protocol. -/
def numbers : List String :=
  ["sequence_number", "output_index", "content_index", "summary_index", "annotation_index", "index"]

/-- A member of an event has the kind of value the protocol gives it. -/
def fits (k : String) (x : Json) : Bool :=
  if numbers.contains k then x.nat?.isSome || x = .null
  else if k = "type" then match x with
    | .str s => eventName s
    | x => x = .null
  else !textKeys.contains k || textual x

/-- The members that hold an answer's items, choices or parts. Nothing else is shown in their place:
what a provider writes there may be its error. -/
def holders : List String := ["part", "item", "output", "choices"]

/-- What an answer repeats of the client's request is taken from the request itself. -/
def echoKeys : List String := ["tools", "tool_choice", "text"]

def repeated (c : Call) (k : String) : Json :=
  (get k c.echo).getD (if k = "tools" then array [] else if k = "tool_choice" then .str "auto"
    else object [("format", object [("type", .str "text")])])

/-- The lists of the other protocols: an answer of Responses has none, and what stands there is not read. -/
def foreign (c : Call) (k : String) : Bool := c.kind = .responses && (k = "choices" || k = "data")

/-- One member of an answer, of the `response` in an event, or of the event itself. `ids`: the
approval requests known so far, whose handles an `item_id` repeats. -/
def member (c : Call) (v : View) (ids : List String) (k : String) (x : Json) : Option Doc :=
  if k = "model" then some (.json (if v.model then .str c.route else line x))
  else if k = "id" ∨ k = "response_id" then some (.json (if v.id then .str c.id else line x))
  else if k = "usage" then some (.json (figures c.redact v x))
  else if k = "incomplete_details" then some (.json (tally c.redact x))
  else if factKeys.contains k then some (.json (fact c.redact x))
  else if foreign c k ∨ (holders.contains k ∧ x = .null) then some (.json .null)
  else if k = "part" then if isPart x then some (.json (part c.redact v x)) else none
  else if k = "item" then item c v x
  else if k = "output" then match x with
    | .arr _ => (allItems c v (items x)).map .arr
    | _ => none
  else if k = "choices" then match x with
    | .arr _ => if (items x).all isObject then some (.arr ((items x).map (choice c))) else none
    | _ => none
  else if k = "item_id" then
    if !v.itemIds ∨ x = .null then some (.json (line x))
    else if ids.contains (x.str?.getD "") then if c.native then handle (x.str?.getD "") else none
    else some (.json (.str (alias c.request (x.str?.getD ""))))
  else if k = "tools" ∨ k = "tool_choice" then some (.json (repeated c k))
  else some (.json x)

/-- One member of an answer, or of the `response` in an event. There `text` is the form that was asked for;
in an event it is the model's. -/
def stated (c : Call) (v : View) (ids : List String) (k : String) (x : Json) : Option Doc :=
  if echoKeys.contains k then some (.json (repeated c k)) else member c v ids k x

/-- An answer, or the `response` in an event. -/
def envelope (c : Call) (v : View) (ids : List String) (must : List String) (ms : Members) :
    Option (List (String × Doc)) :=
  each (stated c v ids) (shown v.fields must ms)

/-! ## Whole documents -/

/-- The approval requests of a document, by the provider's ids. -/
def approvals (ms : Members) : List String :=
  let direct := fun (ms : Members) =>
    (((get "item" ms).toList ++ ((get "output" ms).map items).getD []).filterMap members).filterMap fun i =>
      if isApproval i then some (getStr "id" i) else none
  direct ms ++ (((get "response" ms).bind members).map direct).getD []

/-- An event's object, or a whole answer (`event` false). -/
def frame (c : Call) (v : View) (ids : List String) (event : Bool) (ms : Members) : Option Doc :=
  let ids := approvals ms ++ ids
  (each (fun k x =>
      if k = "response" then match members x with
        | some r => (envelope c v ids frameKeys r).map .obj
        | none => if x = .null then some (.json .null) else none
      else if !event then stated c v ids k x
      else if fits k x then member c v ids k x
      else none)
    (shown v.fields (if event then eventKeys else frameKeys) ms)).map .obj

/-- What an external authorization hides of an answer whatever the hooks say. -/
def outside : View :=
  { model := true, fields := { deny := ["deployment", "provider", "system_fingerprint"] } }

def _root_.Spec.Edge.Call.view (c : Call) (event : Bool) : View :=
  match c.policy with
  | some p => if event then p.event else p.response
  | none => if c.guarded then outside else {}

/-- Nothing of an answer is to be changed. -/
def _root_.Spec.Edge.Call.plain (c : Call) : Bool := c.policy.isNone && !c.guarded && !c.native

/-- A provider's whole answer for the client, from its text and what `read` reads in it. -/
def answer (c : Call) (read : String → Option Json) (body : String) : Option (List Piece) :=
  if c.plain then some [.text body] else do
  let ms ← (read body).bind members
  let d ← frame c (c.view false) [] false ms
  pure (print "" d "")

end Impl.Edge
