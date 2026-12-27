import Impl.EndpointPolicy
import Impl.Edge.Session
import Impl.Edge.Request
import Impl.Edge.Policy
/-
Impl.Edge.Send: what the gateway reads of a client's request, and what a target is sent of it: the
core's translation, or the client's own Responses request to a Responses target, with the operator's
edits and none of the state only the gateway may read. Sealed values are opened by the host between
two calls (Impl.Edge.Request).
-/
namespace Impl.Edge
open Spec Spec.Edge

def refusal (status : Nat) (cls code message : String) : Reply :=
  (status, object [("error", object [("type", .str cls), ("code", if code = "" then .null else .str code),
    ("message", .str message)])])

/-! ## The caller -/

/-- Why a request of a caller authorized outside the gateway goes no further. `members`: its own
members, an array or an object standing as null. -/
def caller (members : Members) : Option Reply :=
  if !singleCandidate members then some (refusal 400 "invalid_request" "invalid_request" "Ambiguous request.")
  else if reservedField members then
    some (refusal 400 "reserved_field" "reserved_field" "A server-owned field cannot be supplied by the caller.")
  else none

/-! ## A conversation its client keeps

A Responses conversation the client keeps itself can go on at another provider. The answer ends with
a reasoning item of the gateway, the core's block of the answer, which names the provider account and
the model that wrote it. A provider does not get what it could not read: the blocks, and the
reasoning and the item ids of the answers it did not write. -/

def typeIs (t : String) (x : Json) : Bool := ((members x).map (getStr "type")).getD "" == t

def isBlock (x : Json) : Bool :=
  typeIs "reasoning" x && (((members x).map (getStr "encrypted_content")).getD "").startsWith blockHead

/-- The client says it keeps the conversation, or it sends back an answer that has a block. -/
def portable (raw : Members) : Bool :=
  get "store" raw = some (.bool false) || (((get "input" raw).map items).getD []).any isBlock

/-- The parts of a block. -/
def partsOf (read : String → Option Json) (x : Json) : List Json :=
  match ((members x).bind fun ms => behind blockHead (getStr "encrypted_content" ms)).bind read |>.bind members with
  | some b => ((get "parts" b).map items).getD []
  | none => []

/-- An item that is not inside an answer, nor among the tool outputs its client put between the
answer's items: a block, or a message that is not the assistant's. -/
def endsAnswer (x : Json) : Bool :=
  isBlock x || match members x with
    | some ms => (!isSet "type" ms || getStr "type" ms = "message") && getStr "role" ms ≠ "assistant"
    | none => true

/-- Where the answer that ends at `n`, with `calls` tool calls, begins. -/
def back (out : Array Json) : (calls n : Nat) → Nat
  | _, 0 => 0
  | 0, n => n
  | calls + 1, n + 1 => match out[n]? with
    | none => n + 1
    | some x => if endsAnswer x then n + 1 else back out (if typeIs "function_call" x then calls else calls + 1) n

/-- The answers of a conversation put back together: the core reads an answer as one run of items
that ends with its block, but a client may send the output of a tool right after its call. Those
outputs go behind the block, which tells how many calls it has. -/
def gather (read : String → Option Json) (xs : List Json) : List Json :=
  (xs.foldl (fun out x =>
    if isBlock x then
      let n := back out ((partsOf read x).countP (typeIs "tool_call")) out.size
      let answer := out.extract n out.size
      let outputs := answer.filter (typeIs "function_call_output")
      (out.shrink n ++ answer.filter (!typeIs "function_call_output" ·)).push x ++ outputs
    else out.push x) #[]).toList

/-! ## The client's request -/

/-- What is read of a Responses request: its chat form, or why it has none and what the router may
read of it. -/
structure ReadIn where
  chat : Except Reply Json
  view : Option Json := none
  hints : Members := []
  portable : Bool := false

def chatOf (request : Members) : Except Reply Json :=
  match Impl.run (.responsesRead (object request)) with
  | .chatRequest j => .ok j
  | .error e => .error (e.status, Client.errorJson e)
  | _ => .error (refusal 500 "gateway" "internal_error" "The gateway could not answer this request.")

/-- What the router reads of a request without a chat form (a built-in tool, a stored conversation):
the chat form of the members that have one, and the tools as the client sent them. -/
def viewOfRequest (ms : Members) : Option Json :=
  let kept := ms.filter fun m => ["model", "instructions", "input", "max_output_tokens", "stream"].contains m.1
  let kept := onMember "input" (fun x => match x with
    | .arr _ => array ((items x).filter fun i =>
        ["", "message", "function_call", "function_call_output", "reasoning"].contains (((members i).map (getStr "type")).getD ""))
    | _ => x) kept
  let effort := match (within "reasoning" ms).bind (get "effort") with
    | some e => [("reasoning", object [("effort", e)])]
    | none => []
  match chatOf (kept ++ effort) with
  | .ok j => match get "tools" ms, members j with
    | some ts, some c => some (object ((c.filter (·.1 ≠ "tools")) ++ [("tools", ts)]))
    | _, _ => some j
  | .error _ => none

/-- `provider`: the client's choice of one, for the router alone. -/
def readResponses (read : String → Option Json) (raw : Members) : ReadIn :=
  let input := onMember "input" (fun x => match x with
    | .arr _ => array ((gather read (items x)).filter fun i =>
        !(typeIs "reasoning" i && (((members i).map (getStr "encrypted_content")).getD "").startsWith nativeHead))
    | _ => x) (raw.filter (·.1 ≠ "provider"))
  let routed := fun (j : Json) => match get "provider" raw, members j with
    | some p, some c => object ((c.filter (·.1 ≠ "provider")) ++ [("provider", p)])
    | _, _ => j
  let chat := chatOf input
  { chat := chat.map routed
    view := match chat with | .ok _ => none | .error _ => (viewOfRequest input).map routed
    -- These have no place in the chat form.
    hints := raw.filter fun m => ["prompt_cache_retention", "prompt_cache_key"].contains m.1 && m.2 ≠ .null
    portable := portable raw }

/-! ## What a target is sent -/

inductive Way where
  /-- The core's translation of the chat form. -/
  | translate
  /-- The client's own Responses request. -/
  | pass
  /-- The same, to a provider that keeps no state: its reasoning items come back sealed. -/
  | native
  deriving DecidableEq

/-- `kept`: the gateway keeps the conversation; `readable`: the request has a chat form; `carried`:
its client keeps the conversation; `own`: the deployment has native history. Two settings are the
core's to carry out: a moving instruction, and the reasoning of another provider sent as text. -/
def wayOf (kind : Kind) (dialect : Dialect) (p : Profile) (kept readable carried own : Bool) : Way :=
  if kind = .chat ∨ kept ∨ dialect ≠ .responses then .translate
  else if own then .native
  else if p.requestTail ∨ (p.foreignReasoning ≠ .drop ∧ readable ∧ carried) then .translate
  else .pass

inductive Sent where
  | request (path : String) (body : Json)
  /-- The client's answer: nothing is sent. -/
  | refused (r : Reply)
  /-- The host opens these and asks again. -/
  | opens (ss : List Sealed)

/-- One request to one target. -/
structure Ask where
  call : Call
  handle : Handle
  profile : Profile
  pin : Option Spec.EndpointPolicy.Pin := none
  dialect : Dialect
  stream : Bool := false
  state : String := ""
  time : Nat := 0
  /-- The caller's authenticated values. -/
  who : Source → Option String := fun _ => none
  hints : Members := []

def broken : Sent := .refused (refusal 500 "gateway" "internal_error" "The gateway could not answer this request.")

/-- The body with the client's own options its translation has no place for, then the operator's edits. -/
def Ask.finish (a : Ask) (path : String) (body : Json) : Sent :=
  let own := if a.dialect = .responses then a.hints.map fun m => (⟨m.1, .add m.2⟩ : Edit) else []
  let edits := own ++ (a.call.policy.map (·.request)).getD []
  if edits.isEmpty ∨ (a.dialect ≠ .chat ∧ a.dialect ≠ .responses) then .request path body
  else match (members body).bind (applyEdits (a.dialect = .responses) a.who edits) with
    | some ms => .request path (object ms)
    | none => broken

/-- The core's translation of the chat request. -/
def Ask.translated (a : Ask) (request : Json) : Sent :=
  match Impl.EndpointPolicy.attach a.pin (Impl.run (.chatRoutedH a.handle a.profile request)) with
  | .request r => a.finish r.path r.body
  | .client r => .refused (r.status, r.body)
  | _ => broken

/-- A request without a chat form at a target that needs one: the reader's error, with a code that
says so. -/
def unsupported (e : Reply) : Reply :=
  (e.1, match members e.2 with
    | some ms => object (onMember "error" (fun x => match members x with
        | some i => if isSet "code" i then x else
            object ((i.filter (·.1 ≠ "code")) ++ [("code", .str "unsupported_for_target")])
        | none => x) ms)
    | none => e.2)

def userSays (text : String) : Json := object [("role", .str "user"), ("content", .str text)]

/-- Whether the target reads the reasoning whose seal is `mark`. The core decides: it is asked for the
request to the target of a conversation with one answer sealed so. -/
def Ask.reads (a : Ask) (mark : Members) : Bool :=
  let text := "reasoning-of-the-probe"
  let maker := ["module", "issuer", "account", "model", "model_family"].map fun k => (k, (get k mark).getD .null)
  let base := object [("model", .str a.call.route), ("messages", array [userSays "probe"])]
  let answer := object [("id", .str "r"), ("object", .str "response"), ("status", .str "completed"), ("model", .str "m"),
    ("output", array [
      object [("id", .str "rs"), ("type", .str "reasoning"), ("summary", .arr .nil), ("encrypted_content", .str text)],
      object [("id", .str "m"), ("type", .str "message"), ("role", .str "assistant"), ("status", .str "completed"),
        ("content", array [object [("type", .str "output_text"), ("text", .str "a"), ("annotations", .arr .nil)]])]]),
    ("usage", object [("input_tokens", .nat 1), ("output_tokens", .nat 1), ("total_tokens", .nat 2)])]
  let reply := replyOf (Impl.run (.replyRoutedH a.handle a.profile base ⟨a.call.id, a.time⟩ (.body answer) a.state))
  match messageOf reply.2 with
  | none => false
  | some m =>
    let made := onMember "provant" (fun b => match members b with
      | some b => object (onMember "parts" (fun ps => array ((items ps).map fun p => match members p with
          | some p => object (onMember "seal" (fun s => match members s with
              | some s => object ((s.filter fun x => !(maker.map (·.1)).contains x.1) ++ maker)
              | none => s) p)
          | none => p)) b)
      | none => b) m
    let request := object [("model", .str a.call.route), ("messages", array [userSays "probe", object made, userSays "probe"])]
    match Impl.run (.chatRoutedH a.handle a.profile request) with
    | .request r => (Impl.Json.run "" [.val r.body]).contains text
    | _ => false

/-- The items of an answer the target did not write. -/
def bare (answer : List Json) : List Json :=
  (answer.filter (!typeIs "reasoning" ·)).map fun x => match members x with
    | some ms => object (ms.filter (·.1 ≠ "id"))
    | none => x

/-- What is read of a conversation so far: the items sent, the answer being read (the last item
first), and the makers asked about. -/
structure Carry where
  out : Array Json := #[]
  answer : List Json := []
  known : List (String × Bool) := []

/-- The next item. A block ends the answer it was made of, and stays here: the answer goes on whole to
a target that reads its reasoning, bare to another. -/
def Ask.carry (a : Ask) (read : String → Option Json) (s : Carry) (x : Json) : Carry :=
  if !endsAnswer x then { s with answer := x :: s.answer }
  else if !isBlock x then { s with out := (s.out ++ s.answer.reverse.toArray).push x, answer := [] }
  else
    let mark := (partsOf read x).findSome? fun p => (members p).bind (within "seal")
    let key := (mark.map fun s => canon (object (s.filter fun m =>
      ["module", "issuer", "account", "model", "model_family"].contains m.1))).getD ""
    let own := match mark, s.known.lookup key with
      | none, _ => false
      | some _, some own => own
      | some m, none => a.reads m
    { out := s.out ++ (if own then s.answer.reverse else bare s.answer.reverse).toArray, known := (key, own) :: s.known }

/-- The items of a conversation as the target can read them. -/
def Ask.carried (a : Ask) (read : String → Option Json) (xs : List Json) : List Json :=
  let s := (gather read xs).foldl (a.carry read) {}
  s.out.toList ++ s.answer.reverse

/-- The client's own Responses request, to the path and the upstream model the core names. -/
def Ask.passed (a : Ask) (read : String → Option Json) (native : Bool) (raw : Members)
    (opened : Option (List (Option String))) : Sent :=
  let probe := object [("model", .str a.call.route), ("max_tokens", .nat 1), ("messages", array [userSays "probe"])]
  match Impl.run (.chatRoutedH a.handle a.profile probe) with
  | .client r => .refused (r.status, r.body)
  | .request r =>
    let body := passBody (getStr "model" ((members r.body).getD [])) raw
    if native then
      let aliases := (a.call.view false).itemIds
      let slots := nativeSlots aliases body
      if opened.isNone ∧ !slots.isEmpty then .opens slots
      else match nativePrepare aliases body (opened.getD []) read with
        | some body => a.finish r.path (object body)
        | none => .refused (refusal 400 "invalid_request_error" "unsupported_for_target"
            "Native reasoning history requires stateless Responses input without provider references or private fields.")
    else if a.call.policy.isSome ∧ ((a.call.view false).itemIds ∨ ((a.call.view a.stream).id ∧ !portable raw)) then
      .refused (refusal 400 "unsupported_for_target" "unsupported_for_target"
        "Public IDs require stateless responses; item aliases require sealed history.")
    else if portable raw then
      a.finish r.path (object (onMember "input" (fun x => match x with
        | .arr _ => array (a.carried read (items x))
        | _ => x) body))
    else a.finish r.path (object body)
  | _ => broken

end Impl.Edge
