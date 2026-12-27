import Impl.Edge.Send
import Impl.Edge.Keep
import Impl.Edge.Access
import Impl.Edge.Seals
/-
The JSON of the public edge (Impl/Edge/*), for both hosts of the core: the binary `app` (Main.lean)
and the library (corelib/Glue.lean). Trusted, outside the proof, as their readers and printers are.

load       {..., "edge": {"hooks": {...}?, "external": b, "secrets": [s], "places": [s]}?}
CALL       {"kind": "chat" | "responses", "route": s, "request_id": s, "id": s, "guarded": b?, "native": b?,
            "quiet": b?, "echo": {"tools": any?, "tool_choice": any?, "text": any?}?}
PIECES     [s | ["route" | "native" | "handle", aad, plain]]: a text, or a text the host seals and
           writes in base64url
KEEP       {"id": s, "account": s, "replay": b?, "aloud": b?}: a conversation the gateway keeps
TURN       {"answer": {...}, "block": ...?}: what the host stores of it
FAILURE    {"class": s, "message": s, "code": s, "seen": n, "status": n, "counts": b|null, "named": s}

keep_h     {"kind": "chat" | "responses" | "embeddings", "kept": b?, "replay": REPLAY?, "parents": [s]?,
            "replays": [s]?, "credentials": n?, "users": n?, "clear": b?, "request": {...}}
           {"taken": {"kept": b, "head": s, "parent": s, "replay": REPLAY}?}: none: refused
           kept: the route keeps conversations; replay: the one its operator allows; parents, replays:
           the values of the two headers; credentials, users: how many came in headers; clear: the body
           can be read in one way only; head: what the id of the new turn starts with, empty: it is not
           stored. When the route keeps none, "request" needs only its "previous_response_id"
resume_h   {"kind": "chat" | "responses", "replay": REPLAY?, "parent": s, "turns": [{"input": [...],
            "answer": {...}, "source": s, "block": {...}?}], "request": {...}, "instructions": ...?}
           {"status": "hit" | "new", "messages": [...], "input": [...], "conditions": {...}?, "thread": THREAD}
           | {"status": "miss" | "mismatch" | "invalid"}: refused
           turns: up to the parent, the first one first; request: in its chat form; input, conditions:
           stored with the answer
bind_h     {"deployment": s, "account": s, "source": s, "thread": THREAD}
           {"bound": BOUND?}: none: the conversation cannot go on at this target
REPLAY     "private" | "reasoning", or empty: none
THREAD     {"owner": s, "echo": b?}
BOUND      {"account": s, "foreign": b}: a member of send_h, of answer_h and of a stream session's first
           line, whose deployment is then the one of this conversation

answer_h   {"call": CALL, "deployment": s, "request": {...}, "state": s, "time": n, "status": n, "body": s,
            "passes": b?, "keeps": b?, "keep": KEEP?, "bound": BOUND?}
           {"status": n, "body": PIECES, "hide": [s], "turn": TURN?} | {"lost": FAILURE}
fault_h    {"call": CALL, "status": n, "fault": F, "body": s?}            FAILURE
           F: unauthorized, unreachable, timeout, reset, too_large, status, malformed
failure_h  {"call": CALL, "last": FAILURE?, "unsure": b?, "status": n?, "body": {...}?}
           {"status": n, "body": {...}, "ruled": b, "hide": [s]}
caller     {"kind": "chat" | "responses" | ..., "known": b, "clear": b, "headers": [s], "members": {...}}
           {"refused": REPLY?}: a request of a caller authorized outside the gateway, before anyone is
           asked about it. known: its model is a route; clear: the body can be read in one way only;
           headers: the name of each header line, in lower case; members: the request's own, an array
           or an object as null
token      {"issuer": s, "audience": s?, "now": n, "claims": any} {"holds": b}: of a token whose
           signature was checked; claims: null when they cannot be read in one way only
principal  {"model": s, "status": n, "answer": any, "issuer": s, "scope": [s]?}
           {"user": s, "account": s, "attributes": {k: s}, "labels": [[k, s]], "scope": [s]} |
           {"refused": REPLY}: what the authority says of the caller; status: 0 when no answer came;
           scope: the attributes callers are told apart by, answered with the texts to take a digest of
read       {"request": {...}, "responses": b, "guarded": b, "opened": [s | null]?}
           {"open": SEALED} | {"refused": REPLY} |
           {"raw": {...}?, "chat": {...}?, "error": REPLY?, "view": {...}?, "hints": {...}, "portable": b}
           raw: the request with its state open, when it had any
way_h      {"call": CALL, "deployment": s, "kept": b, "readable": b, "portable": b}
           {"way": "translate" | "pass" | "native"}
send_h     {"call": CALL, "deployment": s, "way": WAY, "request": {...}, "error": REPLY?, "hints": {...}?,
            "streamed": b, "state": s, "time": n, "who": {"user": s, "account": s, "attributes": {k: s}}?,
            "opened": [s | null]?, "bound": BOUND?}
           "<path>\n<body>": sent as it is | "<status>\n<body>": the client's answer | {"open": SEALED}
REPLY      {"status": n, "body": {...}}
SEALED     [["route" | "native", aad, text]]: opened by the host, each to its plain text or null
error_h    {"status": n, "body": s}                                       {...}: the error body
error      {"status": n, "body": s, "secrets": [s]}                       the same with no configuration

A stream session's first line with "edge": {"call": CALL, "passes": b?, "keeps": b?, "keep": KEEP?,
"cap": n, "line_cap": n} has its public side: each line is answered {"out": PIECES, "hide": [s]?,
"lost": FAILURE?, "over": "clean" | "cut" | "too_large", "why": END?, "turn": TURN?}, END: clean, cut,
too_large, malformed, failed, refused; "hide" comes with the first pieces. The provider's last event
answers "over" itself: the host need not wait for the end of the connection. "over": "cut" with "why":
"clean": the connection broke after a closing event that is not the last. Its lines:
{"bytes": base64}, {"end": "clean" | F}, {"settled": "booked" | "nothing" | "failed"}, {"report": ...}.
-/
namespace EdgeGlue
open Spec Spec.Edge Impl.Edge

/-- The public edge of a configuration. -/
structure Loaded where
  policies : List (String × Policy) := []
  redact : Redact := {}
  external : Bool := false
  /-- The deployments with native history. -/
  native : List String := []

def strings (j : Json) (k : String) : Option (List String) :=
  match j.field? k with
  | none => some []
  | some x => (items x).mapM Json.str?

/-- A deployment with native history: its provider keeps no state, so nothing about it may be loose. -/
def nativeWhy (config d : Json) : Option String :=
  let p := ((config.field? "providers").bind (·.field? ((d.getStr "provider").getD ""))).getD .null
  let set := fun k => (d.getStr k).getD "" ≠ ""
  if !((p.getStr "module").getD "").startsWith "responses/" then some "requires a Responses provider"
  else if !(set "issuer" && set "name" && set "model") then some "requires a nonempty issuer, name and model"
  else if d.getBool "request_tail" = some true then some "cannot be combined with request_tail"
  else if (d.field? "foreign_reasoning").any (· ≠ .str "drop") then
    some "requires foreign_reasoning to be drop or omitted"
  else if d.getBool "account_bound" = some false || (d.field? "model_rule").any (· ≠ .str "exact") then
    some "requires account_bound true and model_rule exact if specified"
  else none

def nativeOf (config : Json) : Except String (List String) :=
  (((config.field? "deployments").map items).getD []).zipIdx.foldlM (fun out (d, i) =>
    if d.field? "reasoning_history" ≠ some (.str "native") then .ok out
    else match nativeWhy config d with
      | some why => .error ("config.deployments[" ++ toString i ++ "].reasoning_history: native " ++ why)
      | none => .ok (((d.getStr "provider").getD "" ++ "/" ++ (d.getStr "name").getD "") :: out)) []

/-- The edge of a `load`, or why it is refused. -/
def loadOf (j : Json) : Except String Loaded := do
  let some e := j.field? "edge" | return {}
  let native ← nativeOf ((j.field? "config").getD .null)
  let some secrets := strings e "secrets" | throw "edge.secrets"
  let some places := strings e "places" | throw "edge.places"
  let external := (e.getBool "external").getD false
  let redact := redact secrets places
  let routes := (((j.field? "config").bind (·.field? "routes")).bind members).getD []
  let policies ← match e.field? "hooks" with
    | none => pure []
    | some h => Impl.Edge.policies redact external (routes.map (·.1)) h
  return { policies, redact, external, native }

def callOf (e : Loaded) (j : Json) : Option Call := do
  let c ← j.field? "call"
  let route := (c.getStr "route").getD ""
  pure {
    kind := if c.getStr "kind" = some "responses" then .responses else .chat
    route, request := (c.getStr "request_id").getD "", id := (c.getStr "id").getD ""
    guarded := (c.getBool "guarded").getD false, native := (c.getBool "native").getD false
    quiet := (c.getBool "quiet").getD false
    echo := ((c.field? "echo").bind members).getD []
    policy := e.policies.lookup route, redact := e.redact }

def keyName : Key → String
  | .route => "route"
  | .native => "native"
  | .handle => "handle"

def piecesJ (ps : List Piece) : Json :=
  array (ps.map fun
    | .text s => .str s
    | .seal k aad plain => array [.str (keyName k), .str aad, .str plain])

def failureJ (f : Failure) : Json :=
  object [("class", .str f.cls), ("message", .str f.message), ("code", .str f.code), ("seen", .nat f.seen),
    ("status", .nat f.status), ("counts", (f.counts.map Json.bool).getD .null), ("named", .str f.named)]

def failureOf (j : Json) : Option Failure := do
  pure ⟨← j.getStr "class", ← j.getStr "message", ← j.getStr "code", ← j.getNat "seen", ← j.getNat "status",
    j.getBool "counts", ← j.getStr "named"⟩

def endName : End → String
  | .clean => "clean"
  | .cut => "cut"
  | .tooLarge => "too_large"
  | .malformed => "malformed"
  | .failed => "failed"
  | .refused => "refused"

def hidden (c : Call) (event : Bool) : List (String × Json) :=
  match (c.view event).headers with
  | [] => []
  | hs => [("hide", array (hs.map .str))]

def faultOf (name : String) (body : Option String) : Option Fault :=
  match name with
  | "unauthorized" => some .unauthorized
  | "unreachable" => some .unreachable
  | "timeout" => some .timeout
  | "reset" => some .reset
  | "too_large" => some .tooLarge
  | "gone" => some .gone
  | "status" => some (.status (body.getD ""))
  | "malformed" => some .malformed
  | _ => none

def keepOf (j : Json) : Option Keep :=
  (j.field? "keep").map fun k =>
    { id := (k.getStr "id").getD "", account := (k.getStr "account").getD "",
      replay := (k.getBool "replay").getD false, aloud := (k.getBool "aloud").getD false }

def turnJ (t : Option Saved) : List (String × Json) :=
  t.toList.map fun t => ("turn", object (("answer", object t.answer) :: (t.block.map (("block", ·))).toList))

/-- An error body in the one shape. -/
def errorText (r : Redact) (read : String → Option Json) (status : Nat) (body : String) : Json :=
  shapeError r status (read body) (body.trimAscii.toString ≠ "")

/-! ## Requests -/

def replyJ (r : Impl.Edge.Reply) : Json := object [("status", .nat r.1), ("body", r.2)]

def replyIn (j : Json) : Option Impl.Edge.Reply := do pure (← j.getNat "status", ← j.field? "body")

def sealedJ (ss : List Impl.Edge.Sealed) : Json :=
  object [("open", array (ss.map fun s => array [.str (keyName s.key), .str s.aad, .str s.text]))]

/-- What the host opened: a text, or null. -/
def openedOf (j : Json) : Option (List (Option String)) := (j.field? "opened").map fun x => (items x).map Json.str?

/-- A refusal for state that is not the caller's. -/
def foreign : Impl.Edge.Reply :=
  refusal 400 "invalid_request" "invalid_request" "invalid input or unavailable conversation"

def readOf (read : String → Option Json) (j : Json) : Option Json := do
  let request ← (j.field? "request").bind members
  let responses := (j.getBool "responses").getD false
  let opened := openedOf j
  let guarded := (j.getBool "guarded").getD false
  let slots := if guarded then stateSlots request else some []
  match slots with
  | none => pure (object [("refused", replyJ foreign)])
  | some slots =>
    if opened.isNone && !slots.isEmpty then return sealedJ slots
    match (if slots.isEmpty then some request else stateOpen request (opened.getD []) read) with
    | none => pure (object [("refused", replyJ foreign)])
    | some request =>
      let raw := if slots.isEmpty then [] else [("raw", object request)]
      if !responses then pure (object raw)
      else
        let r := readResponses read request
        pure (object (raw ++ (match r.chat with
            | .ok chat => [("chat", chat)]
            | .error e => ("error", replyJ e) :: (r.view.map (("view", ·))).toList)
          ++ [("hints", object r.hints), ("portable", .bool r.portable)]))

def dialectAt (h : Handle) (deployment : String) : Option Dialect :=
  match Impl.run (.dialectOfH h deployment) with
  | .dialect d => some d
  | _ => none

def wayName : Way → String
  | .translate => "translate"
  | .pass => "pass"
  | .native => "native"

/-- The profile the deployment is sent with: bound, when its conversation is kept. -/
def profileAt (c : Config) (j : Json) : Option Profile := do
  let (d, p, m) ← c.info (← j.getStr "deployment")
  let d ← match j.field? "bound" with
    | none => some d
    | some b => do pure (Bound.deployment ⟨← b.getStr "account", ← b.getBool "foreign"⟩ d)
  pure (profileOf d p m)

def whoOf (j : Json) : Source → Option String :=
  match j.field? "who" with
  | none => fun _ => none
  | some w => identityOf ((w.getStr "user").getD "") ((w.getStr "account").getD "")
      ((((w.field? "attributes").bind members).getD []).filterMap fun m => m.2.str?.map (m.1, ·)) true

def sendOf (e : Loaded) (h : Handle) (pin : String → Option Spec.EndpointPolicy.Pin) (read : String → Option Json)
    (j : Json) : Option Sent := do
  let deployment ← j.getStr "deployment"
  let request ← j.field? "request"
  let a : Ask := {
    call := ← callOf e j, handle := h, profile := ← profileAt h.config j, pin := pin deployment
    dialect := ← dialectAt h deployment, stream := (j.getBool "streamed").getD false
    state := (j.getStr "state").getD "", time := (j.getNat "time").getD 0, who := whoOf j
    hints := ((j.field? "hints").bind members).getD [] }
  match ← j.getStr "way" with
  | "translate" => match (j.field? "error").bind replyIn with
    | some r => pure (.refused (unsupported r))
    | none => pure (a.translated request)
  | "pass" => do pure (a.passed read false (← members request) none)
  | "native" => do pure (a.passed read true (← members request) (openedOf j))
  | _ => none

/-! ## Kept conversations -/

def replayOf (j : Json) : Option Replay :=
  match j.getStr "replay" with
  | some "private" => some .silent
  | some "reasoning" => some .aloud
  | _ => none

def replayName : Option Replay → String
  | none => ""
  | some .silent => "private"
  | some .aloud => "reasoning"

def kindOf (j : Json) : Option Kind :=
  match j.getStr "kind" with
  | some "chat" => some .chat
  | some "responses" => some .responses
  | _ => none

def takenOf (j : Json) : Option Json := do
  let a : Asked := {
    kind := kindOf j, kept := (j.getBool "kept").getD false, replay := replayOf j
    parents := ← strings j "parents", replays := ← strings j "replays"
    credentials := (j.getNat "credentials").getD 0, users := (j.getNat "users").getD 0
    clear := (j.getBool "clear").getD false, request := ← (j.field? "request").bind members }
  pure (object (a.taken.toList.map fun t => ("taken", object
    [("kept", .bool t.kept), ("head", .str t.head), ("parent", .str t.parent),
     ("replay", .str (replayName t.replay))])))

def resumeOf (j : Json) : Option Json := do
  let q : Course := {
    kind := ← kindOf j, replay := replayOf j, parent := ← j.getStr "parent", turns := ← j.getArr "turns"
    request := ← (j.field? "request").bind members, instructions := j.field? "instructions" }
  let r := q.resume
  pure (object (("status", .str (r.status (q.parent ≠ ""))) :: match r with
    | .on messages input conditions t =>
      [("messages", array messages), ("input", array input)] ++ (conditions.map (("conditions", object ·))).toList ++
        [("thread", object (("owner", .str t.owner) :: (t.echo.map (("echo", .bool ·))).toList))]
    | _ => []))

def boundOf (h : Handle) (j : Json) : Option Json := do
  let p := (← h.config.target? (← j.getStr "deployment")).profile
  let t ← j.field? "thread"
  let t : Thread := { owner := ← t.getStr "owner", echo := t.getBool "echo" }
  let b := t.bound p.foreignReasoning (← j.getStr "account") (← j.getStr "source")
  pure (object (b.toList.map fun b => ("bound", object [("account", .str b.account), ("foreign", .bool b.foreign)])))

/-- The commands of a loaded configuration. `pin`: the endpoint policy of a deployment; `print`: the
host's printer. -/
def answer (e : Loaded) (h : Handle) (pin : String → Option Spec.EndpointPolicy.Pin) (read : String → Option Json)
    (print : Json → String) (cmd : String) (j : Json) : Option String :=
  match cmd with
  | "keep_h" => (takenOf j).map print
  | "resume_h" => (resumeOf j).map print
  | "bind_h" => (boundOf h j).map print
  | "send_h" => do
    match ← sendOf e h pin read j with
    | .request path body => pure (path ++ "\n" ++ print body)
    | .refused r => pure (toString r.1 ++ "\n" ++ print r.2)
    | .opens ss => pure (print (sealedJ ss))
  | "way_h" => do
    let deployment ← j.getStr "deployment"
    let c ← callOf e j
    let way := wayOf c.kind (← dialectAt h deployment) (← h.config.target? deployment).profile
      ((j.getBool "kept").getD false) ((j.getBool "readable").getD false) ((j.getBool "portable").getD false)
      (e.native.contains deployment)
    pure (print (object [("way", .str (wayName way))]))
  | "answer_h" => do
    let c ← callOf e j
    let passes := (j.getBool "passes").getD false
    let t : Translate := match profileAt h.config j with
      | some p => translate h p ((j.field? "request").getD .null) ⟨c.id, (j.getNat "time").getD 0⟩
          ((j.getStr "state").getD "") (c.kind = .responses)
      | none => ⟨fun _ => (500, .null), none⟩
    match whole c read t passes ((j.getBool "keeps").getD false) (keepOf j) (← j.getNat "status") (← j.getStr "body") with
    | .shown status text saved =>
      pure (print (object ([("status", .nat status), ("body", piecesJ text)] ++ hidden c false ++ turnJ saved)))
    | .lost f => pure (print (object [("lost", failureJ f)]))
  | "fault_h" => do
    let c ← callOf e j
    let f ← faultOf (← j.getStr "fault") (j.getStr "body")
    pure (print (failureJ (attempt c read ((j.getNat "status").getD 0) f)))
  | "failure_h" => do
    let c ← callOf e j
    let last := (j.field? "last").bind failureOf
    let (status, body) := failed c last ((j.getBool "unsure").getD false) ((j.getNat "status").getD 502)
      ((j.field? "body").getD .null)
    let ruled := (last.bind (rule c.policy ·.status)).isSome
    pure (print (object ([("status", .nat status), ("body", body), ("ruled", .bool ruled)] ++
      (if last.isSome then hidden c false else []))))
  | "error_h" => do pure (print (errorText e.redact read (← j.getNat "status") (← j.getStr "body")))
  | _ => none

def principalText (j : Json) : Option Json := do
  match admitted (← j.getStr "model") (← j.getNat "status") (j.field? "answer") with
  | .error r => pure (object [("refused", replyJ r)])
  | .ok p => pure (object [("user", .str p.user), ("account", .str p.account),
      ("attributes", object (p.attributes.map fun a => (a.1, .str a.2))),
      ("labels", array (p.labels.map fun l => array [.str l.1, .str l.2])),
      ("scope", array ((p.scope (← j.getStr "issuer") (← strings j "scope")).map .str))])

/-- The commands that need no configuration. -/
def plain (read : String → Option Json) (cmd : String) (j : Json) : Option Json :=
  match cmd with
  | "caller" => do
    let a : Arrival := {
      kind := kindOf j, known := (j.getBool "known").getD false, clear := (j.getBool "clear").getD false
      headers := ← strings j "headers", members := ← (j.field? "members").bind members }
    pure (object ((arrival a).toList.map fun r => ("refused", replyJ r)))
  | "token" => do
    let i : Issuer := { name := ← j.getStr "issuer", audience := (j.getStr "audience").getD "" }
    pure (object [("holds", .bool (holds i (← j.getNat "now") (((j.field? "claims").bind members).getD [])))])
  | "principal" => principalText j
  | "read" => readOf read j
  | "error" => do pure (errorText (redact (← strings j "secrets") []) read (← j.getNat "status") (← j.getStr "body"))
  | _ => none

/-! ## Streams -/

/-- The public side of a stream session, from its first line. -/
def streamOf (e : Loaded) (j : Json) : Option Stream := do
  let x ← j.field? "edge"
  pure { call := ← callOf e x, passes := (x.getBool "passes").getD false, keeps := (x.getBool "keeps").getD false,
         turn := (keepOf x).map (·, {}), cap := (x.getNat "cap").getD 0, lineCap := ← x.getNat "line_cap" }

inductive Line where
  | bytes (b : ByteArray)
  | ended (cause : Option Fault)
  | settled (c : Charge)

def lineOf (bytesOf : String → Option ByteArray) (j : Json) : Option Line :=
  match j.getStr "bytes", j.getStr "end", j.getStr "settled" with
  | some b, _, _ => (bytesOf b).map .bytes
  | _, some "clean", _ => some (.ended none)
  | _, some f, _ => (faultOf f none).map fun f => .ended (some f)
  | _, _, some "booked" => some (.settled .booked)
  | _, _, some "nothing" => some (.settled .nothing)
  | _, _, some "failed" => some (.settled .failed)
  | _, _, _ => none

/-- What a line of the session is answered. `was`: the client's answer had begun before it. -/
def stepJ (was : Bool) (s : Stream) : Json :=
  object ([("out", piecesJ s.out.toList)]
    ++ (if !was && s.started then hidden s.call true else [])
    ++ (match s.lost with | some f => [("lost", failureJ f)] | none => [])
    ++ (match s.over with
      | some e => [("over", .str (if s.complete then "clean" else if e = .tooLarge then "too_large" else "cut")),
          ("why", .str (endName e))]
      | none => [])
    ++ turnJ s.saved)

/-- A line of the session: its new state and its answer. -/
def step (read : String → Option Json) (v : Live StreamState) (l : Line) : Live StreamState × Json :=
  let was := v.pub.started
  let v := match l with
    | .bytes b => v.bytes session read b
    | .ended cause => v.finish session read cause
    | .settled c => v.settled c
  let j := stepJ was v.pub
  (v, j)

/-- A stream session as the host holds it: the core's alone, or with its public side. -/
inductive Open where
  | core (st : StreamState)
  | edge (v : Live StreamState)

/-- The core's state, for its report. -/
def Open.report : Open → StreamState
  | .core st => st
  | .edge v => v.core

/-- The public side a first line asks for, on the core's session just opened. -/
def openOf (e : Loaded) (j : Json) (st : StreamState) : Option Open :=
  match j.field? "edge" with
  | none => some (.core st)
  | some _ => (streamOf e j).map fun s => .edge ⟨st, s⟩

end EdgeGlue
