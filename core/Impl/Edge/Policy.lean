import Impl.Edge.Event
/-
Impl.Edge.Policy: the operator's hooks, read once when the configuration is loaded. What a hook may
change is a list here, not what it may not: an unknown member is refused.
-/
namespace Impl.Edge
open Spec Spec.Edge

abbrev Read := Except String

def need (why : String) : Option α → Read α
  | some a => .ok a
  | none => .error why

def check (ok : Bool) (why : String) : Read Unit := if ok then .ok () else .error why

/-- An object with no member but those of `allowed`. -/
def only (allowed : List String) (why : String) (j : Option Json) : Read Members := do
  let ms ← need why (j.bind members)
  check (ms.all fun m => allowed.contains m.1) why
  pure ms

/-- `[a-zA-Z_][a-zA-Z0-9_-]{0,95}`. -/
def fieldName (s : String) : Bool :=
  match s.toList with
  | c :: t => (c.isAlpha || c = '_') && t.length ≤ 95 && t.all fun c => c.isAlphanum || c = '_' || c = '-'
  | [] => false

/-- A list of 1 to 128 names, none twice. -/
def names (ok : String → Bool) (k : String) (ms : Members) : Read (Option (List String)) :=
  match get k ms with
  | none => .ok none
  | some x => do
    let why := k ++ ": expected 1 to 128 names, none twice"
    let ns ← need why (match x with | .arr _ => (items x).mapM Json.str? | _ => none)
    check (!ns.isEmpty && ns.length ≤ 128 && ns.all ok && decide ns.Nodup) why
    pure (some ns)

/-! ## Request hooks -/

/-- The options a hook may write: none that routes, meters, names a caller's content or its tools. -/
def editable : List String :=
  ["prompt_cache_key", "prompt_cache_retention", "safety_identifier", "metadata", "temperature", "top_p",
   "frequency_penalty", "presence_penalty", "seed", "parallel_tool_calls", "reasoning_effort", "verbosity"]

/-- `[A-Za-z0-9_.:-]{1,64}`. -/
def labelName (s : String) : Bool :=
  s ≠ "" && s.utf8ByteSize ≤ 64 && s.all fun c => c.isAlphanum || c = '_' || c = '.' || c = ':' || c = '-'

def sourceOf (s : String) : Option Source :=
  if s = "user" then some .user else if s = "account" then some .account
  else (behind "attributes." s).bind fun n => if labelName n then some (.attribute n) else none

/-- A value an option may be set to. The caller's identity is never a literal. -/
def literal (key : String) (v : Json) : Bool :=
  if key = "safety_identifier" then false
  else if key = "metadata" then match members v with
    | some ms => ms.all fun m => fieldName m.1 && m.2.str?.isSome
    | none => false
  else if ["temperature", "top_p", "frequency_penalty", "presence_penalty", "seed"].contains key then
    match v with | .num _ _ => true | _ => false
  else if key = "parallel_tool_calls" then v.bool?.isSome
  else (v.str?.getD "") ≠ ""

def editOf (r : Redact) (external : Bool) (set : Bool) (key : String) (v : Json) : Read Edit := do
  check (editable.contains key) "on_request: field not writable"
  match (if key = "metadata" then none else members v) with
  | some src =>
    let why := "on_request: invalid trusted source or destination"
    check (external && set && ["prompt_cache_key", "safety_identifier"].contains key
      && src.all fun m => ["from", "fallback"].contains m.1) why
    let source ← need why (sourceOf (getStr "from" src))
    let fallback ← match get "fallback" src with
      | none => pure none
      | some _ => some <$> need why (sourceOf (getStr "fallback" src))
    pure ⟨key, .identity source fallback⟩
  | none =>
    check (literal key v && publicLiteral r v) "on_request: invalid or unsafe literal"
    pure ⟨key, if set then .set v else .add v⟩

def editsOf (r : Redact) (external : Bool) (j : Json) : Read (List Edit) := do
  let ms ← only ["add", "set", "delete"] "on_request: expected add, set or delete" (some j)
  let removed ← names fieldName "delete" ms
  let removed := removed.getD []
  check (removed.all fun k => editable.contains k && k ≠ "safety_identifier") "on_request: field not writable"
  let written := fun (op : String) => match get op ms with
    | none => Except.ok []
    | some x => do
      let vs ← need "on_request: empty or invalid operation" (members x)
      check (!vs.isEmpty) "on_request: empty or invalid operation"
      vs.mapM fun m => editOf r external (op = "set") m.1 m.2
  let added ← written "add"
  let set ← written "set"
  let edits : List Edit := removed.map (⟨·, .remove⟩) ++ added ++ set
  check (decide (edits.map Edit.key).Nodup) "on_request: field targeted twice"
  pure edits

/-! ## Views -/

/-- A header of the gateway's own that a view may leave out. -/
def removable (h : String) : Bool :=
  let l := h.toLower
  (l.startsWith "x-provant-" || l = "retry-after") && l ≠ "x-provant-replay-status"

def flag (k value : String) (ms : Members) : Read Bool :=
  match get k ms with
  | none => .ok false
  | some x => if x = .str value then .ok true else .error ("invalid " ++ k ++ " source")

def viewOf (stream : Bool) (j : Json) : Read View := do
  let ms ← only ["allow", "delete", "allow_items", "allow_parts", "allow_usage", "delete_headers", "model", "id",
    "item_ids", "strip_framing", "allow_events"] "unknown view or operation" (some j)
  let events ← names eventName "allow_events" ms
  let hidden ← names fieldName "delete" ms
  let headers ← names fieldName "delete_headers" ms
  let hidden := hidden.getD []
  let headers := headers.getD []
  check (hidden.all fun k => !frameKeys.contains k && !eventKeys.contains k) "cannot delete a protocol field"
  check (headers.all removable) "header is not removable"
  let strip ← match get "strip_framing" ms with
    | none => pure false
    | some x => if x = .bool true then pure true else throw "strip_framing requires true on stream events"
  let itemIds ← flag "item_ids" "request" ms
  -- An item's id and the references to it are one across the whole answer.
  check (stream || (!strip && events.isNone)) "strip_framing and allow_events are for stream events"
  check (!(stream && itemIds)) "set item_ids on on_response for the entire answer"
  pure {
    fields := ⟨← names fieldName "allow" ms, hidden⟩
    items := ⟨← names fieldName "allow_items" ms, []⟩
    parts := ⟨← names fieldName "allow_parts" ms, []⟩
    usage := ⟨← names fieldName "allow_usage" ms, []⟩
    events, headers, strip, itemIds
    model := ← flag "model" "route" ms
    id := ← flag "id" "request" ms }

/-- Both views at once: what either hides is hidden. -/
def _root_.Spec.Edge.Fields.meet (f g : Fields) : Fields where
  deny := f.deny ++ g.deny
  allow := match f.allow, g.allow with
    | none, b => b
    | a, none => a
    | some a, some b => some (a.filter b.contains)

def _root_.Spec.Edge.View.meet (v w : View) : View where
  fields := v.fields.meet w.fields
  items := v.items.meet w.items
  parts := v.parts.meet w.parts
  usage := v.usage.meet w.usage
  events := ((⟨v.events, []⟩ : Fields).meet ⟨w.events, []⟩).allow
  headers := v.headers ++ w.headers
  model := v.model || w.model
  id := v.id || w.id
  itemIds := v.itemIds || w.itemIds
  strip := v.strip || w.strip

/-! ## Error rules -/

/-- A rule's body as the Responses stream's error event: its message, code and parameter. -/
def typedEvent (status : Nat) (body : Members) : Members :=
  let e := (within "error" body).getD body
  let said := fun (k : String) (d : Json) => match get k e with
    | some (.str s) => if s = "" then d else .str s
    | _ => d
  let code := match get "code" e with
    | some (.num m n) => Json.str (Impl.Json.run "" [.val (.num m n)])
    | _ => said "code" (.str (toString status))
  [("type", .str "error"), ("param", said "param" .null), ("message", said "message" (.str "The request failed.")),
   ("code", code)]

def ruleOf (r : Redact) (j : Json) : Read Rule := do
  let why := "on_error: expected a provider match and a static response"
  let ms ← only ["when", "respond"] why (some j)
  let on ← only ["origin", "status"] why (get "when" ms)
  let reply ← only ["status", "body"] why (get "respond" ms)
  check (getStr "origin" on = "provider") why
  let statuses ← match get "status" on with
    | none => pure []
    | some (.arr is) => pure ((items (.arr is)).map fun x => codeStatus (some x))
    | some _ => throw "on_error: status must be a list"
  check (statuses.all (· ≠ 0) && decide statuses.Nodup) "on_error: expected distinct error statuses"
  let status := codeStatus (get "status" reply)
  let body ← need why (within "body" reply)
  check (status ≠ 0 && !body.isEmpty && publicLiteral r (object body))
    "on_error: expected status 400..599 and a safe static JSON object"
  pure ⟨statuses, status, object body, typedEvent status body⟩

/-! ## The policy of each route -/

def hook {α : Type} (ms : Members) (k : String) (absent : α) (f : Json → Read α) : Read α :=
  match get k ms with
  | none => .ok absent
  | some x => f x

def hooksOf (r : Redact) (external : Bool) (j : Json) : Read Policy := do
  let ms ← only ["on_request", "on_response", "on_stream_event", "on_error"]
    "expected only request, response, stream or error hooks" (some j)
  pure {
    request := ← hook ms "on_request" [] (editsOf r external)
    response := ← hook ms "on_response" {} (viewOf false)
    event := ← hook ms "on_stream_event" {} (viewOf true)
    errors := ← hook ms "on_error" [] fun x => do
      let rules ← need "on_error: expected up to 64 rules" (match x with | .arr _ => some (items x) | _ => none)
      check (rules.length ≤ 64) "on_error: expected up to 64 rules"
      rules.mapM (ruleOf r) }

/-- A route's own hooks with the file's: its rules come first, its edits last, and its views can only
hide more. -/
def _root_.Spec.Edge.Policy.within (base own : Policy) : Policy where
  request := base.request ++ own.request
  response := base.response.meet own.response
  event := base.event.meet own.event
  errors := own.errors ++ base.errors

/-- An event shows no more than an answer does, and an external authorization's view holds whatever
the hooks say. -/
def _root_.Spec.Edge.Policy.ready (external : Bool) (p : Policy) : Policy :=
  let response := if external then outside.meet p.response else p.response
  { p with response, event := response.meet p.event }

mutual
/-- No object in the value names a member twice. -/
def distinct : Json → Bool
  | .obj ms => decide (ms.toList.map (·.1)).Nodup && distinctMembers ms
  | .arr is => distinctItems is
  | _ => true
def distinctMembers : Json.Members → Bool
  | .nil => true
  | .cons _ v t => distinct v && distinctMembers t
def distinctItems : Json.Items → Bool
  | .nil => true
  | .cons j t => distinct j && distinctItems t
end

/-- The policy of every route of `routes`. -/
def policies (r : Redact) (external : Bool) (routes : List String) (hooks : Json) :
    Read (List (String × Policy)) := do
  check (distinct hooks) "hooks: a member is named twice"
  let ms ← need "hooks: expected an object" (members hooks)
  let own ← match get "routes" ms with
    | none => pure []
    | some x => need "hooks.routes: expected an object" (members x)
  check (own.all fun m => routes.contains m.1) "hooks.routes: unknown route"
  let base ← (hooksOf r external (object (ms.filter (·.1 ≠ "routes")))).mapError ("hooks: " ++ ·)
  let own ← own.mapM fun m => do
    pure (m.1, ← (hooksOf r external m.2).mapError (("hooks.routes." ++ m.1 ++ ": ") ++ ·))
  pure (routes.map fun name => (name, ((own.lookup name).elim base base.within).ready external))

end Impl.Edge
