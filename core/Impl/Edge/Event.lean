import Impl.Edge.View
import Impl.Edge.Failure
import Impl.Edge.Scan
/-
Impl.Edge.Event: one server-sent event as the client reads it. One event in, one event out, or
none of it.
-/
namespace Impl.Edge
open Spec Spec.Edge

/-- The lines of an event: its name, its data, and its other lines around the first of the data. -/
structure Lines where
  name : String := ""
  data : Array String := #[]
  before : Array String := #[]
  after : Array String := #[]

def Lines.other (e : Lines) (line : String) : Lines :=
  if e.data.isEmpty then { e with before := e.before.push line } else { e with after := e.after.push line }

/-- none: a line only some readers end where this one does. -/
def Lines.add (e : Lines) (line : String) : Option Lines :=
  if line = "" then some (e.other line) else
  let l := ((line.dropSuffix? "\r").map (·.toString)).getD line
  if Scan.holds '\r' l || l.startsWith "\ufeff" then none else
  match behind "data:" l with
  | some d => some { e with data := e.data.push ((behind " " d).getD d) }
  | none =>
    let e := match behind "event:" l with
      | some n => { e with name := n.trimAscii.toString }
      | none => e
    some (e.other line)

def readLines (ev : String) : Option Lines := (Scan.linesOf ev).foldlM Lines.add {}

/-- The types of an answer's closing events. -/
def closing (type : String) : Bool := ["response.completed", "response.incomplete", "message_stop"].contains type

/-- Whether the event says what it is: a known kind of name, the one its data gives, and one the view
shows. -/
def named (v : View) (failed : Bool) (name type : String) : Bool :=
  !(v.strip || v.events.isSome) ||
    ((type = "" || eventName type) && (name = "" || name = type) &&
      (failed || type = "" || closing type || (match v.events with | some es => es.contains type | none => true)))

/-- The event `doc` in place of the data it was read from. -/
def write (v : View) (e : Lines) (type : String) (doc : Doc) : List Piece :=
  if v.strip then print ((if type = "" then "" else "event: " ++ type ++ "\n") ++ "data: ") doc "\n\n"
  else
    print (String.join (e.before.toList.map (· ++ "\n")) ++ "data: ") doc
      (String.join (e.after.toList.map ("\n" ++ ·)))

/-- What a stream's events have told so far: the number the next event may have, and the approval
requests, by the provider's ids. -/
structure Told where
  next : Nat := 0
  approvals : List String := []

def number (t : Told) (ms : Members) : Told :=
  match (get "sequence_number" ms).bind Json.nat? with
  | some n => if t.next ≤ n ∧ n < 9007199254740992 then { t with next := n } else t
  | none => t

/-- One event of a stream, from its text and what `read` reads in its data. -/
def event (c : Call) (read : String → Option Json) (t : Told) (ev : String) : Told × Shown :=
  match readLines ev with
  | none => (t, .refused)
  | some e =>
    let v := c.view true
    let data := (String.intercalate "\n" e.data.toList).trimAscii.toString
    let failing := ["error", "response.failed"].contains e.name
    if data = "" then
      (t, if failing then .refused else if v.strip then .nothing else .event [.text ev] (closing e.name))
    else if data = "[DONE]" then
      (t, if failing then .refused else .event [.text (if v.strip then "data: [DONE]\n\n" else ev)] true)
    else if c.native && e.data.size ≠ 1 then (t, .refused)
    else match (read data).bind members with
    | none => (t, .refused)
    | some ms =>
      let t := number t ms
      let type := getStr "type" ms
      match eventError e.name ms with
      | some status => match rule c.policy status with
        | some r => (t, .failure [.text (ruleEvent c.kind t.next r)])
        | none =>
          if !named v true e.name type then (t, .refused) else
          match frame c v t.approvals true (cleanEventError c.redact ms) with
          | none => (t, .refused)
          | some d => ({ t with next := t.next + 1 }, .failure (write v e type d))
      | none =>
        let last := closing type || closing e.name
        if c.plain || (c.native && c.policy.isNone && !c.guarded && !isSet "response" ms && !isSet "item" ms) then
          (t, .event [.text ev] last)
        else if !named v false e.name type then (t, .refused) else
        let known := approvals ms ++ t.approvals
        if 256 < known.length then (t, .refused) else
        match frame c v t.approvals true ms with
        | none => (t, .refused)
        | some d => (⟨t.next + 1, known⟩, .event (write v e type d) last)

end Impl.Edge
