import Spec.Edge
import Impl.Json
import Impl.Prim.Norm
import Std.Data.HashSet
/-
Impl.Edge.Json: an object's members as a list, and the text of a value with sealed strings in it.
-/
namespace Impl.Edge
open Spec Spec.Edge

abbrev Members := List (String × Json)

/-- The value of the member `k`: the first one. -/
def get (k : String) : Members → Option Json
  | [] => none
  | (a, v) :: t => if a = k then some v else get k t

def getStr (k : String) (ms : Members) : String := ((get k ms).bind Json.str?).getD ""

/-- One member of each name, the last, as a client's reader keeps it: what is judged here is what
the client reads. -/
def uniq (ms : Members) : Members :=
  (ms.foldr (fun m (seen, out) => if seen.contains m.1 then (seen, out) else (seen.insert m.1, m :: out))
    ((∅ : Std.HashSet String), ([] : Members))).2

/-- The members of an object. -/
def members : Json → Option Members
  | .obj ms => some (uniq ms.toList)
  | _ => none

/-- `f` on the value of every member named `k`. -/
def onMember (k : String) (f : Json → Json) (ms : Members) : Members :=
  ms.map fun (a, v) => (a, if a = k then f v else v)

def object (ms : Members) : Json := .obj (ms.foldr (fun m t => .cons m.1 m.2 t) .nil)
def array (xs : List Json) : Json := .arr (xs.foldr .cons .nil)

def items : Json → List Json
  | .arr is => is.toList
  | _ => []

def _root_.Spec.Edge.Fields.keeps (f : Fields) (must : List String) (k : String) : Bool :=
  !f.deny.contains k && (match f.allow with
    | none => true
    | some a => must.contains k || a.contains k)

/-- The members a view shows; those of `must` are the protocol's, and an allowlist never hides them. -/
def shown (f : Fields) (must : List String) (ms : Members) : Members :=
  ms.filter fun m => f.keeps must m.1

/-- What follows `head` in `s`; none: `s` does not start with it. -/
def behind (head s : String) : Option String := (s.dropPrefix? head).map (·.toString)

/-! ## Printing -/

/-- The pieces written so far, and the text after them. -/
structure Out where
  done : Array Piece := #[]
  cur : String := ""

namespace Out

def text (o : Out) (s : String) : Out := { o with cur := o.cur ++ s }

def json (o : Out) (j : Json) : Out := { o with cur := Impl.Json.run o.cur [.val j] }

/-- `head` as the start of a JSON string, then the sealed text (base64url: nothing to escape). -/
def sealed (o : Out) (key : Key) (head aad plain : String) : Out :=
  ⟨(o.done.push (.text (o.cur ++ "\"" ++ head))).push (.seal key aad plain), "\""⟩

mutual
def doc (o : Out) : Doc → Out
  | .json j => o.json j
  | .seal k h a p => o.sealed k h a p
  | .obj ms => (docMembers (o.text "{") true ms).text "}"
  | .arr xs => (docItems (o.text "[") true xs).text "]"
def docMembers (o : Out) (first : Bool) : List (String × Doc) → Out
  | [] => o
  | (k, d) :: t =>
    let o := if first then o else o.text ","
    docMembers (doc ({ o with cur := (Impl.Json.quoteB o.cur k).push ':' }) d) false t
def docItems (o : Out) (first : Bool) : List Doc → Out
  | [] => o
  | d :: t => docItems (doc (if first then o else o.text ",") d) false t
end

def pieces (o : Out) : List Piece :=
  (if o.cur = "" then o.done else o.done.push (.text o.cur)).toList

end Out

/-- The text of `d` between `before` and `after`. -/
def print (before : String) (d : Doc) (after : String) : List Piece :=
  (((({} : Out).text before).doc d).text after).pieces

/-- JSON text with five more characters escaped. -/
def escaped (s : String) : String :=
  s.foldl (fun s c => match c with
    | '<' => s ++ "\\u003c"
    | '>' => s ++ "\\u003e"
    | '&' => s ++ "\\u0026"
    | '\u2028' => s ++ "\\u2028"
    | '\u2029' => s ++ "\\u2029"
    | c => s.push c) ""

/-- A value's text whatever the order its members came in: what a seal is bound to. Clients hold seals
bound to this very text, so its escapes are part of the format. -/
def canon (j : Json) : String := escaped (Impl.Json.compactL j.normI)

end Impl.Edge
