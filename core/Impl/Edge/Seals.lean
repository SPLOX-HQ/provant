import Impl.Edge.Request
import Std.Data.HashMap
/-
Impl.Edge.Seals: the seals in the parts of a message's block, as a caller authorized outside the
gateway brings them back. A seal names who made its part, so the caller has it only sealed
(Impl/Edge/View.lean); in the clear it is refused. With the routes and blocks of Request.lean they
are all the sealed state of a request. Edge/Seals.lean proves the laws.
-/
namespace Impl.Edge
open Spec Spec.Edge

namespace Seals
open Request

/-- The sealed text of a part's seal, if the part has one; none: the seal is in the clear. -/
def text (part : Json) : Option (Option String) :=
  match (members part).bind (get "seal") with
  | none | some .null => some none
  | some (.str s) => (cut routePrefix s).map some
  | some _ => none

/-- The parts of an item's block. -/
def parts (item : Json) : List Json :=
  match ((members item).bind fun ms => (get "provant" ms).bind members).bind (get "parts") with
  | some (.arr is) => is.toList
  | _ => []

/-- A part with its seal opened. `look`: what a sealed text stands for. -/
def openPart (look : String → Option Json) (part : Json) : Option Json :=
  match text part with
  | none => none
  | some none => some part
  | some (some t) => (look t).bind fun s => (members part).map fun ms => object (put "seal" s ms)

/-- An item with the seals of its parts opened. -/
def openItem (look : String → Option Json) (item : Json) : Option Json :=
  if (parts item).isEmpty then some item
  else (members item).bind fun ms => ((get "provant" ms).bind members).bind fun b =>
    ((parts item).mapM (openPart look)).map fun ps =>
      object (put "provant" (object (put "parts" (array ps) b)) ms)

/-- The members of a request whose items may have a block. -/
def lists : List String := ["messages", "input"]

/-- The sealed texts of a request's seals, in order; none: a seal is in the clear. -/
def texts (request : Members) : Option (List String) :=
  ((lists.flatMap fun k => (listOf k request).toList.flatMap parts).mapM text).map (·.filterMap id)

def openIn (look : String → Option Json) (k : String) (request : Members) : Option Members :=
  match get k request with
  | some (.arr is) => (is.toList.mapM (openItem look)).map fun xs => put k (array xs) request
  | _ => some request

/-- The request with its seals opened; none: one did not open. -/
def opened (look : String → Option Json) (request : Members) : Option Members :=
  (openIn look "messages" request).bind (openIn look "input")

/-- What the seals opened to, each by its text; none: one did not open, or to no value. -/
def values (read : String → Option Json) (ts : List String) (opened : List (Option String)) :
    Option (List (String × Json)) :=
  if opened.length < ts.length then none
  else (ts.zip opened).mapM fun (t, o) => (o.bind read).map (t, ·)

def table (vs : List (String × Json)) : Std.HashMap String Json := vs.foldl (fun m v => m.insert v.1 v.2) ∅

end Seals

/-- The sealed state of a request in the order the host opens it: the routes and blocks, then the
seals. none: some of it is in the clear. -/
def stateSlots (request : Members) : Option (List Sealed) :=
  (routeSlots request).bind fun rs => (Seals.texts (uniq request)).map fun ts =>
    rs ++ ts.map (⟨.route, "seal", ·⟩)

/-- The request with its state opened, `read` being the reader of a JSON text; none: some of it did
not open. -/
def stateOpen (request : Members) (opened : List (Option String)) (read : String → Option Json) : Option Members :=
  (routeSlots request).bind fun rs => (Seals.texts (uniq request)).bind fun ts =>
    (Seals.values read ts (opened.drop rs.length)).bind fun vs =>
      let made := Seals.table vs
      (routeOpen request (opened.take rs.length)).bind (Seals.opened (made[·]?))

end Impl.Edge
