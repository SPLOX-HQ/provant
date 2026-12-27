import Spec.Limits
import Impl.Settle
import Impl.Prim.Json
/-
The `bounds` command: the most tokens a reserved call is held for. A bound below the model's ceiling
takes a contract of the deployment and a body of inline text alone; an estimate or a count supplied
by a caller is none.
-/
namespace Impl.Limits
open Spec Spec.Limits
open Spec.PriceBooks (Buckets)

/-- The members of an object that has none but those of `names`, none twice. -/
def only (names : List String) : Json → Option (List (String × Json))
  | .obj o =>
    let ms := o.toListR
    if ms.length ≤ names.length ∧ (∀ m ∈ ms, m.1 ∈ names) ∧ (ms.map (·.1)).Nodup then some ms else none
  | _ => none

def member (k : String) (ms : List (String × Json)) : Option Json := (ms.find? (·.1 == k)).map (·.2)

def isString (j : Json) : Bool := j.str?.isSome

/-- An array with items, all of them such. -/
def each (p : Json → Bool) : Json → Bool
  | .arr is => let l := is.toListR; !l.isEmpty && l.all p
  | _ => false

def part (j : Json) : Bool :=
  (only ["type", "text"] j).any fun ms =>
    (member "text" ms).any isString && ((member "type" ms).bind Json.str?).any fun t =>
      ["text", "input_text", "output_text"].contains t.trimAscii.copy

def message (j : Json) : Bool :=
  (only ["type", "role", "content"] j).any fun ms =>
    (member "type" ms).all (·.str? == some "message") &&
    ((member "role" ms).bind Json.str?).any (["system", "developer", "user", "assistant"].contains ·) &&
    (member "content" ms).any fun c => isString c || each part c

/-- A limit on the answer: a 64-bit number above 0, written as a whole one. -/
def limitOf : Json → Option Nat
  | .num m 0 => if 0 < m ∧ m < 2 ^ 63 then some m.toNat else none
  | _ => none

/-- What a listed member may say in a body of inline text. -/
def inlined (m : String × Json) : Bool :=
  if prompts.contains m.1 then isString m.2 || each message m.2
  else if limits.contains m.1 then (limitOf m.2).isSome
  else if instructions.contains m.1 then isString m.2
  else if m.1 = "store" then m.2.bool? == some false
  else true

/-- The members of a body of inline text, with one prompt and at most one limit. -/
def inside (j : Json) : Option (List (String × Json)) :=
  (only listed j).filter fun ms =>
    ms.all inlined && ms.countP (prompts.contains ·.1) == 1 && ms.countP (limits.contains ·.1) ≤ 1

/-- The bound of a body for a model of `context` and `output`. -/
def bound (read : String → Option Json) (context output : Nat) (overhead : Option Nat) (body : String) :
    Buckets :=
  match overhead with
  | none => ceiling context output
  | some more =>
    match (read body).bind inside with
    | none => ceiling context output
    | some ms =>
      let asked := ms.findSome? fun m => if limits.contains m.1 then limitOf m.2 else none
      ceiling (min (body.utf8ByteSize + more) context) (min (asked.getD output) output)

def counts (n : Nat) : Bool := 1 ≤ n && n ≤ 2 ^ 52

/-- What to hold for the call. -/
def reserve (read : String → Option Json) (c : Reserved) : Hold :=
  match c.context.filter counts, c.output.filter counts with
  | some context, some output =>
    let b := bound read context output c.overhead c.body
    match c.held with
    | none => .hold b
    | some h => if Impl.Settle.within b h then .reuse else .conflict
  | _, _ => .missing

end Impl.Limits
