import Spec.Json
/-
The lenient JSON reader: tool-call arguments as a stream shows them (Spec/StreamCore.lean) and as a
client sends them back (`Client.argsFit`).
-/
namespace Spec.Stream
open Json

/-! ## A JSON reader as lenient as a client's

Tool-call arguments arrive as fragments of JSON text; the stream shows them as they come and the
client reads their concatenation with its own reader. They are read here with a reader that takes
what a client's takes: any whitespace, any escape, a number's digits as written. A number whose
written exponent is `Read.bigExponent` or more is its text exactly (`Json.numLit`), as the strict
reader keeps it. -/
namespace Lenient

def skipWs : List Char → List Char
  | c :: r => if c = ' ' ∨ c = '\n' ∨ c = '\r' ∨ c = '\t' then skipWs r else c :: r
  | [] => []

def hexVal (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - 48)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 87)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 55)
  else none

def hex4 : List Char → Option (Nat × List Char)
  | a :: b :: c :: d :: r =>
    match hexVal a, hexVal b, hexVal c, hexVal d with
    | some w, some x, some y, some z => some (((w * 16 + x) * 16 + y) * 16 + z, r)
    | _, _, _, _ => none
  | _ => none

def consFst (c : Char) : Option (List Char × List Char) → Option (List Char × List Char)
  | some (s, r) => some (c :: s, r)
  | none => none

def pStr : Nat → List Char → Option (List Char × List Char)
  | 0, _ => none
  | _ + 1, [] => none
  | _ + 1, '"' :: r => some ([], r)
  | n + 1, '\\' :: e :: r =>
    if e = 'u' then
      match hex4 r with
      | none => none
      | some (x, r') =>
        if 0xD800 ≤ x ∧ x < 0xDC00 then
          match r' with
          | '\\' :: 'u' :: r'' =>
            match hex4 r'' with
            | some (y, r3) =>
              if 0xDC00 ≤ y ∧ y < 0xE000 then
                consFst (Char.ofNat (0x10000 + (x - 0xD800) * 1024 + (y - 0xDC00))) (pStr n r3)
              else none
            | none => none
          | _ => none
        else consFst (Char.ofNat x) (pStr n r')
    else if e = '"' then consFst '"' (pStr n r)
    else if e = '\\' then consFst '\\' (pStr n r)
    else if e = '/' then consFst '/' (pStr n r)
    else if e = 'b' then consFst (Char.ofNat 8) (pStr n r)
    else if e = 'f' then consFst (Char.ofNat 12) (pStr n r)
    else if e = 'n' then consFst '\n' (pStr n r)
    else if e = 'r' then consFst '\r' (pStr n r)
    else if e = 't' then consFst '\t' (pStr n r)
    else none
  | n + 1, c :: r => consFst c (pStr n r)

def isDigit (c : Char) : Bool := decide ('0' ≤ c) && decide (c ≤ '9')

def pDigits : List Char → Nat × Nat × List Char
  | c :: r =>
    if isDigit c then
      let (v, k, r') := pDigits r
      (v + (c.toNat - 48) * 10 ^ k, k + 1, r')
    else (0, 0, c :: r)
  | [] => (0, 0, [])

def pNum (cs : List Char) : Option (Json × List Char) :=
  let (neg, r0) := match cs with
    | '-' :: r => (true, r)
    | r => (false, r)
  let (iv, ik, r1) := pDigits r0
  if ik = 0 then none else
  let (fv, fk, r2) := match r1 with
    | '.' :: r => pDigits r
    | r => (0, 0, r)
  let m : Nat := iv * 10 ^ fk + fv
  let (eneg, ev, ek, r3) := match r2 with
    | 'e' :: '-' :: r => let (v, k, r') := pDigits r; (true, v, k, r')
    | 'E' :: '-' :: r => let (v, k, r') := pDigits r; (true, v, k, r')
    | 'e' :: '+' :: r => let (v, k, r') := pDigits r; (false, v, k, r')
    | 'E' :: '+' :: r => let (v, k, r') := pDigits r; (false, v, k, r')
    | 'e' :: r => let (v, k, r') := pDigits r; (false, v, k, r')
    | 'E' :: r => let (v, k, r') := pDigits r; (false, v, k, r')
    | r => (false, 0, 1, r)
  if ek = 0 then none else
  if Read.bigExponent ≤ ev then some (.numLit (strOf (cs.take (cs.length - r3.length))), r3) else
  let (mm, ex) : Nat × Nat :=
    if eneg then (m, fk + ev)
    else if ev ≤ fk then (m, fk - ev) else (m * 10 ^ (ev - fk), 0)
  some (.num (if neg then -(Int.ofNat mm) else Int.ofNat mm) ex, r3)

mutual
def pVal : Nat → List Char → Option (Json × List Char)
  | 0, _ => none
  | n + 1, cs =>
    match skipWs cs with
    | 'n' :: 'u' :: 'l' :: 'l' :: r => some (.null, r)
    | 't' :: 'r' :: 'u' :: 'e' :: r => some (.bool true, r)
    | 'f' :: 'a' :: 'l' :: 's' :: 'e' :: r => some (.bool false, r)
    | '"' :: r =>
      match pStr (r.length + 1) r with
      | some (s, r') => some (.str (strOf s), r')
      | none => none
    | '[' :: r =>
      match skipWs r with
      | ']' :: r' => some (.arr .nil, r')
      | _ =>
        match pItems n r with
        | some (is, r') => some (.arr is, r')
        | none => none
    | '{' :: r =>
      match skipWs r with
      | '}' :: r' => some (.obj .nil, r')
      | _ =>
        match pMems n r with
        | some (ms, r') => some (.obj ms, r')
        | none => none
    | c :: r => pNum (c :: r)
    | [] => none
def pItems : Nat → List Char → Option (Json.Items × List Char)
  | 0, _ => none
  | n + 1, cs =>
    match pVal n cs with
    | none => none
    | some (v, r) =>
      match skipWs r with
      | ',' :: r' =>
        match pItems n r' with
        | some (t, r'') => some (.cons v t, r'')
        | none => none
      | ']' :: r' => some (.cons v .nil, r')
      | _ => none
def pMems : Nat → List Char → Option (Json.Members × List Char)
  | 0, _ => none
  | n + 1, cs =>
    match skipWs cs with
    | '"' :: r =>
      match pStr (r.length + 1) r with
      | none => none
      | some (k, r1) =>
        match skipWs r1 with
        | ':' :: r2 =>
          match pVal n r2 with
          | none => none
          | some (v, r3) =>
            match skipWs r3 with
            | ',' :: r4 =>
              match pMems n r4 with
              | some (t, r5) => some (.cons (strOf k) v t, r5)
              | none => none
            | '}' :: r4 => some (.cons (strOf k) v .nil, r4)
            | _ => none
        | _ => none
    | _ => none
end

def readJson (s : String) : Option Json :=
  let cs := chars s
  match pVal (cs.length + 1) cs with
  | some (j, r) => if skipWs r = [] then some j else none
  | none => none

end Lenient

end Spec.Stream
