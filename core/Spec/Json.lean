import Spec.Types
/-
JSON values as the specification reads and writes them, and the reading of a JSON text and of a
server-sent event stream, and the compact text of a value sent inside a string. Printing the
command's result is trusted glue (docs/DESIGN.md); reading the text inside a stream is not, because
a stream arrives as raw text split anywhere.
-/
namespace Spec

def Json.Items.toList : Json.Items → List Json
  | .nil => []
  | .cons h t => h :: t.toList

def Json.Items.ofList : List Json → Json.Items
  | [] => .nil
  | h :: t => .cons h (Json.Items.ofList t)

def Json.Members.ofList : List (String × Json) → Json.Members
  | [] => .nil
  | (k, v) :: t => .cons k v (Json.Members.ofList t)

def Json.Members.toList : Json.Members → List (String × Json)
  | .nil => []
  | .cons k v t => (k, v) :: t.toList

/-- The value of the first member named `k`. -/
def Json.Members.get? : Json.Members → String → Option Json
  | .nil, _ => none
  | .cons k' v t, k => if k' = k then some v else Json.Members.get? t k

/-- UTF-8 decoding of bytes: `go bytes acc need`, where `need` continuation bytes are still to be
added to the code point begun in `acc`. -/
def Utf8.go : List Nat → Nat → Nat → List Char
  | [], _, _ => []
  | b :: r, _, 0 =>
    if b < 0x80 then Char.ofNat b :: go r 0 0
    else if b < 0xE0 then go r (b % 32) 1
    else if b < 0xF0 then go r (b % 16) 2
    else go r (b % 8) 3
  | b :: r, acc, n + 1 =>
    if n = 0 then Char.ofNat (acc * 64 + b % 64) :: go r 0 0
    else go r (acc * 64 + b % 64) n

/-- The characters of a text, read from its UTF-8 bytes: the same as `String.toList` (`chars_eq`).
The specification reads a text's characters with `chars` and builds a text from characters with
`strOf` (the same as `String.ofList`, `strOf_eq`), so that the proofs that evaluate it
(Critic/Holds.lean) do not decode UTF-8 by well-founded recursion. -/
def chars (s : String) : List Char := Utf8.go (s.toUTF8.data.toList.map UInt8.toNat) 0 0

namespace Utf8

theorem go_ascii {b : Nat} (r : List Nat) (h : b < 0x80) : go (b :: r) 0 0 = Char.ofNat b :: go r 0 0 := by
  simp [go, h]

theorem go_lead2 {b : Nat} (r : List Nat) (h1 : 0x80 ≤ b) (h2 : b < 0xE0) :
    go (b :: r) 0 0 = go r (b % 32) 1 := by
  have : ¬ b < 0x80 := by omega
  simp [go, this, h2]

theorem go_lead3 {b : Nat} (r : List Nat) (h1 : 0xE0 ≤ b) (h2 : b < 0xF0) :
    go (b :: r) 0 0 = go r (b % 16) 2 := by
  have : ¬ b < 0x80 := by omega
  have : ¬ b < 0xE0 := by omega
  simp [go, *]

theorem go_lead4 {b : Nat} (r : List Nat) (h1 : 0xF0 ≤ b) :
    go (b :: r) 0 0 = go r (b % 8) 3 := by
  have : ¬ b < 0x80 := by omega
  have : ¬ b < 0xE0 := by omega
  have : ¬ b < 0xF0 := by omega
  simp [go, *]

theorem go_last (b acc : Nat) (r : List Nat) :
    go (b :: r) acc 1 = Char.ofNat (acc * 64 + b % 64) :: go r 0 0 := by
  simp [go]

theorem go_cont (b acc n : Nat) (r : List Nat) :
    go (b :: r) acc (n + 2) = go r (acc * 64 + b % 64) (n + 1) := by
  simp [go]

/-- `go` reads back the bytes `String.utf8EncodeChar` writes. -/
theorem go_encodeChar (c : Char) (rest : List Nat) :
    go ((String.utf8EncodeChar c).map UInt8.toNat ++ rest) 0 0 = c :: go rest 0 0 := by
  have hc : Char.ofNat c.val.toNat = c := Char.ofNat_toNat c
  have hv : c.val.toNat < 0x110000 := by
    have := c.valid
    simp only [UInt32.isValidChar, Nat.isValidChar] at this
    omega
  unfold String.utf8EncodeChar
  generalize c.val.toNat = v at hc hv
  subst hc
  by_cases h1 : v ≤ 0x7f
  · simp only [h1, ite_true, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      UInt8.toNat_ofNat']
    rw [show v % 2 ^ 8 = v by omega, go_ascii _ (by omega)]
  · by_cases h2 : v ≤ 0x7ff
    · simp only [h1, h2, ite_true, ite_false, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, UInt8.toNat_ofNat']
      rw [go_lead2 _ (by omega) (by omega), go_last]
      congr 2
      omega
    · by_cases h3 : v ≤ 0xffff
      · simp only [h1, h2, h3, ite_true, ite_false, List.map_cons, List.map_nil, List.cons_append,
          List.nil_append, UInt8.toNat_ofNat']
        rw [go_lead3 _ (by omega) (by omega), show (2 : Nat) = 0 + 2 from rfl, go_cont, go_last]
        congr 2
        omega
      · simp only [h1, h2, h3, ite_false, List.map_cons, List.map_nil, List.cons_append,
          List.nil_append, UInt8.toNat_ofNat']
        rw [go_lead4 _ (by omega), show (3 : Nat) = 1 + 2 from rfl, go_cont,
          show (1 + 1 : Nat) = 0 + 2 from rfl, go_cont, go_last]
        congr 2
        omega

theorem go_encode (l : List Char) : go ((l.flatMap String.utf8EncodeChar).map UInt8.toNat) 0 0 = l := by
  induction l with
  | nil => rfl
  | cons c l ih => rw [List.flatMap_cons, List.map_append, go_encodeChar, ih]

end Utf8

theorem chars_eq (s : String) : chars s = s.toList := by
  unfold chars
  rw [String.toUTF8_eq_toByteArray, ← String.utf8Encode_toList]
  unfold List.utf8Encode
  rw [List.toList_data_toByteArray]
  exact Utf8.go_encode _

theorem toByteArray_mk (l : List UInt8) : l.toByteArray = ⟨⟨l⟩⟩ := by
  have h := @List.toList_data_toByteArray l
  generalize l.toByteArray = b at h
  rcases b with ⟨⟨d⟩⟩
  simp only at h
  rw [h]

/-- The text of the characters `v`, its UTF-8 bytes written out: the same as `String.ofList`
(`strOf_eq`). -/
def strOf (v : List Char) : String :=
  String.ofByteArray ⟨⟨v.flatMap String.utf8EncodeChar⟩⟩ (.intro v (by rw [List.utf8Encode, toByteArray_mk]))

theorem strOf_eq (v : List Char) : strOf v = String.ofList v := by
  apply String.toByteArray_inj.mp
  rw [String.toByteArray_ofList]
  show (⟨⟨v.flatMap String.utf8EncodeChar⟩⟩ : ByteArray) = _
  rw [List.utf8Encode, toByteArray_mk]

theorem chars_strOf (v : List Char) : chars (strOf v) = v := by
  rw [chars_eq, strOf_eq, String.toList_ofList]

namespace Json

def arrOf (l : List Json) : Json := .arr (Items.ofList l)
def objOf (l : List (String × Json)) : Json := .obj (Members.ofList l)
def nat (n : Nat) : Json := .num n 0

def field? : Json → String → Option Json
  | .obj m, k => m.get? k
  | _, _ => none

def str? : Json → Option String
  | .str s => some s
  | _ => none

def items? : Json → Option (List Json)
  | .arr is => some is.toList
  | _ => none

def members? : Json → Option Members
  | .obj m => some m
  | _ => none

/-- A number that is a natural number, whatever its spelling (`429`, `429.0`, `4.29e2`). A
`numLit` has no value read: it is none, as any value that is not a number. -/
def nat? : Json → Option Nat
  | .num m e => if 0 ≤ m ∧ m.toNat % 10 ^ e = 0 then some (m.toNat / 10 ^ e) else none
  | _ => none

mutual
/-- How many members named `k` there are anywhere in a value. -/
def countKey (k : String) : Json → Nat
  | .arr is => countKeyItems k is
  | .obj ms => countKeyMembers k ms
  | _ => 0
def countKeyItems (k : String) : Json.Items → Nat
  | .nil => 0
  | .cons h t => countKey k h + countKeyItems k t
def countKeyMembers (k : String) : Json.Members → Nat
  | .nil => 0
  | .cons k' v t => (if k' = k then 1 else 0) + countKey k v + countKeyMembers k t
end

def bool? : Json → Option Bool
  | .bool b => some b
  | _ => none

def getStr (j : Json) (k : String) : Option String := (j.field? k).bind str?
def getBool (j : Json) (k : String) : Option Bool := (j.field? k).bind bool?
/-- The member at a path of keys. -/
def path (j : Json) : List String → Option Json
  | [] => some j
  | k :: ks => (j.field? k).bind (path · ks)
/-- A number written as a client wrote it. -/
def dec (d : Decimal) : Json := .num d.mantissa d.exponent
def getArr (j : Json) (k : String) : Option (List Json) := (j.field? k).bind items?
def getObj (j : Json) (k : String) : Option Members := (j.field? k).bind members?
def getNat (j : Json) (k : String) : Option Nat := (j.field? k).bind nat?

/-! ## The compact text of a value

Used where a JSON value travels inside a string (a JSON tool result sent to Anthropic as a text
block). No whitespace; members in their order; a string escapes `"`, `\` and the control
characters (`\b \f \n \r \t`, the others as `\u00xx` in lower-case hex) and nothing else; a number
`m * 10^-e` is the digits of `m` with a point before the last `e` of them (padded with zeros to at
least one digit before the point), with `-` when negative; a `numLit` is its text as it was
written. -/

def escape (c : Char) : List Char :=
  if c = '"' then ['\\', '"'] else if c = '\\' then ['\\', '\\']
  else if c = '\n' then ['\\', 'n'] else if c = '\r' then ['\\', 'r']
  else if c = '\t' then ['\\', 't'] else if c.toNat = 8 then ['\\', 'b']
  else if c.toNat = 12 then ['\\', 'f']
  else if c.toNat < 32 then
    let h := Nat.toDigits 16 c.toNat
    ['\\', 'u'] ++ List.replicate (4 - h.length) '0' ++ h
  else [c]

def quote (s : String) : List Char := '"' :: (chars s).flatMap escape ++ ['"']

def numText (m : Int) (e : Nat) : List Char :=
  let ds := Nat.toDigits 10 m.natAbs
  let ds := List.replicate (e + 1 - ds.length) '0' ++ ds
  (if m < 0 then ['-'] else [])
    ++ (if e = 0 then ds else ds.take (ds.length - e) ++ '.' :: ds.drop (ds.length - e))

/-- A run of digits: how many, and what follows. -/
def litDigits : List Char → Nat × List Char
  | c :: r => if '0' ≤ c ∧ c ≤ '9' then ((litDigits r).1 + 1, (litDigits r).2) else (0, c :: r)
  | [] => (0, [])

/-- A number's sign, its fraction and its exponent at the head of a text: what follows each (the
exponent: how many digits it has, 1 when there is none). -/
def litSign : List Char → List Char
  | '-' :: r => r
  | r => r
def litFrac : List Char → List Char
  | '.' :: r => (litDigits r).2
  | r => r
def litExp : List Char → Nat × List Char
  | 'e' :: '-' :: r => litDigits r
  | 'E' :: '-' :: r => litDigits r
  | 'e' :: '+' :: r => litDigits r
  | 'E' :: '+' :: r => litDigits r
  | 'e' :: r => litDigits r
  | 'E' :: r => litDigits r
  | r => (1, r)

/-- What follows a number at the head of `cs`, read as a JSON reader reads one (`-`, digits, a point
and digits, an exponent mark, its sign and digits); none when no number is there. -/
def litEnd (cs : List Char) : Option (List Char) :=
  let r0 := litSign cs
  if (litDigits r0).1 = 0 then none else
  let r2 := litFrac (litDigits r0).2
  if (litExp r2).1 = 0 then none else some (litExp r2).2

/-- The text of a `numLit`: its text as written when it is one number, as every literal a reader
keeps is; any other text is written `0`, so that the text of a value is read back as one value. -/
def litChar (c : Char) : Bool :=
  ('0' ≤ c && c ≤ '9') || c == '-' || c == '+' || c == '.' || c == 'e' || c == 'E'

def litText (s : String) : List Char :=
  if (chars s).all litChar && litEnd (chars s) == some [] then chars s else ['0']

mutual
def text : Json → List Char
  | .null => "null".toList
  | .bool b => (if b then "true" else "false").toList
  | .num m e => numText m e
  | .numLit s => litText s
  | .str s => quote s
  | .arr is => '[' :: textItems true is
  | .obj ms => '{' :: textMembers true ms
def textItems (first : Bool) : Json.Items → List Char
  | .nil => [']']
  | .cons h t => (if first then [] else [',']) ++ text h ++ textItems false t
def textMembers (first : Bool) : Json.Members → List Char
  | .nil => ['}']
  | .cons k v t => (if first then [] else [',']) ++ quote k ++ ':' :: text v ++ textMembers false t
end

def compact (j : Json) : String := strOf (text j)

/-! ## JSON equality

Two values are the same JSON when their normal forms are equal: an object's members are taken as a
set of (name, value) pairs -- order irrelevant, and of members with the same name the first one
counts, as `Members.get?` reads it -- and listed in increasing order of their names; arrays keep
their order; numbers and strings are compared as parsed. -/

/-- `a` comes before `b` in code-point order. -/
def keyLt : List Char → List Char → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => a.toNat < b.toNat || (a = b && keyLt as bs)

/-- Members sorted by name, `(k, v)` put in unless a member named `k` is already there. -/
def insertMember (k : String) (v : Json) : List (String × Json) → List (String × Json)
  | [] => [(k, v)]
  | (k', v') :: r =>
    if k' = k then (k', v') :: r
    else if keyLt (chars k) (chars k') then (k, v) :: (k', v') :: r
    else (k', v') :: insertMember k v r

mutual
/-- The normal form of a value. -/
def norm : Json → Json
  | .arr is => .arr (normItems is)
  | .obj ms => .obj (Members.ofList (normMembers ms []))
  | j => j
def normItems : Json.Items → Json.Items
  | .nil => .nil
  | .cons h t => .cons (norm h) (normItems t)
/-- The members, first to last, put into `acc`. -/
def normMembers : Json.Members → List (String × Json) → List (String × Json)
  | .nil, acc => acc
  | .cons k v t, acc => normMembers t (insertMember k (norm v) acc)
end

/-- `a` and `b` are the same JSON value. -/
def same (a b : Json) : Bool := decide (norm a = norm b)

end Json

/-! ## Reading a JSON text (RFC 8259) -/
namespace Read

def isWs (c : Char) : Bool := c == ' ' || c == '\t' || c == '\n' || c == '\r'

def skipWs : List Char → List Char
  | c :: r => if isWs c then skipWs r else c :: r
  | [] => []

def isDigit (c : Char) : Bool := '0' ≤ c && c ≤ '9'

def hexDigit (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

def hex4 : List Char → Option (Nat × List Char)
  | a :: b :: c :: d :: r => do
    let a ← hexDigit a
    let b ← hexDigit b
    let c ← hexDigit c
    let d ← hexDigit d
    pure (((a * 16 + b) * 16 + c) * 16 + d, r)
  | _ => none

/-- What follows `\u`: one UTF-16 code unit, or a surrogate pair written as two escapes. A lone
surrogate is not a character, and not a valid reading. -/
def unicodeEscape (cs : List Char) : Option (Char × List Char) := do
  let (u, r) ← hex4 cs
  if 0xD800 ≤ u ∧ u < 0xDC00 then
    match r with
    | '\\' :: 'u' :: r' =>
      let (l, r'') ← hex4 r'
      if 0xDC00 ≤ l ∧ l < 0xE000 then
        pure (Char.ofNat (0x10000 + (u - 0xD800) * 0x400 + (l - 0xDC00)), r'')
      else none
    | _ => none
  else if 0xDC00 ≤ u ∧ u < 0xE000 then none
  else pure (Char.ofNat u, r)

def escapeChar : Char → Option Char
  | '"' => some '"'
  | '\\' => some '\\'
  | '/' => some '/'
  | 'b' => some (Char.ofNat 8)
  | 'f' => some (Char.ofNat 12)
  | 'n' => some '\n'
  | 'r' => some '\r'
  | 't' => some '\t'
  | _ => none

/-- The rest of a string literal after its opening quote: its characters, and the text after the
closing quote. `fuel` bounds the steps; each step consumes a character. -/
def string : (fuel : Nat) → List Char → Option (List Char × List Char)
  | 0, _ => none
  | _ + 1, [] => none
  | _ + 1, '"' :: r => some ([], r)
  | n + 1, '\\' :: 'u' :: r => do
    let (c, r') ← unicodeEscape r
    let (s, r'') ← string n r'
    pure (c :: s, r'')
  | n + 1, '\\' :: e :: r => do
    let c ← escapeChar e
    let (s, r') ← string n r
    pure (c :: s, r')
  | _ + 1, '\\' :: _ => none
  | n + 1, c :: r =>
    if c.toNat < 0x20 then none
    else do
      let (s, r') ← string n r
      pure (c :: s, r')

def digitsVal (ds : List Char) : Nat := ds.foldl (fun n d => 10 * n + (d.toNat - '0'.toNat)) 0

def fraction : List Char → Option (List Char × List Char)
  | '.' :: r => let (f, r') := r.span isDigit; if f = [] then none else some (f, r')
  | r => some ([], r)

def exponent : List Char → Option (Int × List Char)
  | c :: r =>
    if c = 'e' ∨ c = 'E' then
      let (sign, r) : Int × List Char := match r with
        | '-' :: r' => (-1, r')
        | '+' :: r' => (1, r')
        | r' => (1, r')
      let (ds, r') := r.span isDigit
      if ds = [] then none else some (sign * digitsVal ds, r')
    else some (0, c :: r)
  | [] => some (0, [])

/-- A number literal whose written exponent is this or more, in absolute value, is kept as its text
(`Json.numLit`); its value is never computed. A number written out is therefore at most this many
digits longer than its literal, and every number of single precision has its value. -/
def bigExponent : Nat := 50

/-- A number: `-`? int frac? exp?. The digits of the integer and the fraction, read as one integer,
are the mantissa; the length of the fraction less the exponent is the power of ten it is divided by.
When that power is negative the mantissa is multiplied instead, so the exponent of the `Json.num` is
never negative: `1.50` is `num 150 2`, `1e3` is `num 1000 0`, `-2.5e-1` is `num (-25) 2`. When the
written exponent is `bigExponent` or more in absolute value (`1e999`, `-2.5E-50`, `1e+050`),
the number is the text it was written in, exactly (`numLit`), and no power of ten is taken. -/
def number (text : List Char) : Option (Json × List Char) :=
  let (sign, cs) : Int × List Char := match text with
    | '-' :: r => (-1, r)
    | r => (1, r)
  let (int, cs) := cs.span isDigit
  if int = [] ∨ (2 ≤ int.length ∧ int.head? = some '0') then none
  else do
    let (frac, cs) ← fraction cs
    let (e, cs) ← exponent cs
    if bigExponent ≤ e.natAbs then pure (.numLit (strOf (text.take (text.length - cs.length))), cs)
    else
      let m : Nat := digitsVal (int ++ frac)
      let k : Int := e - frac.length
      if 0 ≤ k then pure (.num (sign * Int.ofNat (m * 10 ^ k.toNat)) 0, cs)
      else pure (.num (sign * Int.ofNat m) (-k).toNat, cs)

mutual
/-- A value after optional whitespace, and the text after it. `fuel` bounds the nesting and the
elements; `read` gives more than any text can use. -/
def value : (fuel : Nat) → List Char → Option (Json × List Char)
  | 0, _ => none
  | n + 1, cs =>
    match skipWs cs with
    | 'n' :: 'u' :: 'l' :: 'l' :: r => some (.null, r)
    | 't' :: 'r' :: 'u' :: 'e' :: r => some (.bool true, r)
    | 'f' :: 'a' :: 'l' :: 's' :: 'e' :: r => some (.bool false, r)
    | '"' :: r => (string r.length r).map fun (s, r') => (.str (strOf s), r')
    | '[' :: r =>
      match skipWs r with
      | ']' :: r' => some (.arr .nil, r')
      | _ => (items n r).map fun (is, r') => (.arr is, r')
    | '{' :: r =>
      match skipWs r with
      | '}' :: r' => some (.obj .nil, r')
      | _ => (members n r).map fun (ms, r') => (.obj ms, r')
    | r => number r

/-- The elements of a non-empty array and its closing bracket. -/
def items : (fuel : Nat) → List Char → Option (Json.Items × List Char)
  | 0, _ => none
  | n + 1, cs => do
    let (v, r) ← value n cs
    match skipWs r with
    | ',' :: r' =>
      let (is, r'') ← items n r'
      pure (.cons v is, r'')
    | ']' :: r' => pure (.cons v .nil, r')
    | _ => none

/-- The members of a non-empty object and its closing brace. Keys keep their order and may
repeat. -/
def members : (fuel : Nat) → List Char → Option (Json.Members × List Char)
  | 0, _ => none
  | n + 1, cs =>
    match skipWs cs with
    | '"' :: r => do
      let (k, r) ← string r.length r
      match skipWs r with
      | ':' :: r => do
        let (v, r) ← value n r
        match skipWs r with
        | ',' :: r' =>
          let (ms, r'') ← members n r'
          pure (.cons (strOf k) v ms, r'')
        | '}' :: r' => pure (.cons (strOf k) v .nil, r')
        | _ => none
      | _ => none
    | _ => none
end

end Read

/-- The JSON value a text (as its characters) is, if it is exactly one value with optional
whitespace around it. -/
def readChars (cs : List Char) : Option Json := do
  let (j, r) ← Read.value (2 * cs.length + 2) cs
  if Read.skipWs r = [] then pure j else none

def readJson (s : String) : Option Json := readChars (chars s)

/-- The arguments of a tool call as an object, from their text `s` and the object it spells. A model can
write text that spells no object, and the output limit can cut the text: the text is then kept, as the
one member `INVALID_JSON`, so that whoever runs the tool sees it. -/
def argsRead (s : String) : Option Json.Members → Json.Members
  | some m => m
  | none => .cons "INVALID_JSON" (.str s) .nil

/-- The arguments of a tool call as an object (`argsRead`); no text: no arguments. -/
def argsObject (s : String) : Json.Members := if s = "" then .nil else argsRead s ((readJson s).bind Json.members?)

/-! ## Server-sent events (WHATWG HTML, "Server-sent events", event stream interpretation) -/
namespace Sse

/-- The lines of the stream, each ended by CRLF, LF or CR. Text after the last line end is an
unfinished line: it is not a line. -/
def lines (cur : List Char) : List Char → List (List Char)
  | [] => []
  | '\r' :: '\n' :: r => cur.reverse :: lines [] r
  | '\r' :: r => cur.reverse :: lines [] r
  | '\n' :: r => cur.reverse :: lines [] r
  | c :: r => lines (c :: cur) r

/-- The data of each event, in order. A `data` field's value (after one optional space) is added
to the event's data, lines joined by LF; a blank line dispatches the event if it had a `data` field;
other fields and comments (`:`) carry nothing the core reads. An event the stream ends inside is
never dispatched. -/
def events (buf : Option (List Char)) : List (List Char) → List (List Char)
  | [] => []
  | [] :: ls =>
    match buf with
    | some d => d :: events none ls
    | none => events none ls
  | l :: ls =>
    let (name, rest) := l.span (fun c => c != ':')
    let v := match rest with
      | ':' :: ' ' :: v => v
      | ':' :: v => v
      | _ => []
    if name = "data".toList then
      events (some (match buf with | some d => d ++ '\n' :: v | none => v)) ls
    else events buf ls

end Sse


/-- The data of every event of a stream, from its whole text. -/
def sseData (text : List Char) : List (List Char) := Sse.events none (Sse.lines [] text)

/-- The complete lines of an NDJSON stream (Ollama), empty lines left out. -/
def ndjsonLines (text : List Char) : List (List Char) := (Sse.lines [] text).filter (· ≠ [])

/-! ## Base64 (RFC 4648), for the Bedrock InvokeModel stream, whose frames carry each Anthropic
event as `{"bytes": base64}` -/
namespace Base64

def value (c : Char) : Option Nat :=
  if 'A' ≤ c ∧ c ≤ 'Z' then some (c.toNat - 'A'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'z' then some (c.toNat - 'a'.toNat + 26)
  else if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat + 52)
  else if c = '+' then some 62 else if c = '/' then some 63 else none

def bytes : List Nat → List UInt8
  | a :: b :: c :: d :: r =>
    let n := ((a * 64 + b) * 64 + c) * 64 + d
    [(n / 65536 % 256).toUInt8, (n / 256 % 256).toUInt8, (n % 256).toUInt8] ++ bytes r
  | [a, b, c] => let n := (a * 64 + b) * 64 + c; [(n / 1024 % 256).toUInt8, (n / 4 % 256).toUInt8]
  | [a, b] => [((a * 64 + b) / 16 % 256).toUInt8]
  | _ => []

end Base64

/-- The UTF-8 text a base64 string encodes; none when it is not base64 of UTF-8. -/
def base64Text (s : String) : Option String := do
  let vs ← (s.toList.filter (· ≠ '=')).mapM Base64.value
  String.fromUTF8? ⟨(Base64.bytes vs).toArray⟩

end Spec
