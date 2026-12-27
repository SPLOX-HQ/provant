import Impl.Edge.Json
/-
Impl.Edge.Scrub: what a client may read of an error. A text loses the gateway's secrets, the
providers' addresses, every URL and every network address; one that reads like the inside of a
program is not shown at all, and neither is one that still has a hidden word in it. An error answer
has one shape. A provider's failure has one class. Edge/Scrub.lean proves the laws of these functions.

Every function is a loop: neither the length of a text nor the nesting of a value costs stack.
-/
namespace Impl.Edge
open Spec Spec.Edge

namespace Scrub

/-! ## Characters -/

def digit (c : Char) : Bool := '0' ≤ c && c ≤ '9'
def letter (c : Char) : Bool := ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z')
def hex (c : Char) : Bool := digit c || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')

/-- A character of a word. `\b` stands between one that is and one that is not. -/
def word (c : Char) : Bool := letter c || digit c || c == '_'

/-- White space, as Unicode has it. -/
def space (c : Char) : Bool :=
  let n := c.toNat
  (9 ≤ n && n ≤ 13) || n == 0x20 || n == 0x85 || n == 0xA0 || n == 0x1680 || (0x2000 ≤ n && n ≤ 0x200A)
    || n == 0x2028 || n == 0x2029 || n == 0x202F || n == 0x205F || n == 0x3000

def blank (s : String) : Bool := s.all space

/-- The text without the white space around it. -/
def trim (s : String) : String :=
  String.ofList ((s.toList.dropWhile space).reverse.dropWhile space).reverse

/-! ## The hidden words -/

def starts : (w cs : List Char) → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: w, c :: t => a == c && starts w t

/-- Whether `w` is somewhere in the text. -/
def has (w : List Char) : List Char → Bool
  | [] => w.isEmpty
  | c :: t => starts w (c :: t) || has w t

/-- Where the eight bytes in a row from `i` on are marked, of `n` places. -/
@[inline] def place (n : Nat) (byte : Nat → UInt8) (i : Nat) : Nat :=
  let eight := ((byte i).toUInt64 <<< 56) ||| ((byte (i + 1)).toUInt64 <<< 48) ||| ((byte (i + 2)).toUInt64 <<< 40)
    ||| ((byte (i + 3)).toUInt64 <<< 32) ||| ((byte (i + 4)).toUInt64 <<< 24) ||| ((byte (i + 5)).toUInt64 <<< 16)
    ||| ((byte (i + 6)).toUInt64 <<< 8) ||| (byte (i + 7)).toUInt64
  (((11400714819323198485 * eight) >>> 32).toNat * n) >>> 32

def zeros : Nat → ByteArray
  | 0 => ⟨Array.replicate 64 0⟩
  | k + 1 => let t := zeros k; t ++ t

/-- A mark for every eight bytes in a row of `b` that begin at the `n` places from `start` on. -/
def mark (b : ByteArray) (start : Nat) : (n : Nat) → ByteArray → ByteArray
  | 0, m => m
  | n + 1, m => mark b start n (m.set! (place m.size b.get! (start + n)) 1)

/-- What tells the words that are not in a text apart without reading it again for each: its size, and
its marks for a word of eight bytes or more. A shorter word is looked for. -/
structure Marks where
  size : Nat
  table : ByteArray

def marks (s : String) : Marks :=
  let b := s.toUTF8
  ⟨b.size, mark b 0 (b.size - 7) (zeros (b.size / 32 + 1).log2)⟩

@[inline] def byte (s : String) (i : Nat) : UInt8 :=
  if h : (⟨i⟩ : String.Pos.Raw) < s.rawEndPos then s.getUTF8Byte ⟨i⟩ h else 0

/-- Whether every eight bytes in a row of `w` are marked, from place `i` down. -/
def marked (m : ByteArray) (w : String) : (i : Nat) → Bool
  | 0 => true
  | i + 1 => m.get! (place m.size (byte w) i) == 1 && marked m w i

/-- Whether `w` may be in the text: no for nearly every word that is not. -/
def may (m : Marks) (w : String) : Bool := w.utf8ByteSize ≤ m.size && marked m.table w (w.utf8ByteSize - 7)

/-- Whether the text still has a hidden word in it. -/
def shows (r : Redact) (s : String) : Bool :=
  let m := marks s
  let cs := s.toList
  r.words.any fun w => may m w.1 && has w.1.toList cs

/-- Whether the first `n` bytes of `w` are those of `b` from place `i` on. -/
def same (w b : ByteArray) (i : Nat) : (n : Nat) → Bool
  | 0 => true
  | n + 1 => w.get! n == b.get! (i + n) && same w b i n

/-- How many places `w` can be moved on, less one, from a place where it is not: a table by the byte of
the text that is there under the last one of `w`, set by the `n` bytes of `w` before its last. -/
def skips (w : ByteArray) : (n : Nat) → ByteArray → ByteArray
  | 0, t => t
  | n + 1, t => skips w n (t.set! (w.get! (w.size - 2 - n)).toNat (min n 255).toUInt8)

/-- `b` with `new` for every `w` in it, from the left, and the places `new` has there, the last first.
`out`: that of what is before place `done`; `i`: where `w` is looked for next. -/
def swap (w new skip b out : ByteArray) (places : List Nat) (done i : Nat) : ByteArray × List Nat :=
  if 0 < w.size ∧ i + w.size ≤ b.size then
    if same w b i w.size then
      let out := b.copySlice done out out.size (i - done) false
      swap w new skip b (out ++ new) (out.size :: places) (i + w.size) (i + w.size)
    else swap w new skip b out places done (i + 1 + (skip.get! (b.get! (i + w.size - 1)).toNat).toNat)
  else (if done = 0 then b else b.copySlice done out out.size (b.size - done) false, places)
termination_by b.size - i

/-- `b` with each word replaced, one word after the other. `m`: its marks, some of them of what it was. -/
def replaced (b : ByteArray) (m : Marks) : List (String × String) → ByteArray
  | [] => b
  | (w, new) :: ws =>
    if may m w then
      let w := w.toUTF8
      let skip := skips w (w.size - 1) ⟨Array.replicate 256 (min (w.size - 1) 255).toUInt8⟩
      let (b, places) := swap w new.toUTF8 skip b (.emptyWithCapacity b.size) [] 0 0
      let table := places.foldl (init := m.table) fun t p =>
        mark b (p - 7) (min (p + new.utf8ByteSize) (b.size - 7) - (p - 7)) t
      replaced b ⟨b.size, table⟩ ws
    else replaced b m ws

/-- The text with its hidden words replaced. -/
def hide (r : Redact) (s : String) : String := (String.fromUTF8? (replaced s.toUTF8 (marks s) r.words)).getD ""

/-! ## URLs: `[A-Za-z][A-Za-z0-9+.-]*://[^\s"'<>\\]+` -/

/-- A character of a URL after its `://`. -/
def inUrl (c : Char) : Bool :=
  !(c == ' ' || c == '"' || c == '\'' || c == '<' || c == '>' || c == '\\' || c == '\t' || c == '\n' || c == '\r'
    || c == '\x0c')

def opens : List Char → Bool
  | '/' :: '/' :: c :: _ => inUrl c
  | _ => false

def urlMark : List Char := "[url]".toList.reverse

/-- The text with a mark for every URL, given from its end: `out` is what is done of it. `start`: what
was done before the letter that can begin a scheme; `inside`: a URL is being left out. -/
def urls (out : List Char) (start : Option (List Char)) (inside : Bool) : List Char → List Char
  | [] => out
  | c :: t =>
    if inside && inUrl c then urls out none true t
    else if letter c then urls (c :: out) (match start with | some _ => start | none => some out) false t
    else if digit c || c == '+' || c == '.' || c == '-' then urls (c :: out) start false t
    else match start with
      | some before =>
        if c == ':' && opens t then urls (urlMark ++ before) none true t else urls (c :: out) none false t
      | none => urls (c :: out) none false t

/-! ## Network addresses

`\[[0-9A-Fa-f]*:[0-9A-Fa-f:.]*\](:\d+)?|\b\d{1,3}(\.\d{1,3}){3}(:\d+)?\b|`
`\b(localhost|[A-Za-z0-9-]+(\.[A-Za-z0-9-]+)*\.[A-Za-z]{2,}):\d{2,5}\b`

The first alternative that matches at the first place where one does, each as long as it can be. A
length of 0: no match. -/

/-- The digits here, `n` before them: how many, and what follows. -/
def digits (n : Nat) : List Char → Nat × List Char
  | c :: t => if digit c then digits (n + 1) t else (n, c :: t)
  | [] => (n, [])

/-- Whether a word ends here. -/
def ends : List Char → Bool
  | c :: _ => !word c
  | [] => true

/-- The length of `[0-9A-Fa-f:.]*\](:\d+)?` here, `n` before it. `colon`: a `:` came before any `.`. -/
def bracket (n : Nat) (colon : Bool) : List Char → Nat
  | [] => 0
  | c :: t =>
    if hex c then bracket (n + 1) colon t
    else if c == ':' then bracket (n + 1) true t
    else if c == '.' && colon then bracket (n + 1) true t
    else if c == ']' && colon then
      match t with
      | ':' :: p => match (digits 0 p).1 with
        | 0 => n + 1
        | d => n + 2 + d
      | _ => n + 1
    else 0

/-- The length of `\d{1,3}(\.\d{1,3}){dots}(:\d+)?\b` here, `n` before it, `d` of them its first digits. -/
def quad (dots n d : Nat) : List Char → Nat
  | [] => if dots == 0 && d != 0 then n else 0
  | c :: t =>
    if digit c then if d < 3 then quad dots (n + 1) (d + 1) t else 0
    else if d == 0 then 0
    else match dots with
      | k + 1 => if c == '.' then quad k (n + 1) 0 t else 0
      | 0 =>
        if word c then 0
        else if c == ':' then
          let (p, after) := digits 0 t
          if p != 0 && ends after then n + 1 + p else n
        else n

/-- The length of `:\d{2,5}\b` here, `n` before it. -/
def port (n : Nat) : List Char → Nat
  | ':' :: t =>
    let (p, after) := digits 0 t
    if 2 ≤ p && p ≤ 5 && ends after then n + 1 + p else 0
  | _ => 0

/-- `port` at the first `:`. -/
def toPort (n : Nat) : List Char → Nat
  | [] => 0
  | c :: t => if c == ':' then port n (c :: t) else toPort (n + 1) t

/-- How much of `[A-Za-z0-9-]+(\.[A-Za-z0-9-]+)*\.[A-Za-z]{2,}:\d{2,5}\b` stands here, read from its end. -/
inductive Host where
  | none
  | port
  | letter
  | last
  | dot
  | name

/-- One character more on the left. `port`: what it stands before is `\d{2,5}\b`. -/
def Host.before (h : Host) (port : Bool) (c : Char) : Host :=
  if c == ':' then if port then .port else .none
  else if c == '.' then match h with
    | .last | .name => .dot
    | _ => .none
  else if Scrub.letter c then match h with
    | .port => .letter
    | .letter | .last => .last
    | .dot | .name => .name
    | .none => .none
  else if digit c || c == '-' then match h with
    | .dot | .name => .name
    | _ => .none
  else .none

/-- A text given from its end, and for each of its characters whether a host name with its port
begins there. `n`: the digits on the right of this character, `closed`: a word ends after them. -/
def hosts (h : Host) (n : Nat) (closed : Bool) (cs : List Char) (names : List Bool) : List Char → List Char × List Bool
  | [] => (cs, names)
  | c :: t =>
    let h := h.before (closed && 2 ≤ n && n ≤ 5) c
    let name := match h with
      | .name => true
      | _ => false
    if digit c then hosts h (n + 1) closed (c :: cs) (name :: names) t
    else hosts h 0 (!word c) (c :: cs) (name :: names) t

/-- The length of the address at `c :: t`. `prev`: the character before; `name`: a host name with its
port begins here. -/
def address (prev c : Char) (t : List Char) (name : Bool) : Nat :=
  if c == '[' then bracket 1 false t
  else if word prev == word c then 0
  else match (if digit c then quad 3 1 1 t else 0) with
    | 0 =>
      if name then toPort 1 t
      else if c == 'l' && starts "ocalhost:".toList t then port 9 (t.drop 8)
      else 0
    | n => n

/-- The text with a mark for every address. `skip`: how much of one is still to leave out. -/
def addresses (out : String) (prev : Char) (skip : Nat) : List Char → List Bool → String
  | c :: t, name :: names =>
    match skip with
    | n + 1 => addresses out c n t names
    | 0 => match address prev c t name with
      | 0 => addresses (out.push c) c 0 t names
      | n + 1 => addresses (out ++ "[address]") c n t names
  | _, _ => out

/-- The text with a mark for every URL and then for every address. -/
def network (cs : List Char) : String :=
  let (cs, names) := hosts .none 0 true [] [] (urls [] none false cs)
  addresses "" ' ' 0 cs names

/-- The text with every hidden word, URL and network address replaced. `found`: whether it has a hidden word. -/
def cleanText (r : Redact) (s : String) (found : Bool) : String := network (if found then hide r s else s).toList

/-! ## Texts that read like the inside of a program

`(?i)map\[|\bsql:|\bpq:|sqlstate|sqlite|pgx|database is locked|no such table|constraint failed|dial tcp|`
`dial udp|connection refused|connection reset|broken pipe|i/o timeout|no such host|`
`context deadline exceeded|goroutine \d|panic:|0x[0-9a-f]{8,}` -/

/-- A letter as `(?i)` compares it: `ſ` is an `s` to it, and the Kelvin sign a `k`. -/
def fold (c : Char) : Char :=
  if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + 32) else if c == 'ſ' then 's' else if c == '\u212a' then 'k' else c

/-- Whether `w` is here in letters of either case: `#` stands for a digit, `%` for a hexadecimal one. -/
def reads : (w cs : List Char) → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: w, c :: t => (if a == '#' then digit c else if a == '%' then hex c else a == fold c) && reads w t

/-- What such a text goes on with after its first letter. -/
def leaks : Char → List (List Char)
  | 'm' => ["ap[".toList]
  | 's' => ["qlstate".toList, "qlite".toList]
  | 'p' => ["gx".toList, "anic:".toList]
  | 'd' => ["atabase is locked".toList, "ial tcp".toList, "ial udp".toList]
  | 'n' => ["o such table".toList, "o such host".toList]
  | 'c' => ["onstraint failed".toList, "onnection refused".toList, "onnection reset".toList,
      "ontext deadline exceeded".toList]
  | 'b' => ["roken pipe".toList]
  | 'i' => ["/o timeout".toList]
  | 'g' => ["oroutine #".toList]
  | '0' => ["x%%%%%%%%".toList]
  | _ => []

/-- The same, where only a `\b` stands before it. -/
def leaksAtWord : Char → List (List Char)
  | 's' => ["ql:".toList]
  | 'p' => ["q:".toList]
  | _ => []

def leakyFrom (prev : Char) : List Char → Bool
  | [] => false
  | c :: t =>
    (leaks (fold c)).any (reads · t) || (word prev != word c && (leaksAtWord (fold c)).any (reads · t)) || leakyFrom c t

/-! ## Members -/

/-- The members of an object, by a loop. -/
def pairs (acc : Array (String × Json)) : Json.Members → Members
  | .nil => acc.toList
  | .cons k v t => pairs (acc.push (k, v)) t

/-- The members of an object, one of each name. -/
def fields : Json → Option Members
  | .obj ms => some (uniq (pairs #[] ms))
  | _ => none

/-- The object that is the member `k`; no members when it is none. -/
def inner (k : String) (ms : Members) : Members := ((get k ms).bind fields).getD []

/-- The members of `b` whose names `a` does not have, after those of `a`. -/
def join (a b : Members) : Members :=
  let seen := a.foldl (fun s m => s.insert m.1) (∅ : Std.HashSet String)
  a ++ b.filter fun m => !seen.contains m.1

/-- `k` with the value `v`: in its place, or last. -/
def put (k : String) (v : Json) (ms : Members) : Members :=
  if (get k ms).isSome then onMember k (fun _ => v) ms else ms ++ [(k, v)]

/-- Not there, or null. -/
def absent (k : String) (ms : Members) : Bool :=
  match get k ms with
  | none | some .null => true
  | _ => false

/-- One of each, the first. -/
def once (ws : List String) : List String :=
  (ws.foldl (fun (seen, out) w => if seen.contains w then (seen, out) else (seen.insert w, w :: out))
    ((∅ : Std.HashSet String), ([] : List String))).2.reverse

/-- The longest beginning of `cs` that leaves the text within `n` bytes. -/
def cut (n : Nat) (out : String) : List Char → String
  | [] => out
  | c :: t => if out.utf8ByteSize + c.utf8Size ≤ n then cut n (out.push c) t else out

end Scrub
open Scrub

/-! ## Texts -/

/-- What no client reads: the secrets and the providers' places, those of four bytes or more, without
the white space around them, the longest first. A text that is both is a secret. -/
def redact (secrets places : List String) : Redact :=
  let long := fun ws : List String => (ws.map trim).filter (4 ≤ ·.utf8ByteSize)
  let secret := (long secrets).foldl (·.insert ·) (∅ : Std.HashSet String)
  ⟨((once (long places ++ long secrets)).map fun w =>
    (w, if secret.contains w then "[redacted]" else "[provider]")).mergeSort
      fun a b => b.1.utf8ByteSize ≤ a.1.utf8ByteSize⟩

/-- The text with every hidden word, URL and network address replaced. -/
def scrubText (r : Redact) (s : String) : String := cleanText r s (shows r s)

/-- Whether a text reads like a dump of a value, or a database's or a socket's error. -/
def leaky (s : String) : Bool := leakyFrom ' ' s.toList

/-- The message of an error whose own text cannot be shown. -/
def genericMessage (status : Nat) : String :=
  if status = 404 then "Not found."
  else if status = 429 then "Too many requests."
  else if status = 502 then "The provider's answer could not be used."
  else if status = 503 then "The service is unavailable; try again."
  else if status = 504 then "The provider did not answer in time."
  else if 500 ≤ status then "The gateway could not answer this request."
  else "The request failed."

/-- An error message as a client may read it: at most 500 bytes of it, or the generic one when it is
empty, reads like an internal error or still has a hidden word in it. -/
def scrubMessage (r : Redact) (status : Nat) (m : String) : String :=
  if Scrub.blank m || leaky m then genericMessage status
  else
    let t := scrubText r m
    let t := if t.utf8ByteSize ≤ 500 then t else cut 500 "" t.toList
    if shows r t then genericMessage status else t

namespace Scrub

/-- Any other text of an error: cleaned, or `[internal]` when it reads like an internal error or still
has a hidden word in it. One that has none and is left as it is, as most are, is looked through once. -/
def scrubString (r : Redact) (s : String) : String :=
  if leaky s then "[internal]"
  else
    let found := shows r s
    let t := cleanText r s found
    if (found || t != s) && shows r t then "[internal]" else t

/-- The text of the member `name`, of an error object or not. -/
def scrubMember (r : Redact) (error : Bool) (name s : String) : String :=
  if error && name = "message" then scrubMessage r 502 s else scrubString r s

/-- A value to clean, the member `name` of an error object or not, or a clean one. -/
inductive Step where
  | clean (error : Bool) (name : String) (j : Json)
  | done (j : Json)

/-- An array or an object whose value `name` is being cleaned: what is done, the last first, and what
is left. -/
inductive Frame where
  | items (done : List Json) (left : Json.Items)
  | members (error : Bool) (done : Members) (name : String) (left : Json.Members)

noncomputable def Step.size : Step → Nat
  | .clean _ _ j => 2 * sizeOf j
  | .done _ => 0

noncomputable def Frame.size : Frame → Nat
  | .items _ left => 2 * sizeOf left
  | .members _ _ _ left => 2 * sizeOf left

noncomputable def framesSize : List Frame → Nat
  | [] => 0
  | f :: K => f.size + framesSize K

/-- Every text of a value cleaned, one member of each name. An error object's own `message` is an error
message, and so is that of the objects right inside it; nothing in an array is. -/
def cleanAll (r : Redact) : Step → List Frame → Json
  | .clean e n (.str s), K => cleanAll r (.done (.str (scrubMember r e n s))) K
  | .clean _ _ (.arr (.cons h t)), K => cleanAll r (.clean false "" h) (.items [] t :: K)
  | .clean e _ (.obj (.cons k v t)), K => cleanAll r (.clean e k v) (.members e [] k t :: K)
  | .clean _ _ j, K => cleanAll r (.done j) K
  | .done j, [] => j
  | .done j, .items d .nil :: K => cleanAll r (.done (array (j :: d).reverse)) K
  | .done j, .items d (.cons h t) :: K => cleanAll r (.clean false "" h) (.items (j :: d) t :: K)
  | .done j, .members _ d n .nil :: K => cleanAll r (.done (object (uniq ((n, j) :: d).reverse))) K
  | .done j, .members e d n (.cons k v t) :: K => cleanAll r (.clean e k v) (.members e ((n, j) :: d) k t :: K)
termination_by s K => s.size + framesSize K
decreasing_by
  all_goals simp only [Step.size, Frame.size, framesSize, Json.arr.sizeOf_spec, Json.obj.sizeOf_spec,
    Json.Items.cons.sizeOf_spec, Json.Members.cons.sizeOf_spec, Json.str.sizeOf_spec,
    Json.Items.nil.sizeOf_spec, Json.Members.nil.sizeOf_spec]
  all_goals (try cases ‹Json›) <;> simp <;> omega

/-- The members of an error object, every text of them cleaned. -/
def scrubError (r : Redact) (e : Members) : Members := e.map fun (k, v) => (k, cleanAll r (.clean true k v) [])

end Scrub

/-- Every text of a value cleaned, the names of its members left as they are. -/
def scrubValue (r : Redact) (j : Json) : Json := cleanAll r (.clean false "" j) []

namespace Scrub

/-- A text that is shown as it is: `scrubString` leaves it, and it has no hidden word in it (`plain_eq`). -/
def plain (r : Redact) (s : String) : Bool := !leaky s && network s.toList == s && !shows r s

theorem plain_eq (r : Redact) (s : String) : plain r s = (scrubString r s == s && !shows r s) := by
  have quiet : leaky "[internal]" = false := by decide +kernel
  have still : network "[internal]".toList = "[internal]" := by decide +kernel
  simp only [plain, scrubString, cleanText]
  cases shows r s <;> simp only [Bool.false_eq_true, ite_false, ite_true, Bool.and_false, Bool.not_true, Bool.not_false, Bool.and_true, Bool.false_or]
  by_cases hl : leaky s = true
  · have : ("[internal]" == s) = false := by
      rw [beq_eq_false_iff_ne]; rintro rfl; rw [quiet] at hl; exact Bool.noConfusion hl
    simp [hl, this]
  · simp only [hl, Bool.not_false, Bool.true_and]
    by_cases ht : network s.toList = s
    · simp [ht]
    · have h1 : ("[internal]" == s) = false := by
        rw [beq_eq_false_iff_ne]; rintro rfl; exact ht still
      have h2 : (network s.toList == s) = false := by simpa using ht
      by_cases hs : shows r (network s.toList) = true <;> simp [hs, h1, h2, bne]

/-- Whether every name and every text of what is left to read is shown as it is, and no object has
two members of one name. -/
def allPlain (r : Redact) : List Impl.Json.Task → Bool
  | [] => true
  | .val (.str s) :: ts => plain r s && allPlain r ts
  | .val (.arr is) :: ts => allPlain r (.items true is :: ts)
  | .val (.obj ms) :: ts =>
    let l := pairs #[] ms
    (uniq l).length == l.length && allPlain r (.members true ms :: ts)
  | .val _ :: ts => allPlain r ts
  | .items _ .nil :: ts => allPlain r ts
  | .items _ (.cons h t) :: ts => allPlain r (.val h :: .items true t :: ts)
  | .members _ .nil :: ts => allPlain r ts
  | .members _ (.cons k v t) :: ts => plain r k && allPlain r (.val v :: .members true t :: ts)
termination_by ts => Impl.Json.tasksSize ts
decreasing_by
  all_goals simp only [Impl.Json.tasksSize, Impl.Json.Task.size, Json.arr.sizeOf_spec, Json.obj.sizeOf_spec,
    Json.Items.cons.sizeOf_spec, Json.Members.cons.sizeOf_spec, Json.Items.nil.sizeOf_spec,
    Json.Members.nil.sizeOf_spec, Json.str.sizeOf_spec]
  all_goals (try cases ‹Json›) <;> simp <;> omega

end Scrub

/-- Whether an operator's literal can be shown as it is, the names of its members too. -/
def publicLiteral (r : Redact) (j : Json) : Bool := allPlain r [.val j]

/-! ## The error shape -/

/-- The type a client reads for an error of class `typ` answered with `status`: one of six. -/
def errorType (typ : String) (status : Nat) : String :=
  if ["invalid_request_error", "authentication_error", "permission_error", "not_found_error", "rate_limit_error",
      "server_error"].contains typ then typ
  else if ["invalid_request", "request_too_large", "context_length_exceeded", "unsupported_feature",
      "unsupported_for_target", "refused", "invalid_billing", "conflict", "key_revoked"].contains typ then
    "invalid_request_error"
  else if typ = "authentication" then "authentication_error"
  else if ["permission", "plan_unknown"].contains typ then "permission_error"
  else if typ = "not_found" then "not_found_error"
  else if ["rate_limited", "quota_exceeded"].contains typ then "rate_limit_error"
  else if ["overloaded", "timeout", "stream_interrupted", "gateway", "ledger_error",
      "store_unavailable"].contains typ then "server_error"
  else if status = 401 then "authentication_error"
  else if status = 402 ∨ status = 403 then "permission_error"
  else if status = 404 ∨ status = 405 then "not_found_error"
  else if status = 429 then "rate_limit_error"
  else if 500 ≤ status then "server_error"
  else "invalid_request_error"

/-- The code of the error of a stream the provider broke off, or failed, after content. -/
def codeInterrupted : String := "stream_interrupted"

/-- The error shape: the type of class `typ`, the message, `code` and `param` (none: null), and the
gateway's own data with who failed and, when the type does not say it, the class. -/
def errBody (status : Nat) (typ code msg param : String) (provant : Members) : Json :=
  let type := errorType typ status
  let text := fun s : String => if s = "" then Json.null else .str s
  let own := if (get "origin" provant).isNone then provant ++ [("origin", .str "gateway")] else provant
  let own := if getStr "rule" own = "attempt" ∨ code = codeInterrupted then put "origin" (.str "provider") own else own
  let own := if typ ≠ "" ∧ typ ≠ type ∧ (get "class" own).isNone then own ++ [("class", .str typ)] else own
  object [("error", object [("message", .str msg), ("type", .str type), ("param", text param), ("code", text code),
    ("provant", object own)])]

namespace Scrub

/-- The message of an error: its own, or the error itself when it is a text. -/
def messageOf : Option Json → String
  | some (.str s) => s
  | some e => getStr "message" ((fields e).getD [])
  | none => ""

/-- A code as text. -/
def codeOf : Option Json → String
  | some (.str s) => s
  | some (.num m x) => Impl.Json.run "" [.val (.num m x)]
  | some (.numLit s) => Impl.Json.litS s
  | _ => ""

/-- What a provider's error is named by, cleaned: its type, its code as text and its parameter. -/
def scrubNames (r : Redact) (e : Members) : Members :=
  e.map fun (k, v) => (k, if k = "code" then .str (scrubString r (codeOf (some v)))
    else if k = "type" ∨ k = "param" then scrubValue r v else v)

end Scrub

/-- An error answer's body in the one shape, its message and every text of the gateway's data cleaned.
`body`: none when it is not JSON; `hadText`: there was something in it. What is beside the known
members of the error, and beside the error, is the gateway's data too. -/
def shapeError (r : Redact) (status : Nat) (body : Option Json) (hadText : Bool) : Json :=
  let top := body.bind fields
  let error := top.bind (get "error")
  let e := (error.bind fields).getD []
  let typ := getStr "type" e
  let code := codeOf (get "code" e)
  let own := join (join (inner "provant" e)
      (e.filter fun m => !["message", "type", "code", "param", "provant"].contains m.1))
    ((top.getD []).filter fun m => m.1 != "error")
  let msg := if top.isNone ∧ hadText then "" else messageOf error
  let code := if code = "" ∧ (typ = "unsupported_feature" ∨ getStr "class" own = "unsupported_feature") then
    "unsupported_for_target" else code
  errBody status typ code (scrubMessage r status msg) (getStr "param" e) (own.map fun (k, v) => (k, scrubValue r v))

/-- An error event of a stream as a client may read it, from its members. Of an event of another type
only its error is left: what stands beside it is the provider's. -/
def cleanEventError (r : Redact) (ms : Members) : Members :=
  let within := fun (j : Json) (f : Members → Members) => match fields j with
    | some m => object (f m)
    | none => j
  if getStr "type" ms = "error" then scrubError r ms
  else if getStr "type" ms = "response.failed" then
    onMember "response" (within · (onMember "error" (within · (scrubError r)))) ms
  else
    let coded := fun e => if absent "code" e then put "code" (.str codeInterrupted) e else e
    let error := onMember "error" (within · fun e => scrubNames r (coded e)) (ms.filter (·.1 = "error"))
    (fields (shapeError r 502 (some (object error)) true)).getD []

/-! ## A provider's failure -/

namespace Scrub

/-- A character in lower case, as far as the words below go: `İ` is an `i` in lower case. -/
def lower (c : Char) : Char :=
  if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + 32) else if c == 'İ' then 'i' else c

def mentions (body : String) (ws : List String) : Bool :=
  let cs := body.toList.map lower
  ws.any fun w => has w.toList cs

/-- The first of the members `ks` that is a text with something in it. -/
def pick (ks : List String) (ms : Members) : String :=
  (ks.findSome? fun k => match get k ms with
    | some (.str s) => if Scrub.blank s then none else some s
    | _ => none).getD ""

end Scrub

/-- The class of a provider's HTTP failure. -/
def classify (status : Nat) (body : String) : String :=
  if status = 429 then if mentions body ["quota", "credit"] then "quota_exceeded" else "rate_limited"
  else if 300 ≤ status ∧ status < 400 then "server_error"
  else if status = 529 ∨ status = 503 then "overloaded"
  else if status = 408 ∨ status = 504 ∨ status = 0 then "timeout"
  else if status = 401 then "authentication"
  else if status = 402 then "quota_exceeded"
  else if status = 403 then "permission"
  else if status = 404 then "not_found"
  else if status = 413 then "request_too_large"
  else if 500 ≤ status then "server_error"
  else if mentions body ["context"] && mentions body ["length", "window", "too long"] then "context_length_exceeded"
  else "invalid_request"

/-- Whether a failed attempt counts against its deployment's health: no answer (0), 408, 429 or 5xx, or
an error of those classes inside a 200 answer. -/
def healthFailure (status : Nat) (cls : String) : Bool :=
  if status = 0 then true
  else if status = 200 then
    ["rate_limited", "quota_exceeded", "overloaded", "server_error", "timeout", "stream_interrupted"].contains cls
  else status = 408 ∨ status = 429 ∨ 500 ≤ status

/-- The data of the first line of a stream that has any; `fresh`: a line starts here. -/
def firstData : Bool → List Char → Option (List Char)
  | true, 'd' :: 'a' :: 't' :: 'a' :: ':' :: ' ' :: r => some (r.takeWhile fun c => c != '\n' && c != '\r')
  | true, 'd' :: 'a' :: 't' :: 'a' :: ':' :: r => some (r.takeWhile fun c => c != '\n' && c != '\r')
  | _, c :: r => firstData (c == '\n' || c == '\r') r
  | _, [] => none

/-- The JSON of a provider's error answer. That of a streamed call may come as an event of the stream. -/
def errorJson (read : String → Option Json) (body : String) : Option Json :=
  match read body with
  | some j => some j
  | none => (firstData true body.toList).bind fun l => read (String.ofList l)

/-- What a client may read of the message of a provider's error answer; "" when it has none. -/
def providerMessage (r : Redact) (body : Option Json) : String :=
  let top := (body.bind fields).getD []
  let m := pick ["message", "Message", "detail"] (inner "error" top)
  let m := if m = "" then pick ["message", "Message", "error", "error_description", "detail"] top else m
  if m = "" then "" else scrubMessage r 500 m

/-- A text that is a name: letters, digits, `_`, `-` and `.`, 64 of them at most; else "". What an error
quotes of a request is none. -/
def asName (s : String) : String :=
  if s.length ≤ 64 && s.toList.all fun c => c.isAlphanum || ['_', '-', '.'].contains c then s else ""

/-- Two names as one: `type/code`, or the one there is. -/
def twoNames (type code : String) : String :=
  if code = "" ∨ code = type then type else if type = "" then code else type ++ "/" ++ code

/-- What a provider calls its error: its type and its code, those that are names once cleaned. -/
def providerNames (r : Redact) (body : Option Json) : String :=
  let top := (body.bind fields).getD []
  let e := if (inner "error" top).isEmpty then top else inner "error" top
  twoNames (asName (scrubString r (getStr "type" e))) (asName (scrubString r (codeOf (get "code" e))))

/-- The code of the core's own error about a provider's answer; "" when the error is the provider's. -/
def coreFailure (error : Members) : String :=
  let p := inner "provant" error
  if getStr "origin" p ≠ "gateway" then ""
  else if getStr "rule" p = "malformed response: a turn with no part" then "upstream_empty"
  else if getStr "type" error = "stream_interrupted" then "upstream_reset"
  else "upstream_malformed"

/-- The status and the class of an error the core read inside a 200 answer: 200 when it has no status
of its own. The words of its message refine the class only when the provider named none. -/
def inBandFailure (error : Members) : Nat × String :=
  let p := inner "provant" error
  let cls := getStr "type" error
  if getStr "origin" p ≠ "provider" ∨ cls = "" then (200, "server_error")
  else match (get "status" p).bind Json.nat? with
    | none => (200, cls)
    | some n =>
      if n < 400 ∨ 600 ≤ n then (200, cls)
      else if absent "type" p && absent "code" error && cls = classify n "" then
        (n, classify n (getStr "message" error))
      else (n, cls)

/-- The message of an upstream failure's code; "" when it has none. -/
def failMessage (code : String) : String :=
  if code = "upstream_unreachable" then "The provider could not be reached."
  else if code = "upstream_reset" then "The provider's answer was cut off."
  else if code = "upstream_malformed" then "The provider's answer could not be read."
  else if code = "upstream_empty" then "The model gave no answer."
  else if code = "upstream_body_too_large" then "The provider's answer is larger than the gateway accepts."
  else if code = "client_gone" then "The client left before the answer."
  else ""

end Impl.Edge
