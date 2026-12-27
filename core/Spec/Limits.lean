import Spec.Router
import Spec.Billing
import Spec.PriceBooks
/-
Three limits of a call: how long a refused client is told to wait, which values a request may
supply for the records of the gateway, and the most tokens a reserved call is held for.
-/
namespace Spec.Limits

/-! ## The wait a client is told (`Retry-After`) -/

inductive Failure where
  /-- An attempt: the status the provider answered and its Retry-After header, read at `now`. -/
  | attempt (status : Nat) (header : String) (now : Nat)
  /-- An admission refused with `status`: the limit that refused it frees at `resets`. -/
  | refusal (status : Nat) (resets : Option Nat) (now : Nat)
  /-- A route without an answer: the status told to the client, the status and the wait (0: none) of
  each attempt, and what the router read: the config, the health table and the moment. -/
  | route (status : Nat) (attempts : List (Nat × Nat)) (config : Config) (health : List HealthEntry)
      (now : Nat)

/-- The most a client waits for a deployment to return: the cooldown, 60 seconds when there is none. -/
def longest (h : HealthCfg) : Nat := if h.cooldownSeconds = 0 then 60 else h.cooldownSeconds

/-- The health rule passes the deployment over for a pause or for its failures. -/
def Rests (K : Know) (d : String) : Prop :=
  (∃ t, K.unhealthy d = some (.paused t)) ∨ ∃ n, K.unhealthy d = some (.failing n)

/-- What is known `n` seconds later if nothing else happens. -/
def later (K : Know) (n : Nat) : Know := { K with now := K.now + n }

/-! ### What a Retry-After header asks for -/

/-- A decimal number (`12`, `1.5`, `.5`, `5e-05`); one below zero counts as zero. -/
def number (s : String) : Option Ratio := do
  let (minus, cs) := match s.toList with
    | '-' :: r => (true, r)
    | '+' :: r => (false, r)
    | r => (false, r)
  let (int, r) := cs.span Read.isDigit
  let (frac, r) := match r with
    | '.' :: r => r.span Read.isDigit
    | r => ([], r)
  let (e, rest) ← Read.exponent r
  if (int = [] ∧ frac = []) ∨ rest ≠ [] ∨ Read.bigExponent ≤ e.natAbs then none
  else
    let m := if minus then 0 else Read.digitsVal (int ++ frac)
    let k := e - frac.length
    some (if 0 ≤ k then ⟨m * 10 ^ k.toNat, 1⟩ else ⟨m, 10 ^ (-k).toNat⟩)

/-- A number of `least` to `most` digits. -/
def digits (least most : Nat) (s : String) : Option Nat :=
  if least ≤ s.length ∧ s.length ≤ most ∧ digitsOnly s.toList then some (Read.digitsVal s.toList) else none

def weekdays : List String :=
  ["monday", "tuesday", "wednesday", "thursday", "friday", "saturday", "sunday"]

def months : List String :=
  ["jan", "feb", "mar", "apr", "may", "jun", "jul", "aug", "sep", "oct", "nov", "dec"]

/-- `hh:mm:ss` as the second of the day. -/
def clock (s : String) : Option Nat :=
  match s.splitOn ":" with
  | [h, m, s] => do
    let h ← digits 1 2 h
    let m ← digits 2 2 m
    let s ← digits 2 2 s
    if h < 24 ∧ m < 60 ∧ s < 60 then some (h * 3600 + m * 60 + s) else none
  | _ => none

/-- Unix seconds; the days before 1970 count as its first. The calendar repeats every 400 years: a
day is looked for in it 2000 years later, where it has a number whatever the year. -/
def moment (y : Nat) (month : String) (d second : Nat) : Option Nat :=
  let m := months.idxOf month.toLower + 1
  if Billing.civilFromDays (Billing.daysFromCivil (y + 2000) m d) = (y + 2000, m, d) then
    some (Billing.daysFromCivil y m d * 86400 + second)
  else none

/-- The three forms of an HTTP date, the names of days and months in any case:
`Sun, 06 Nov 1994 08:49:37 GMT`, `Sunday, 06-Nov-94 08:49:37 GMT` and `Sun Nov  6 08:49:37 1994`. -/
def date (s : String) : Option Nat :=
  match (s.splitOn " ").filter (· ≠ "") with
  | [w, d, m, y, t, "GMT"] =>
    if weekdays.any fun x => (x.take 3).copy ++ "," = w.toLower then do
      moment (← digits 4 4 y) m (← digits 2 2 d) (← clock t)
    else none
  | [w, date, t, "GMT"] =>
    match date.splitOn "-", weekdays.any (· ++ "," = w.toLower) with
    | [d, m, y], true => do
      let y ← digits 2 2 y
      moment (if y < 69 then 2000 + y else 1900 + y) m (← digits 2 2 d) (← clock t)
    | _, _ => none
  | [w, m, d, t, y] =>
    if weekdays.any fun x => (x.take 3).copy = w.toLower then do
      moment (← digits 4 4 y) m (← digits 1 2 d) (← clock t)
    else none
  | _ => none

inductive Asks where
  | seconds (x : Ratio)
  /-- Unix seconds. -/
  | moment (t : Nat)

/-- A header of more than 64 bytes asks for nothing. -/
def asks (header : String) : Option Asks :=
  let h := header.trimAscii.copy
  if 64 < h.utf8ByteSize then none
  else (number h).map .seconds <|> (date h).map .moment

/-- `n` seconds are the least whole seconds, at least one, that do not end before what is asked. -/
def Asks.Met (now n : Nat) : Asks → Prop
  | .seconds x => 1 ≤ n ∧ x.num ≤ n * x.den ∧ (n = 1 ∨ (n - 1) * x.den < x.num)
  | .moment t => 1 ≤ n ∧ t ≤ now + n ∧ (n = 1 ∨ t = now + n)

/-- A wait of this many seconds is none: the clock of the health table counts to 2^63. -/
def never : Nat := 2 ^ 62

/-! ## The values a request supplies for the records -/

/-- A stored value: at most 256 bytes, no control character (U+0000 to U+001F, U+007F). -/
def Field (s : String) : Prop :=
  s.utf8ByteSize ≤ 256 ∧ ∀ c ∈ s.toList, 0x20 ≤ c.toNat ∧ c.toNat ≠ 0x7f

/-- The name of a label: 1 to 64 of A-Z a-z 0-9 _ . : - -/
def LabelName (s : String) : Prop :=
  1 ≤ s.length ∧ s.length ≤ 64 ∧ ∀ c ∈ s.toList,
    ('A' ≤ c ∧ c ≤ 'Z') ∨ ('a' ≤ c ∧ c ≤ 'z') ∨ ('0' ≤ c ∧ c ≤ '9') ∨ c ∈ ['_', '.', ':', '-']

/-- What a value supplied alone is for. -/
inductive Use where
  | value
  | label
  | keyName
  /-- Who a caller is: never empty. -/
  | identity

def Fits : Use → String → Prop
  | .value, s => Field s
  | .label, s => LabelName s
  | .keyName, s => Field s ∧ 1 ≤ s.utf8ByteSize ∧ s.utf8ByteSize ≤ 100
  | .identity, s => Field s ∧ s ≠ ""

/-- A member of a request's body. -/
inductive Member (α : Type) where
  | absent
  /-- Its bytes are not UTF-8. -/
  | garbled
  /-- It is of another type. -/
  | mistyped
  | given (v : α)

structure Tool where
  type : Option Json
  strict : Option Json

/-- What a request supplies, in its order. -/
structure Request where
  /-- The labels of the body; a value that is no string is its JSON text. -/
  metadata : Member (List (String × String))
  user : Member String
  /-- The tools of a Responses request. -/
  tools : List Tool
  /-- The headers that give a label or an id; none: the value is not UTF-8. -/
  headers : List (String × Option String)

/-- The name of the label a header gives. -/
def labelOf (header : String) : Option String :=
  if header.toLower.startsWith "x-label-" then some (header.drop 8).copy else none

/-- What the client is told: the code, the message and the member of the body that is wrong. -/
structure Refusal where
  code : String
  message : String
  param : Option String

def limitText : String := "at most 256 bytes of UTF-8 without control characters"

/-- The refusal of a user or an id that is not stored. -/
def unstored (code name : String) (param : Option String) : Refusal := ⟨code, name ++ ": " ++ limitText, param⟩

def Stored (v : Option String) : Prop := ∃ s, v = some s ∧ Field s

/-- A header of this name, in any case, has a value that is not stored. -/
def Bad (r : Request) (header : String) : Prop :=
  ∃ h ∈ r.headers, h.1.toLower = header.toLower ∧ ¬Stored h.2

/-- `b` refuses a label for its name, or else for its value, by the name shown for it. -/
def BadLabel (param : Option String) (name shown : String) (value : Option String) (b : Refusal) : Prop :=
  (¬LabelName name ∧ b = ⟨"invalid_label", "label names are 1 to 64 of A-Z a-z 0-9 _ . : -", param⟩) ∨
  (LabelName name ∧ ¬Stored value ∧
    b = ⟨"invalid_label", "label " ++ shown ++ ": a value is " ++ limitText, param⟩)

/-- What can be wrong with a request, in the order it is looked for, and the refusal that tells it. -/
def Wrong (r : Request) (b : Refusal) : Nat → Prop
  | 0 => r.metadata = .garbled ∧
      b = ⟨"invalid_label", "metadata: labels must be valid UTF-8", some "metadata"⟩
  | 1 => r.user = .garbled ∧ b = unstored "invalid_user" "user" (some "user")
  -- a function's `strict` that is not a boolean
  | 2 => ∃ (i : Nat) (t : Tool) (v : Json), r.tools[i]? = some t ∧ t.type = some (.str "function") ∧
      t.strict = some v ∧ v.bool? = none ∧
      b = ⟨"invalid_request", "strict must be a boolean", some ("tools[" ++ toString i ++ "].strict")⟩
  | 3 => (r.metadata = .mistyped ∧
        b = ⟨"invalid_label", "metadata must be an object of labels", some "metadata"⟩) ∨
      ∃ ls, r.metadata = .given ls ∧ ∃ l ∈ ls, BadLabel (some "metadata") l.1 l.1 (some l.2) b
  | 4 => ∃ h ∈ r.headers, ∃ n, labelOf h.1 = some n ∧ BadLabel none n n.toLower h.2 b
  | 5 => (r.user = .mistyped ∨ ∃ u, r.user = .given u ∧ ¬Field u) ∧
      b = unstored "invalid_user" "user" (some "user")
  | 6 => Bad r "X-User-Id" ∧ b = unstored "invalid_user" "X-User-Id" none
  | 7 => Bad r "X-Request-Id" ∧ b = unstored "invalid_request_id" "X-Request-Id" none
  | 8 => Bad r "Idempotency-Key" ∧ b = unstored "invalid_idempotency_key" "Idempotency-Key" none
  | _ => False

/-! ## The most tokens a reserved call is held for -/

open PriceBooks (Buckets Within)

/-- A call before its amount is held. -/
structure Reserved where
  /-- The model's context window and its `max_output`; none: not a whole number. -/
  context : Option Nat
  output : Option Nat
  /-- The contract of the deployment (`text_bound_overhead`): a prompt of inline text counts for no
  more tokens than its body has bytes, and this many. -/
  overhead : Option Nat
  /-- The body sent to the provider. -/
  body : String
  /-- What is held since an earlier attempt. -/
  held : Option Buckets

/-- Within the whole numbers that every host counts exactly. -/
def Counts (n : Nat) : Prop := 1 ≤ n ∧ n ≤ 2 ^ 52

/-- Each input bucket is at most the context, each output bucket at most `max_output`. -/
def ceiling (context output : Nat) : Buckets := ⟨context, context, context, output, output⟩

inductive Hold where
  /-- The model has no ceiling, and nothing can be held. -/
  | missing
  | hold (b : Buckets)
  /-- What is held covers this attempt too. -/
  | reuse
  | conflict

/-- The members that hold neither text nor a limit. -/
def settings : List String :=
  ["model", "stream", "temperature", "top_p", "frequency_penalty", "presence_penalty", "seed", "stop",
    "stream_options", "reasoning_effort", "parallel_tool_calls"]

def limits : List String := ["max_tokens", "max_completion_tokens", "max_output_tokens"]
def prompts : List String := ["messages", "input"]
def instructions : List String := ["instructions", "system"]

/-- The members of a body that asks for nothing outside it. -/
def listed : List String := settings ++ limits ++ prompts ++ instructions ++ ["store"]

/-- An object with no member but those of `names`, none twice. -/
def Only (names : List String) (j : Json) (ms : List (String × Json)) : Prop :=
  (∃ o, j = .obj o ∧ o.toList = ms) ∧ (∀ m ∈ ms, m.1 ∈ names) ∧ (ms.map (·.1)).Nodup

/-- A text and its type, and nothing else. -/
def Part (j : Json) : Prop :=
  ∃ ms, Only ["type", "text"] j ms ∧ (∃ s, ("text", .str s) ∈ ms) ∧
    ∃ t, ("type", .str t) ∈ ms ∧ t.trimAscii.copy ∈ ["text", "input_text", "output_text"]

/-- A message of text alone. -/
def Message (j : Json) : Prop :=
  ∃ ms, Only ["type", "role", "content"] j ms ∧ (∀ v, ("type", v) ∈ ms → v = .str "message") ∧
    (∃ r ∈ ["system", "developer", "user", "assistant"], ("role", .str r) ∈ ms) ∧
    ∃ c, ("content", c) ∈ ms ∧ ((∃ s, c = .str s) ∨
      ∃ is, c = .arr is ∧ is.toList ≠ [] ∧ ∀ p ∈ is.toList, Part p)

def Prompt (j : Json) : Prop :=
  (∃ s, j = .str s) ∨ ∃ is, j = .arr is ∧ is.toList ≠ [] ∧ ∀ m ∈ is.toList, Message m

/-- A body whose text is all inside it: no file, image, tool or stored context. -/
def Inline (j : Json) : Prop :=
  ∃ ms, Only listed j ms ∧
    (∃ m ∈ ms, m.1 ∈ prompts) ∧ (∀ m ∈ ms, m.1 ∈ prompts → Prompt m.2) ∧
    (∀ m ∈ ms, m.1 ∈ instructions → ∃ s, m.2 = .str s) ∧
    (∀ m ∈ ms, m.1 = "store" → m.2 = .bool false)

end Spec.Limits
