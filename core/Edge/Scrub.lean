import Edge.Scrub.Value
import Edge.Scrub.Class
/-
The gate of the cleaned errors: what `correct` says of the functions the core runs. A text a client
reads of an error is a fixed one (the generic message of the status, `[internal]`), or has no hidden
word and no URL in it; an error answer has one shape; a provider's failure has one of the known
classes. The words of these laws are defined in Edge/Scrub/Text.lean (`Within`, `HasUrl`, `Safe`,
`Quiet`, `Trimmed`), Edge/Scrub/Value.lean (`Text`, `Name`, `said`, `saidType`, `saidParam`, `saidCode`, `fixed`) and
Edge/Scrub/Class.lean (`Telling`, `Mentions`).

Not stated: that no network address is left. One stays where the text goes on right after another,
as in `[::1]:80a.example:99`.
-/
namespace Edge.Scrub
open Spec Spec.Edge
open Impl.Edge (Members get getStr uniq object array)
open Impl.Edge.Scrub (fold space inner absent)

structure Correct (redact : List String → List String → Redact) (text : Redact → String → String)
    (leaky : String → Bool) (generic : Nat → String) (message : Redact → Nat → String → String)
    (value : Redact → Json → Json) (literal : Redact → Json → Bool)
    (shape : Redact → Nat → Option Json → Bool → Json) (event : Redact → Members → Members)
    (classify : Nat → String → String) (health : Nat → String → Bool)
    (provider : Redact → Option Json → String) (core : Members → String)
    (inBand : Members → Nat × String) (fail : String → String) : Prop where
  /-- The hidden words are the secrets and the places of four bytes or more, without the white space
  around them; one that is both is a secret. -/
  hidden : ∀ secrets places t mark, (t, mark) ∈ (redact secrets places).words ↔
    4 ≤ t.utf8ByteSize ∧ ((mark = "[redacted]" ∧ ∃ s ∈ secrets, Trimmed s t) ∨
      (mark = "[provider]" ∧ (∃ s ∈ places, Trimmed s t) ∧ ¬ ∃ s ∈ secrets, Trimmed s t))
  longest : ∀ secrets places,
    (redact secrets places).words.Pairwise fun a b => b.1.utf8ByteSize ≤ a.1.utf8ByteSize
  /-- A message is the generic one, or has nothing in it that is not for a client. -/
  safe : ∀ r st m, message r st m = generic st ∨ Safe r (message r st m)
  short : ∀ r st m, (message r st m).utf8ByteSize ≤ 500
  /-- It is as much of the cleaned text as 500 bytes hold. -/
  cut : ∀ r st m, message r st m = generic st ∨ ∃ rest, (text r m).toList = (message r st m).toList ++ rest ∧
    ∀ c ∈ rest.head?, 500 < (message r st m).utf8ByteSize + c.utf8Size
  blank : ∀ r st m, (∀ c ∈ m.toList, space c) → message r st m = generic st
  leaked : ∀ r st m, leaky m → message r st m = generic st
  phrase : ∀ m, ∀ p ∈ phrases, (∃ a b, m.toList.map fold = a ++ p.toList ++ b) → leaky m
  /-- A message with nothing to hide is left as it is. -/
  plain : ∀ r st m, (∀ w ∈ r.words, ¬ Within w.1 m) → (∀ c ∈ m.toList, Quiet c) → leaky m = false →
    (∃ c ∈ m.toList, space c = false) → m.utf8ByteSize ≤ 500 → message r st m = m
  /-- No text of a value, however deep, is shown with a hidden word or a URL in it. -/
  texts : ∀ r j s, Text s (value r j) → s = "[internal]" ∨ Safe r s
  /-- One with nothing to hide is left as it is, and so is all that is no text. -/
  string : ∀ r s, (∀ w ∈ r.words, ¬ Within w.1 s) → (∀ c ∈ s.toList, Quiet c) → leaky s = false →
    value r (.str s) = .str s
  items : ∀ r is, value r (.arr is) = array (is.toList.map (value r))
  members : ∀ r ms, value r (.obj ms) = object ((uniq ms.toList).map fun m => (m.1, value r m.2))
  other : ∀ r j, ((∀ s, j ≠ .str s) ∧ (∀ is, j ≠ .arr is) ∧ ∀ ms, j ≠ .obj ms) → value r j = j
  /-- A public literal is what `value` leaves unchanged, and its names can be shown too. -/
  literals : ∀ r j, literal r j → value r j = j ∧ ∀ s, Text s j ∨ Name s j → Safe r s
  /-- An error answer has one shape: one of six types, the cleaned message, and data of the gateway's
  own whose texts are cleaned. `param`, `code` and the class are the body's. -/
  form : ∀ r st body hadText, ∃ typ param code data,
    shape r st body hadText = Json.objOf [("error", Json.objOf [("message", .str (message r st (said body))),
      ("type", .str typ), ("param", param), ("code", code), ("provant", Json.objOf data)])] ∧
    typ ∈ types ∧ (param = .null ∨ param = .str (saidParam body)) ∧
    (code = .null ∨ code = .str (saidCode body) ∨ code = .str "unsupported_for_target") ∧ (get "origin" data).isSome ∧
    ∀ m ∈ data, ∀ s, Text s m.2 → s = "[internal]" ∨ Safe r s ∨
      (m.1 = "origin" ∧ (s = "gateway" ∨ s = "provider")) ∨ (m.1 = "class" ∧ s = saidType body)
  /-- A body that is no JSON object says nothing: neither what it is nor that it is there. -/
  unread : ∀ r st body hadText hadText', (∀ ms, body ≠ some (.obj ms)) →
    shape r st body hadText = shape r st none hadText' ∧ message r st (said body) = generic st
  /-- An event leaves with its texts cleaned: an `error` as it is, a `response.failed` with its error
  cleaned, any other in the one shape. -/
  errorEvent : ∀ r ms, getStr "type" ms = "error" → (event r ms).map (·.1) = ms.map (·.1) ∧
    ∀ m ∈ event r ms, ∀ s, Text s m.2 → s = "[internal]" ∨ s = generic 502 ∨ Safe r s
  failedEvent : ∀ r ms, getStr "type" ms = "response.failed" → ∀ resp err,
    ("response", Json.obj resp) ∈ event r ms → ("error", Json.obj err) ∈ resp.toList →
    ∀ m ∈ err.toList, ∀ s, Text s m.2 → s = "[internal]" ∨ s = generic 502 ∨ Safe r s
  otherEvent : ∀ r ms, getStr "type" ms ≠ "error" → getStr "type" ms ≠ "response.failed" →
    ∃ body, Json.objOf (event r ms) = shape r 502 body true
  /-- No text of it is shown with a hidden word or a URL in it either: the type, the code and the
  parameter the provider gave its error are cleaned as the message is. -/
  otherTexts : ∀ r ms, getStr "type" ms ≠ "error" → getStr "type" ms ≠ "response.failed" → ∀ m ∈ event r ms,
    ∀ s, Text s m.2 → s = "" ∨ s = "[internal]" ∨ s = generic 502 ∨ Safe r s ∨ s ∈ fixed
  /-- What stands beside the error in such an event is not shown. -/
  beside : ∀ r ms ms', getStr "type" ms ≠ "error" → getStr "type" ms ≠ "response.failed" →
    getStr "type" ms' ≠ "error" → getStr "type" ms' ≠ "response.failed" →
    ms.filter (·.1 = "error") = ms'.filter (·.1 = "error") → event r ms = event r ms'
  classes : ∀ st body, ∃ c : ErrorClass, classify st body = c.name
  alone : ∀ st body body', Telling st → classify st body = classify st body'
  /-- The one refinement of a 429: a quota, when its text says so. -/
  quota : ∀ body, (classify 429 body = "quota_exceeded" ↔ Mentions body "quota" ∨ Mentions body "credit") ∧
    (classify 429 body = "quota_exceeded" ∨ classify 429 body = "rate_limited")
  counted : ∀ st cls, health st cls ↔ st = 0 ∨ st = 408 ∨ st = 429 ∨ 500 ≤ st ∨ (st = 200 ∧ cls ∈
    ["rate_limited", "quota_exceeded", "overloaded", "server_error", "timeout", "stream_interrupted"])
  /-- What is shown of a provider's message is a message. -/
  provided : ∀ r body, provider r body = "" ∨ ∃ m, provider r body = message r 500 m
  /-- An error of the core's own has a code, and the code a message. -/
  coded : ∀ e, (core e = "" ↔ getStr "origin" (inner "provant" e) ≠ "gateway") ∧ (core e ≠ "" → fail (core e) ≠ "")
  status : ∀ e, (inBand e).1 = 200 ∨ (400 ≤ (inBand e).1 ∧ (inBand e).1 < 600)
  /-- An error whose provider named a type or a code keeps its class. -/
  named : ∀ e, absent "type" (inner "provant" e) = false ∨ absent "code" e = false →
    (inBand e).2 = getStr "type" e ∨ inBand e = (200, "server_error")

theorem correct : Correct Impl.Edge.redact Impl.Edge.scrubText Impl.Edge.leaky Impl.Edge.genericMessage
    Impl.Edge.scrubMessage Impl.Edge.scrubValue Impl.Edge.publicLiteral Impl.Edge.shapeError
    Impl.Edge.cleanEventError Impl.Edge.classify Impl.Edge.healthFailure Impl.Edge.providerMessage
    Impl.Edge.coreFailure Impl.Edge.inBandFailure Impl.Edge.failMessage where
  hidden := hidden
  longest := longest
  safe := message_safe
  short := message_short
  cut := message_longest
  blank := message_blank
  leaked := message_leaky
  phrase := fun m p hp h => leaky_phrase m p hp h
  plain := message_plain
  texts := value_safe
  string := fun r s hw hq hl => by rw [value_string, string_plain r s hw hq hl]
  items := value_array
  members := value_object
  other := value_other
  literals := fun r j h => ⟨literal_unchanged r j h, literal_safe r j h⟩
  form := shape_form
  unread := fun r st body h h' hb => shape_unread r st body hb h h'
  errorEvent := fun r ms h => by
    have : Impl.Edge.cleanEventError r ms = Impl.Edge.Scrub.scrubError r ms := by
      unfold Impl.Edge.cleanEventError; exact ite_eq_left h
    rw [this]; exact error_safe r ms
  failedEvent := event_failed
  otherEvent := event_other
  otherTexts := event_texts
  beside := event_beside
  classes := classes
  alone := alone
  quota := quota_iff
  counted := health_iff
  provided := provider_message
  coded := core_coded
  status := inBand_status
  named := inBand_named

end Edge.Scrub
