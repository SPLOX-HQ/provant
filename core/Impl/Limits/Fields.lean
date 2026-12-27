import Spec.Limits
/-
The `fields` command: which values a request may supply for the records of the gateway. The first
thing wrong is the answer.
-/
namespace Impl.Limits
open Spec Spec.Limits

def field (s : String) : Bool :=
  s.utf8ByteSize ≤ 256 && s.toList.all fun c => 0x20 ≤ c.toNat && c.toNat != 0x7f

def labelName (s : String) : Bool :=
  1 ≤ s.length && s.length ≤ 64 && s.toList.all fun c =>
    ('A' ≤ c && c ≤ 'Z') || ('a' ≤ c && c ≤ 'z') || ('0' ≤ c && c ≤ '9') || ['_', '.', ':', '-'].contains c

def fits : Use → String → Bool
  | .value, s => field s
  | .label, s => labelName s
  | .keyName, s => field s && 1 ≤ s.utf8ByteSize && s.utf8ByteSize ≤ 100
  | .identity, s => field s && s != ""

/-- A label, by the name shown for it. -/
def labelled (param : Option String) (name shown : String) (value : Option String) : Option Refusal :=
  if !labelName name then
    some ⟨"invalid_label", "label names are 1 to 64 of A-Z a-z 0-9 _ . : -", param⟩
  else if !value.any field then
    some ⟨"invalid_label", "label " ++ shown ++ ": a value is " ++ limitText, param⟩
  else none

def metadataBytes (r : Request) : Option Refusal :=
  match r.metadata with
  | .garbled => some ⟨"invalid_label", "metadata: labels must be valid UTF-8", some "metadata"⟩
  | _ => none

def badUser : Refusal := unstored "invalid_user" "user" (some "user")

def userBytes (r : Request) : Option Refusal :=
  match r.user with
  | .garbled => some badUser
  | _ => none

/-- Checked on its own: a Responses request can be passed on unread. -/
def loose (t : Limits.Tool) : Bool :=
  (t.type.bind Json.str?) == some "function" && t.strict.any fun v => v.bool?.isNone

def strict (r : Request) : Option Refusal :=
  (r.tools.findIdx? loose).map fun i =>
    ⟨"invalid_request", "strict must be a boolean", some ("tools[" ++ toString i ++ "].strict")⟩

def metadata (r : Request) : Option Refusal :=
  match r.metadata with
  | .mistyped => some ⟨"invalid_label", "metadata must be an object of labels", some "metadata"⟩
  | .given ls => ls.findSome? fun l => labelled (some "metadata") l.1 l.1 (some l.2)
  | _ => none

def labels (r : Request) : Option Refusal :=
  r.headers.findSome? fun h => (labelOf h.1).bind fun n => labelled none n n.toLower h.2

def user (r : Request) : Option Refusal :=
  match r.user with
  | .mistyped => some badUser
  | .given u => if field u then none else some badUser
  | _ => none

/-- The ids a header gives. -/
def ident (code name : String) (r : Request) : Option Refusal :=
  if r.headers.any fun h => h.1.toLower == name.toLower && !h.2.any field then some (unstored code name none)
  else none

/-- The checks in the order of `Wrong`. -/
def checks : List (Request → Option Refusal) :=
  [metadataBytes, userBytes, strict, metadata, labels, user, ident "invalid_user" "X-User-Id",
    ident "invalid_request_id" "X-Request-Id", ident "invalid_idempotency_key" "Idempotency-Key"]

/-- The first refusal; none: the request is accepted. -/
def check (r : Request) : Option Refusal := checks.findSome? (· r)

end Impl.Limits
