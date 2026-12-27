import Impl.Edge.Send
import Impl.Limits.Fields
/-
Impl.Edge.Access: whether a caller authorized outside the gateway comes in, and as whom. The host
checks the signature of its token, reads every JSON text in one way only, and asks the authority.
-/
namespace Impl.Edge
open Spec Spec.Edge

/-- A name of at most `most` bytes: not empty, no control character, no space at either end. -/
def isName (most : Nat) (s : String) : Bool :=
  s ≠ "" && s.utf8ByteSize ≤ most && s.trimAscii.copy = s &&
    s.toList.all fun c => 0x20 ≤ c.toNat && !(0x7f ≤ c.toNat && c.toNat ≤ 0x9f)

/-! ## The request -/

/-- What a caller sends, as the host reads it. -/
structure Arrival where
  /-- none: an API no caller from outside may use. -/
  kind : Option Kind
  /-- The model is a route of the gateway. -/
  known : Bool
  /-- The body can be read in one way only. -/
  clear : Bool
  /-- The name of each header line, in lower case. -/
  headers : List String
  /-- The request's own members, an array or an object standing as null. -/
  members : Members

/-- The headers only a server may send. -/
def serverHeaders : List String := ["x-user-id", "x-gateway-secret"]

/-- Why the request goes no further, before anyone is asked about its caller. -/
def arrival (a : Arrival) : Option Reply :=
  if a.kind.isNone || !a.known then
    some (refusal 404 "model_not_found" "model_not_found" "This model is not available.")
  else if !a.clear || 1 < a.headers.count "idempotency-key" then
    some (refusal 400 "invalid_request" "invalid_request" "Ambiguous request.")
  else match caller a.members with
    | some r => some r
    | none =>
      if a.headers.any serverHeaders.contains then
        some (refusal 400 "reserved_field" "reserved_field" "A server-owned header cannot be supplied by the caller.")
      else none

/-! ## The token -/

/-- Who issues the tokens the operator trusts. -/
structure Issuer where
  name : String
  /-- Whom a token has to be meant for; empty: the operator names no one. -/
  audience : String := ""

/-- A whole number of 64 bits. -/
def whole64 : Json → Option Int
  | .num m 0 => if -2 ^ 63 ≤ m ∧ m < 2 ^ 63 then some m else none
  | _ => none

/-- Whom a token is meant for: one name, or some. -/
def audiences : Json → Option (List String)
  | .str s => some [s]
  | .arr is => is.toList.mapM Json.str?
  | _ => none

/-- `nbf`, when it is there, has come. -/
def begun (now : Int) : Option Json → Bool
  | none => true
  | some v => (whole64 v).any (· ≤ now)

/-- By its `aud` the token is meant for the gateway. -/
def meant (i : Issuer) : Option Json → Bool
  | none => i.audience == ""
  | some v => (audiences v).any fun xs =>
    !xs.isEmpty && xs.all (isName 1024) && (i.audience == "" || xs.contains i.audience)

/-- The claims of a token hold at `now`. -/
def holds (i : Issuer) (now : Int) (claims : Members) : Bool :=
  get "iss" claims == some (.str i.name) && ((get "exp" claims).bind whole64).any (now < ·) &&
    begun now (get "nbf" claims) && meant i (get "aud" claims)

/-! ## The caller -/

/-- Who the authority says the caller is. -/
structure Principal where
  user : String
  account : String
  attributes : List (String × String) := []

/-- What the ids of the users start with that the gateway names itself, after its keys. -/
def ownUser : String := "key:"

def attrOf (m : String × Json) : Option (String × String) :=
  m.2.str?.bind fun s => if Impl.Limits.labelName m.1 && isName 256 s then some (m.1, s) else none

/-- none: they are not at most 32 texts with a label's name each. -/
def attributesOf : Option Json → Option (List (String × String))
  | none => some []
  | some v => (members v).bind fun ms => if ms.length ≤ 32 then ms.mapM attrOf else none

/-- The members of the authority's answer. -/
def grantKeys : List String := ["allowed", "user", "account", "model", "attributes"]

/-- The caller an answer lets use `model`; none: it is no such answer. -/
def principalOf (model : String) (answer : Members) : Option Principal :=
  if get "allowed" answer ≠ some (.bool true) ∨ get "model" answer ≠ some (.str model) ∨
      !answer.all (grantKeys.contains ·.1) then none
  else match (get "user" answer).bind Json.str?, (get "account" answer).bind Json.str?,
      attributesOf (get "attributes" answer) with
    | some user, some account, some attributes =>
      if isName 256 user && !user.startsWith ownUser && isName 256 account then some ⟨user, account, attributes⟩ else none
    | _, _, _ => none

/-- What the authority says of the caller of `model`. `status`: that of its answer, 0 when none came. -/
def admitted (model : String) (status : Nat) (answer : Option Json) : Except Reply Principal :=
  let said := (answer.bind members).getD []
  if status = 401 then .error (refusal 401 "invalid_request_error" "invalid_api_key" "Incorrect API key provided.")
  else if status = 402 then
    .error (refusal 402 "insufficient_quota" "insufficient_quota" "No spending authorization for this request.")
  else if status = 403 ∨ status = 404 ∨ (status = 200 ∧ get "allowed" said = some (.bool false)) then
    .error (refusal (if status = 404 then 404 else 403) "access_denied" "access_denied"
      "The model is not available to this caller.")
  else match if status = 200 then principalOf model said else none with
    | some p => .ok p
    | none => .error (refusal 503 "authorization_unavailable" "authorization_unavailable" "Authorization unavailable.")

namespace Principal

/-- The labels of its calls. An attribute whose label would have too long a name gives none. -/
def labels (p : Principal) : List (String × String) :=
  (("identity.account", p.account) :: p.attributes.map fun a => ("identity.attr." ++ a.1, a.2)).filter
    (Impl.Limits.labelName ·.1)

/-- The texts whose digest its conversations and its idempotency keys are kept under. `names`: the
attributes the operator tells callers apart by, besides the issuer, the user and the account. -/
def scope (issuer : String) (names : List String) (p : Principal) : List String :=
  issuer :: p.user :: p.account :: names.flatMap fun k => [k, (p.attributes.lookup k).getD ""]

end Principal

end Impl.Edge
