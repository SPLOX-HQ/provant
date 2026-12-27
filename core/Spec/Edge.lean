import Spec.Json
/-
The public edge: what a client may read of a provider's answer. The operator's hooks, the redaction
of the gateway's own secrets, the sealed continuation of a conversation. The functions that decide it
are in Impl/Edge/*, and Edge.lean proves its laws about those same functions. The host reads and
writes sockets and holds the sealing keys: it sends a client the pieces it is given here and
nothing else.
-/
namespace Spec.Edge
open Spec

/-- The client's API. -/
inductive Kind where
  | chat
  | responses
  deriving DecidableEq

/-! ## The operator's policy -/

/-- Which members a view shows: those of `allow` (all when none), never those of `deny`. -/
structure Fields where
  allow : Option (List String) := none
  deny : List String := []
  deriving DecidableEq

/-- What is shown of an answer, or of an event of a stream. -/
structure View where
  fields : Fields := {}
  items : Fields := {}
  parts : Fields := {}
  usage : Fields := {}
  /-- The event types shown; none: every type. -/
  events : Option (List String) := none
  /-- The gateway's own headers left out. -/
  headers : List String := []
  /-- The model is named as the client asked for it. -/
  model : Bool := false
  /-- The answer's id is the gateway's. -/
  id : Bool := false
  /-- The items' ids are the gateway's. -/
  itemIds : Bool := false
  /-- An event is written anew, without the provider's other lines. -/
  strip : Bool := false
  deriving DecidableEq

/-- What a client reads instead of a provider's failure: chosen by its status, the first that
matches. `statuses = []` matches every status. `event` is the Responses stream's form of `body`. -/
structure Rule where
  statuses : List Nat
  status : Nat
  body : Json
  event : List (String × Json)
  deriving DecidableEq

/-- An authenticated value of the caller. -/
inductive Source where
  | user
  | account
  | attribute (name : String)
  deriving DecidableEq

/-- What a request hook does to one option of the provider's request. -/
inductive Change where
  | remove
  | add (value : Json)
  | set (value : Json)
  | identity (source : Source) (fallback : Option Source)
  deriving DecidableEq

structure Edit where
  key : String
  change : Change
  deriving DecidableEq

/-- The hooks of one route. -/
structure Policy where
  request : List Edit := []
  response : View := {}
  event : View := {}
  errors : List Rule := []
  deriving DecidableEq

/-- The texts no client reads (secrets, provider addresses), the longest first, each with what
stands in its place. -/
structure Redact where
  words : List (String × String) := []

/-! ## One call -/

/-- What is fixed for a call to one target. -/
structure Call where
  kind : Kind
  /-- The model as the client asked for it. -/
  route : String
  /-- The gateway's request id: the key of the public item ids. -/
  request : String
  /-- The public id of the answer. -/
  id : String
  /-- The caller is authorized outside the gateway: its continuation state is sealed for it. -/
  guarded : Bool := false
  /-- The provider keeps no state: its own reasoning items are sealed and come back whole. -/
  native : Bool := false
  /-- The client is told nothing of a failed provider's own words. -/
  quiet : Bool := false
  /-- What the client asked and reads in the answer again: its tools, their choice, the form of the text. -/
  echo : List (String × Json) := []
  policy : Option Policy := none
  redact : Redact := {}

/-! ## What is written -/

/-- Whose key seals a value: `route`, the gateway's for the caller; `native`, the one bound to the
caller and to the provider account that wrote it; `handle`, that one, with one sealed text for one
value. -/
inductive Key where
  | route
  | native
  | handle
  deriving DecidableEq

/-- A JSON value with sealed strings in it. `seal`: the JSON string `head` followed by the sealed
text of `plain`, bound to `aad`. -/
inductive Doc where
  | json (j : Json)
  | seal (key : Key) (head aad plain : String)
  | obj (ms : List (String × Doc))
  | arr (xs : List Doc)

/-- A text for the client in pieces: written as it is, or sealed by the host. -/
inductive Piece where
  | text (s : String)
  | seal (key : Key) (aad plain : String)
  deriving DecidableEq

/-! ## Failures -/

/-- How an attempt failed, as the host or the core saw it. -/
inductive Fault where
  /-- The gateway's own credentials were refused, or not there. -/
  | unauthorized
  | unreachable
  | timeout
  /-- The answer was cut off. -/
  | reset
  | tooLarge
  /-- The client left before the answer began. -/
  | gone
  /-- An answer of a status other than 200, with its body. -/
  | status (body : String)
  /-- An answer that cannot be read, or may not be shown. -/
  | malformed
  /-- The core's error about an answer of status 200. -/
  | core (error : List (String × Json))
  /-- The error object of an answer of status 200 passed through. -/
  | inside (error : Json)

/-- What is told of an attempt that gave the client nothing. -/
structure Failure where
  /-- The error class the router goes by. -/
  cls : String
  message : String
  /-- The gateway's code when the provider's answer could not be used, else empty. -/
  code : String
  /-- The status the failure counts as; 0: no answer. -/
  seen : Nat
  /-- The status the operator's error rules match. -/
  status : Nat
  /-- Whether the deployment's health counts it; none: it tells nothing of the deployment. -/
  counts : Option Bool
  /-- What the provider called its error, its type and its code, for the gateway's log; empty: nothing
  that is a name. No client is told it. -/
  named : String := ""
  deriving DecidableEq

/-! ## Streams -/

/-- What becomes of one event of a stream. -/
inductive Shown where
  | nothing
  /-- Its text; `last`: it is the answer's closing event. -/
  | event (text : List Piece) (last : Bool)
  /-- The provider failed: the stream's last event. -/
  | failure (text : List Piece)
  /-- It may not be shown, not even in part. -/
  | refused

/-- Why a provider's stream is read no further. -/
inductive End where
  /-- The closing event of the answer came. -/
  | clean
  /-- It broke off. -/
  | cut
  /-- More content than the gateway forwards. -/
  | tooLarge
  /-- Its events contradict each other. -/
  | malformed
  /-- The provider's error event was its last. -/
  | failed
  /-- An event that may not be shown. -/
  | refused
  deriving DecidableEq

/-- What became of the charge of a stream that ended. -/
inductive Charge where
  | booked
  /-- No content: nothing to charge. -/
  | nothing
  | failed
  deriving DecidableEq

end Spec.Edge
