import Spec.PriceBooks
/-
What becomes of a call settled outside the gateway (`billing.settlement`). The host reports what
happened to the call; the amounts of its usage are those of Spec.PriceBooks.
-/
namespace Spec.Settle
open Spec.PriceBooks

/-- `postpaid`: nothing is agreed before the answer. `reserved`: an amount is held before dispatch. -/
inductive Policy where
  | postpaid
  | reserved
  deriving DecidableEq

inductive StreamEnd where
  | clean
  | cut
  | tooLarge
  deriving DecidableEq

/-- In the book selected at reserve: the amount held, and the amount of the actual usage. -/
structure Hold where
  held : Nat
  amount : Nat

/-- The evidence of an answer that was metered and priced. -/
structure Answer where
  /-- none: the answer was not streamed. -/
  stream : Option StreamEnd
  /-- The client left before the end. -/
  left : Bool
  /-- The public projection rejected a part of it. -/
  rejected : Bool
  /-- A count the provider did not report was estimated. -/
  estimated : Bool
  tokens : Buckets
  /-- The most the call may use, if known: the model's ceiling under `postpaid`, the bounds the hold
  was quoted for under `reserved`. -/
  ceiling : Option Buckets
  hold : Option Hold

/-- What became of the last attempt at a provider. -/
inductive Attempt where
  /-- No attempt was sent. -/
  | unsent
  /-- Sent, and no answer was priced. The provider's HTTP status, none when no answer came back.
  `left`: the client did not wait for one. -/
  | failed (status : Option Nat) (left : Bool)
  /-- Sent, answered and priced. -/
  | answered (a : Answer)

/-- Why a call that was sent is not debited. -/
inductive Reason where
  | projectionRejected
  | clientLeft
  | incompleteStream
  | estimatedUsage
  | exceedsReservation
  | usageOutsideContract
  | indeterminate
  deriving DecidableEq

/-- The name on the wire and in the usage export. -/
def Reason.name : Reason → String
  | .projectionRejected => "projection_rejected"
  | .clientLeft => "client_left"
  | .incompleteStream => "incomplete_stream"
  | .estimatedUsage => "estimated_usage"
  | .exceedsReservation => "exceeds_reservation"
  | .usageOutsideContract => "usage_outside_contract"
  | .indeterminate => "upstream_indeterminate"

inductive Verdict where
  /-- Debit the actual amount. -/
  | commit
  /-- Neither debit nor release before reconciliation. -/
  | review (why : Reason)
  /-- No debit. A hold is released. `why`: none when no provider worked on the call. -/
  | cancel (why : Option Reason)
  deriving DecidableEq

/-- An explicit rejection. A timeout, a redirect or a server error is none: work may have been done. -/
def Refused (status : Nat) : Prop := 400 ≤ status ∧ status ≤ 499 ∧ status ≠ 408

/-- No provider worked on the call. -/
def Unserved (t : Attempt) : Prop := t = .unsent ∨ ∃ s left, t = .failed (some s) left ∧ Refused s

/-- The stream was cut because its client left. -/
def Parted (a : Answer) : Prop := a.left = true ∧ a.stream = some .cut

/-- The client left before the usage was known. Nothing else is wrong with the answer. -/
def Stopped (t : Attempt) : Prop :=
  (∃ s, t = .failed s true) ∨ ∃ a, t = .answered a ∧ a.rejected = false ∧ Parted a

def Ended (a : Answer) : Prop := a.stream = none ∨ a.stream = some .clean

def Covered (a : Answer) : Prop := ∃ h, a.hold = some h ∧ h.amount ≤ h.held

def Contained (a : Answer) : Prop := ∃ c, a.ceiling = some c ∧ Within a.tokens c

/-- All that an automatic debit requires. -/
def Safe (p : Policy) (a : Answer) : Prop :=
  a.rejected = false ∧ Ended a ∧ a.estimated = false ∧ (p = .reserved → Covered a) ∧ Contained a

/-- The reason not to debit an answer. Each one wins over those below it. -/
def Why (p : Policy) (a : Answer) : Reason → Prop
  | .projectionRejected => a.rejected = true
  | .clientLeft => a.rejected = false ∧ Parted a
  | .incompleteStream => a.rejected = false ∧ ¬Parted a ∧ ¬Ended a
  | .estimatedUsage => a.rejected = false ∧ Ended a ∧ a.estimated = true
  | .exceedsReservation => a.rejected = false ∧ Ended a ∧ a.estimated = false ∧
      p = .reserved ∧ ¬Covered a
  | .usageOutsideContract => a.rejected = false ∧ Ended a ∧ a.estimated = false ∧
      (p = .reserved → Covered a) ∧ ¬Contained a
  | .indeterminate => False

/-! ## What the wallet confirms -/

/-- What a wallet is asked to do for a call. -/
inductive Operation where
  | reserve
  | commit
  | release
  deriving DecidableEq

/-- Its answer. -/
structure Ack where
  /-- The HTTP status; 0 when no answer came. -/
  status : Nat
  /-- The members of the body, when it is an object of texts. -/
  body : Option (List (String × String))

inductive Receipt where
  /-- Done. `book`: the one selected at reserve, else empty. -/
  | confirmed (book : String)
  /-- The caller may not spend; the status it is told. -/
  | denied (status : Nat)
  /-- Not known to be done: a debit or a release is asked for again. -/
  | unconfirmed

/-- The answer confirms the operation on the call `id`, and says nothing else. `books`: those offered. -/
def Confirms (op : Operation) (id : String) (books : List String) (a : Ack) (book : String) : Prop :=
  a.status = 200 ∧ ∃ ms, a.body = some ms ∧ ms.lookup "id" = some id ∧
    if op = .reserve then ms.length = 2 ∧ ms.lookup "book" = some book ∧ book ∈ books else ms.length = 1 ∧ book = ""

end Spec.Settle
