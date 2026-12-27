import Spec.PriceBooks
/-
Abstract wallet effects for ONE request id. The offer is the snapshot captured at admission;
`selected` is the index of the book chosen at reserve. The abstract wallet serializes operations
for this id and supplies currently spendable funds. We model effects, not HTTP acknowledgements:
a retry and a conflicting replay after a terminal decision both have no further effect.
Review freezes a hold for reconciliation. No recovery, persistence or concurrency code is verified.
-/
namespace PriceBooks.Settlement
open Spec.PriceBooks

abbrev Calculator := Buckets → List Book → List Nat

structure Offer where
  version : String
  books : List Book
  selected : Nat
  upper : Buckets

structure Hold where
  offer : Offer
  cap : Nat

structure Bill where
  version : String
  selected : Nat
  usage : Buckets
  amounts : List Nat

inductive Op where
  | reserve (offer : Offer) (available : Nat)
  | commit (bill : Bill)
  | release
  | review

inductive State where
  | fresh
  | held (h : Hold)
  | paid (h : Hold) (bill : Bill)
  | released (h : Option Hold)
  | review (h : Hold)

/-- The immutable record of a successful reservation, even when no funds remain held. -/
def State.pin : State → Option Hold
  | .fresh => none
  | .held h | .paid h _ | .review h => some h
  | .released h => h

/-- Count actual holds and debits (including zero-valued ones), not deliveries. -/
inductive Effect where
  | hold (h : Hold)
  | debit (bill : Bill) (amount : Nat)

abbrev Result := State × List Effect
abbrev Step := State → Op → Result

/-- Compute reserve and actuals from the same books. Reject bad selections, conflicting amounts
and version changes. An exact but excessive bill goes to review, never a clipped debit. -/
def step (price : Calculator) : Step
  | .fresh, .reserve o available =>
    match (price o.upper o.books)[o.selected]? with
    | some n => if n ≤ available then (.held ⟨o, n⟩, [.hold ⟨o, n⟩]) else (.fresh, [])
    | none => (.fresh, [])
  | .fresh, .release => (.released none, [])
  | .held h, .commit c =>
    if c.version = h.offer.version ∧ c.selected = h.offer.selected ∧
        c.amounts = price c.usage h.offer.books then
      match c.amounts[c.selected]? with
      | some n => if n ≤ h.cap then (.paid h c, [.debit c n]) else (.review h, [])
      | none => (.held h, [])
    else (.held h, [])
  | .held h, .release => (.released (some h), [])
  | .held h, .review => (.review h, [])
  | s, _ => (s, [])

/-- Deliver an arbitrary finite sequence, including retries, races resolved in either order,
and operations with different offers or versions. -/
def run (next : Step) : State → List Op → Result
  | s, [] => (s, [])
  | s, x :: xs =>
    let (s', now) := next s x
    let (last, later) := run next s' xs
    (last, now ++ later)

/-- Only the offered book at the selected index, quoted at the upper bounds, can be held. -/
def Reserved (h : Hold) (available : Nat) : Prop :=
  h.cap ≤ available ∧ ∃ b, h.offer.books[h.offer.selected]? = some b ∧ Amount h.offer.upper b h.cap

/-- The debit is the exact selected amount at the original version, not a new price or a cap. -/
def Charged (h : Hold) (c : Bill) (n : Nat) : Prop :=
  c.version = h.offer.version ∧ c.selected = h.offer.selected ∧
  Prices c.usage h.offer.books c.amounts ∧ c.amounts[c.selected]? = some n ∧ n ≤ h.cap

/-- Every prefix preserves the pin. At most one debit, no second hold. -/
def AfterHold (h : Hold) (r : Result) : Prop :=
  r.1.pin = some h ∧ (r.2 = [] ∨ ∃ c n, r = (.paid h c, [.debit c n]) ∧ Charged h c n)

/-- Starting with the chosen, affordable offer captured at admission, arbitrary subsequent
operations cannot change the version, books, selection or cap of that particular offer. -/
def Pinned (next : Step) : Prop :=
  ∀ (h : Hold) (available : Nat) (ops : List Op), Reserved h available →
    let r := run next .fresh (.reserve h.offer available :: ops)
    ∃ rest, r.2 = .hold h :: rest ∧ AfterHold h (r.1, rest)

/-- From fresh: either no effects, or exactly one successful reserve followed by `AfterHold`. -/
def Safe (ops : List Op) (r : Result) : Prop :=
  ((r.1 = .fresh ∨ r.1 = .released none) ∧ r.2 = []) ∨
  ∃ h available rest, Op.reserve h.offer available ∈ ops ∧ Reserved h available ∧
    r.2 = .hold h :: rest ∧ AfterHold h (r.1, rest)

/-- Positive behavior as well as safety: an affordable quote reserves exactly its price. A
matching bill settles exactly or goes to review. Within the quoted bounds it always settles. -/
def Fulfills (price : Calculator) (next : Step) : Prop :=
  ∀ (o : Offer) (available : Nat) (u : Buckets) (b : Book) (cap n : Nat),
    o.books[o.selected]? = some b → Amount o.upper b cap → Amount u b n → cap ≤ available →
    let h := Hold.mk o cap
    let c := Bill.mk o.version o.selected u (price u o.books)
    next .fresh (.reserve o available) = (.held h, [.hold h]) ∧
    (Within u o.upper → n ≤ cap) ∧
    next (.held h) (.commit c) =
      (if n ≤ cap then (.paid h c, [.debit c n]) else (.review h, []))

end PriceBooks.Settlement
