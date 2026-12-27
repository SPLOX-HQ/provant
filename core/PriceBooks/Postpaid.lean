import PriceBooks.Settlement
/-
Abstract postpaid settlement for ONE request id. Assume durable, serialized transitions for
this id, including an atomic debit + receipt, and dispatch only on the dispatch permission.
`authenticated` comes from trusted authorization, not the proposed intent. The principal stands
for the full authenticated payer scope. The configured version and ordered books bind the book
names and units by position, as in Spec.PriceBooks. There is no quote, hold or upfront choice.

The first observation after dispatch is the trusted disposition of this call. Measured totals
include their details: cache reads and writes are distinct parts of input, reasoning is part of
output. The adapter must supply truthful totals and classification; ambiguity must be reported
as such. We check the partition arithmetically, not the provenance of real tokens. No proof of
transport, authentication, storage, recovery, cross-id balances or a hard spending limit.
-/
namespace PriceBooks.Postpaid
open Spec.PriceBooks
open Settlement (Calculator)

structure Binding where
  principal : String
  model : String
  deriving DecidableEq

structure Intent where
  binding : Binding
  version : String
  books : List Book
  deriving DecidableEq

structure Meter where
  inputTotal : Nat
  cacheRead : Nat
  cacheWrite : Nat
  outputTotal : Nat
  reasoning : Nat

inductive Evidence where
  | measured (m : Meter)
  | unknown
  | estimated (estimate : Buckets)
  | ambiguous

/-- The five disjoint counts must reconstruct both measured totals with the exact details. -/
def Measured (e : Evidence) (u : Buckets) : Prop :=
  match e with
  | .measured m =>
    u.input + u.cacheRead + u.cacheWrite = m.inputTotal ∧
    u.cacheRead = m.cacheRead ∧ u.cacheWrite = m.cacheWrite ∧
    u.output + u.reasoning = m.outputTotal ∧ u.reasoning = m.reasoning
  | _ => False

def normalize : Evidence → Option Buckets
  | .measured m =>
    if m.cacheRead + m.cacheWrite ≤ m.inputTotal ∧ m.reasoning ≤ m.outputTotal then
      some ⟨m.inputTotal - (m.cacheRead + m.cacheWrite), m.cacheRead, m.cacheWrite,
            m.outputTotal - m.reasoning, m.reasoning⟩
    else none
  | _ => none

/-- Canonical commit identity, including the schedule denoted by the version. Equality here
is on decoded fields, not wire bytes. It contains no receiver decision. -/
structure Bill where
  intent : Intent
  usage : Buckets
  amounts : List Nat
  deriving DecidableEq

def invoice (price : Calculator) (p : Intent) (u : Buckets) : Bill :=
  ⟨p, u, price u p.books⟩

/-- Local receiver inputs at settlement, not fields provided by the sender. -/
structure Choice where
  index : Nat
  available : Option Nat

structure Receipt where
  bill : Bill
  index : Nat
  amount : Nat
  debit : Nat

def receipt (b : Bill) (c : Choice) (n : Nat) : Receipt :=
  ⟨b, c.index, n, match c.available with | none => n | some funds => min n funds⟩

inductive Op where
  | intent (authenticated : Option Binding) (p : Intent)
  | dispatch (p : Intent)
  | observe (e : Evidence)
  | commit (request : Bill) (receiver : Choice)

inductive State where
  | fresh
  | pinned (p : Intent)
  | sent (p : Intent)
  | ready (b : Bill)
  | review (p : Intent)
  | paid (r : Receipt)

def State.pin : State → Option Intent
  | .fresh => none
  | .pinned p | .sent p | .review p => some p
  | .ready b => some b.intent
  | .paid r => some r.bill.intent

inductive Reply where
  | accepted
  | dispatched
  | review
  | rejected
  | ack (r : Receipt)

structure Result where
  state : State
  reply : Reply
  debits : List Receipt

abbrev Step := State → Op → Result

/-- Only the measured transition prices anything. On a retry, compare the whole payload and
return the stored receipt, never reselect a book or reapply a wallet limit. -/
def step (price : Calculator) : Step
  | .fresh, .intent auth p =>
    if auth = some p.binding ∧ p.books ≠ [] then ⟨.pinned p, .accepted, []⟩
    else ⟨.fresh, .rejected, []⟩
  | .pinned p, .dispatch q =>
    if q = p then ⟨.sent p, .dispatched, []⟩ else ⟨.pinned p, .rejected, []⟩
  | .sent p, .observe e =>
    match normalize e with
    | some u => ⟨.ready (invoice price p u), .accepted, []⟩
    | none => ⟨.review p, .review, []⟩
  | .ready b, .commit request c =>
    if request = b then
      match b.amounts[c.index]? with
      | some n =>
        let r := receipt b c n
        ⟨.paid r, .ack r, [r]⟩
      | none => ⟨.ready b, .rejected, []⟩
    else ⟨.ready b, .rejected, []⟩
  | .paid r, .commit request _ =>
    ⟨.paid r, if request = r.bill then .ack r else .rejected, []⟩
  | s, _ => ⟨s, .rejected, []⟩

/-- Accumulate actual debit events (including zero), not acknowledgements. -/
abbrev Log := State × List Receipt

def deliver (next : Step) (log : Log) (op : Op) : Log :=
  let t := next log.1 op
  (t.state, log.2 ++ t.debits)

def run (next : Step) (s : State) (ops : List Op) : Log :=
  ops.foldl (deliver next) (s, [])

abbrev Pricing := Buckets → List Book → List Nat → Prop

def Rated (spec : Pricing) (e : Evidence) (b : Bill) : Prop :=
  b.intent.books ≠ [] ∧ Measured e b.usage ∧ spec b.usage b.intent.books b.amounts

/-- The selected price is exact even when the wallet collects less. -/
def Selected (c : Choice) (r : Receipt) : Prop :=
  r.index = c.index ∧ r.bill.amounts[r.index]? = some r.amount ∧
  (∃ book, r.bill.intent.books[r.index]? = some book ∧ Amount r.bill.usage book r.amount) ∧
  r.debit ≤ r.amount ∧
  match c.available with
  | none => r.debit = r.amount
  | some funds => r.debit = min r.amount funds

/-- An ordered witness in the actual input log, including the authorization preceding dispatch. -/
inductive Trace (spec : Pricing) : State → List Op → Prop where
  | fresh : Trace spec .fresh []
  | pinned {p : Intent} (offered : p.books ≠ []) :
    Trace spec (.pinned p) [.intent (some p.binding) p]
  | sent {p : Intent} (offered : p.books ≠ []) :
    Trace spec (.sent p) [.intent (some p.binding) p, .dispatch p]
  | review {p : Intent} {e : Evidence} (offered : p.books ≠ []) (invalid : ¬ ∃ u, Measured e u) :
    Trace spec (.review p) [.intent (some p.binding) p, .dispatch p, .observe e]
  | ready {b : Bill} {e : Evidence} (rated : Rated spec e b) :
    Trace spec (.ready b) [.intent (some b.intent.binding) b.intent, .dispatch b.intent, .observe e]
  | paid {r : Receipt} {c : Choice} {e : Evidence} (rated : Rated spec e r.bill) (chosen : Selected c r) :
    Trace spec (.paid r) [.intent (some r.bill.intent.binding) r.bill.intent,
      .dispatch r.bill.intent, .observe e, .commit r.bill c]

def State.debits : State → List Receipt
  | .paid r => [r]
  | _ => []

/-- Every prefix has exactly the effects justified by its state and a trace in delivery order. -/
def History (spec : Pricing) (ops : List Op) (log : Log) : Prop :=
  log.2 = log.1.debits ∧ ∃ trace, trace.Sublist ops ∧ Trace spec log.1 trace

/-- For each actual debit, the matching inputs occurred in order and the full vector is the
calculator's output on that measurement and the original schedule, not just a plausible total. -/
def Justified (price : Calculator) (ops : List Op) (r : Receipt) : Prop :=
  let p := r.bill.intent
  ∃ e c, [Op.intent (some p.binding) p, .dispatch p, .observe e, .commit r.bill c].Sublist ops ∧
    Measured e r.bill.usage ∧ r.bill.amounts = price r.bill.usage p.books ∧ Selected c r

/-- Positive behavior: any one offered book can settle the exact measured invoice. -/
def Fulfills (spec : Pricing) (next : Step) : Prop :=
  ∀ (p : Intent) (e : Evidence) (u : Buckets) (ns : List Nat) (c : Choice) (book : Book) (n : Nat),
    Measured e u → spec u p.books ns → p.books[c.index]? = some book → Amount u book n →
    let b := Bill.mk p u ns
    let r := receipt b c n
    next (.ready b) (.commit b c) = ⟨.paid r, .ack r, [r]⟩ ∧
    run next .fresh [.intent (some p.binding) p, .dispatch p, .observe e, .commit b c] =
      (.paid r, [r])

end PriceBooks.Postpaid
