import Spec.Billing
/-
The ledger state rules: one ledger event applied to the rows it touches, the rows to write, the
webhooks to send and the response headers; and the usage view of an end user. The core computes; the
glue loads the slice in one database transaction, writes the listed rows and performs the listed
actions. In words: docs/SPEC.md, section "Ledger".
-/
namespace Spec

namespace Ledger

open Billing

/-! ## Signed amounts -/

def zero : Amount := ⟨0, 1⟩

/-- A rational as a signed amount. -/
def ofRatio (r : Ratio) : Amount := ⟨(r.num : Int), r.den⟩

def add (a b : Amount) : Amount := ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den⟩
def sub (a b : Amount) : Amount := ⟨a.num * (b.den : Int) - b.num * (a.den : Int), a.den * b.den⟩
def lt (a b : Amount) : Bool := Decidable.decide (a.num * (b.den : Int) < b.num * (a.den : Int))

/-- Lowest terms (a `den` of 0 is kept as it is). -/
def norm (a : Amount) : Amount :=
  if a.den = 0 then a
  else ⟨a.num / ((Nat.gcd a.num.natAbs a.den : Nat) : Int), a.den / Nat.gcd a.num.natAbs a.den⟩

/-! ## Keys and lookups: the first row of the key -/

/-- A window's key in the counters and the marks: scope, owner, limit name, window start. -/
def wkey (w : WindowRef) : Scope × String × String × Nat := (w.scope, w.owner, w.limit, w.start)
def sameKey (a b : WindowRef) : Bool := Decidable.decide (wkey a = wkey b)
def markOf (k : MarkKind) (w : WindowRef) : Mark := ⟨k, w.scope, w.owner, w.limit, w.start⟩

def recAt (L : Ledger) (id : String) : Option LedgerRecord :=
  L.records.find? (fun r => r.record.requestId == id)
def ctrRow (L : Ledger) (w : WindowRef) : Option Counter := L.counters.find? (fun c => sameKey c.window w)
def balRow (L : Ledger) (o : Scope × String) : Option BalanceRow :=
  L.balances.find? (fun b => Decidable.decide (b.owner = o))
def opAt (L : Ledger) (id : String) : Option BalanceOp := L.ops.find? (fun x => x.opId == id)

/-- The amount spent in a window: its counter's, else 0. -/
def ctrAt (L : Ledger) (w : WindowRef) : Ratio := ((ctrRow L w).map Counter.spent).getD Ratio.zero
/-- A balance: its row's, else 0. -/
def balAt (L : Ledger) (o : Scope × String) : Amount := ((balRow L o).map BalanceRow.amount).getD zero

/-! ## Writing rows -/

/-- One write: the row of its key becomes the one given (an insert's key is absent before). -/
def applyW (L : Ledger) : LedgerWrite → Ledger
  | .insertRecord x => { L with records := x :: L.records.filter (fun y => y.record.requestId != x.record.requestId) }
  | .upsertCounter c => { L with counters := c :: L.counters.filter (fun y => !(sameKey y.window c.window)) }
  | .upsertBalance b => { L with balances := b :: L.balances.filter (fun y => !(Decidable.decide (y.owner = b.owner))) }
  | .insertOp x => { L with ops := x :: L.ops.filter (fun y => y.opId != x.opId) }
  | .insertMark m => { L with marks := m :: L.marks.filter (fun y => y != m) }

/-- The writes, in order. -/
def applyWs (L : Ledger) (ws : List LedgerWrite) : Ledger := ws.foldl applyW L

/-! ## Limits as the billing section defines them -/

/-- A user's limits: its plan's, each replaced by the user's limit of the same name, then the
user's others (as admission reads them). -/
def userLimits (p : PlanCfg) (u : UserCfg) : List LimitCfg :=
  p.limits.map (fun l => (u.limits.find? (fun x => x.name == l.name)).getD l) ++
  u.limits.filter (fun x => !(p.limits.any (fun l => l.name == x.name)))

/-- The user record of an id: its own, else the default plan's stand-in (as admission reads it). -/
def userRec (b : Billing) (id : String) : Option UserCfg :=
  match b.users.find? (fun u => u.id == id) with
  | some u => some u
  | none => b.defaultPlan.map fun p => ⟨id, p, none, [], none, none, false, 0⟩

/-- The limit of a window, by its scope, owner and name: kind, amount and overdraft (the user's
limits and its plan's overdraft; the account's limits and its overdraft); none when the billing
section does not define it. -/
def limitOf (b : Billing) (w : WindowRef) : Option (WindowKind × Ratio × Ratio) :=
  match w.scope with
  | .user => (userRec b w.owner).bind fun u => (b.plans.find? (fun p => p.name == u.plan)).bind fun p =>
      ((userLimits p u).find? (fun l => l.name == w.limit)).map fun l => (l.window, l.amount, p.overdraft)
  | .account => (b.accounts.find? (fun a => a.id == w.owner)).bind fun a =>
      (a.limits.find? (fun l => l.name == w.limit)).map fun l => (l.window, l.amount, a.overdraft)

/-- What remains of a window: amount + overdraft - spent, signed. -/
def remOf (amount overdraft spent : Ratio) : Amount := sub (ofRatio (Ratio.add amount overdraft)) (ofRatio spent)

/-- `v` is strictly tighter than `w`: less remaining, or as much and an earlier reset. -/
def tighter (v w : WindowUse) : Bool :=
  lt v.remaining w.remaining || (!lt w.remaining v.remaining && Decidable.decide (v.status.resetsAt < w.status.resetsAt))

/-- The tightest window: least remaining, then earliest reset, then the first listed. -/
def tightest : List WindowUse → Option WindowUse
  | [] => none
  | w :: ws =>
    match tightest ws with
    | some v => if tighter v w then some v else some w
    | none => some w

/-- A window as the client sees it, spent being `spent`. -/
def useOf (w : WindowRef) (k : WindowKind) (spent amount od : Ratio) : WindowUse :=
  ⟨⟨w.scope, w.owner, w.limit, k, w.start, w.resetsAt, spent, amount, od⟩, remOf amount od spent⟩

/-- The windows of a record as they stand in a state, those whose limit the section defines. -/
def recordUses (b : Billing) (r : ChargeRecord) (L : Ledger) : List WindowUse :=
  r.windows.filterMap fun w => (limitOf b w).map fun (k, am, od) => useOf w k (ctrAt L w) am od

/-- The headers of a charged request, read from the state after the event. -/
def headers (b : Billing) (r : ChargeRecord) (charged : Bool) (L : Ledger) : ChargeHeaders :=
  ⟨r.cost, r.charge, r.unit, charged, tightest (recordUses b r L), r.balance.map (balAt L), r.deployment, r.user⟩

/-! ## The step -/

/-- 80 % of an amount. -/
def pct80 (x : Ratio) : Ratio := ⟨4 * x.num, 5 * x.den⟩

/-- A limit webhook of kind `k` and threshold `th` fires for a window going from `old` to `new`:
its mark is absent and `old < th ≤ new`. -/
def fires (L : Ledger) (k : MarkKind) (w : WindowRef) (old new th : Ratio) : Bool :=
  !(L.marks.contains (markOf k w)) && Ratio.lt old th && !(Ratio.lt new th)

/-- Thresholds of a window's limit: 80 % (warning) and the amount (reached). -/
def thresholds (am : Ratio) : List (MarkKind × Ratio) := [(.warning, pct80 am), (.reached, am)]

/-- The limit webhooks of one window that fire, with their kind (none: the limit is not defined). -/
def firing (b : Billing) (L : Ledger) (r : ChargeRecord) (w : WindowRef) : List (MarkKind × Ratio) :=
  match limitOf b w with
  | some (_, am, _) =>
    ((thresholds am).filter fun (k, th) => fires L k w (ctrAt L w) (Ratio.add (ctrAt L w) r.charge) th).map
      fun (k, _) => (k, am)
  | none => []

/-- A charge's rows in one window: its counter set to spent + charge (lowest terms), the marks of
the limit webhooks that fire. -/
def windowWrites (b : Billing) (L : Ledger) (r : ChargeRecord) (w : WindowRef) : List LedgerWrite :=
  .upsertCounter ⟨w, Ratio.norm (Ratio.add (ctrAt L w) r.charge)⟩ ::
    (firing b L r w).map fun (k, _) => .insertMark (markOf k w)

/-- A charge's webhooks in one window: `limit.warning` then `limit.reached`, those that fire, with
the request id, the user, the window, spent after (lowest terms), the limit's amount, the unit. -/
def windowHooks (b : Billing) (L : Ledger) (r : ChargeRecord) (w : WindowRef) : List Webhook :=
  (firing b L r w).map fun (k, am) =>
    match k with
    | .warning => .limitWarning r.requestId r.user w (Ratio.norm (Ratio.add (ctrAt L w) r.charge)) am r.unit
    | .reached => .limitReached r.requestId r.user w (Ratio.norm (Ratio.add (ctrAt L w) r.charge)) am r.unit

/-- `balance.low` for a balance going from `old` to `new`: at or above the threshold before, below
it after (never without a threshold). -/
def lowHook (s : LedgerCfg) (id : String) (owner : Scope × String) (old new : Amount) (unit : BillingUnit) :
    List Webhook :=
  match s.balanceLow with
  | some th => if !lt old (ofRatio th) && lt new (ofRatio th) then [.balanceLow id owner (norm new) th unit] else []
  | none => []

/-- The writes of a new charge: the record, each window's rows, the named balance less the charge. -/
def chargeWrites (b : Billing) (L : Ledger) (r : ChargeRecord) (t : Nat) : List LedgerWrite :=
  .insertRecord ⟨r, t⟩ :: (r.windows.flatMap (windowWrites b L r) ++
    match r.balance with
    | some o => [.upsertBalance ⟨o, norm (sub (balAt L o) (ofRatio r.charge))⟩]
    | none => [])

/-- The webhooks of a new charge: `usage.recorded` (when on), each window's, `balance.low`. -/
def chargeHooks (b : Billing) (s : LedgerCfg) (L : Ledger) (r : ChargeRecord) (t : Nat) : List Webhook :=
  (if s.usageRecorded then [.usageRecorded ⟨r, t⟩] else []) ++ (r.windows.flatMap (windowHooks b L r) ++
    match r.balance with
    | some o => lowHook s r.requestId o (balAt L o) (sub (balAt L o) (ofRatio r.charge)) r.unit
    | none => [])

/-- One event applied to a state (a slice is a state): the state after (the writes applied), the
writes, the webhooks, the headers.
- `charged r t`: request id recorded: nothing changes, nothing is written or sent; headers with
  `charged = false`. Else the charge's writes and webhooks, computed from the state before.
- `balanceOp op`: op id applied: nothing. Else the op inserted, the balance set to balance +
  amount (lowest terms), `balance.low` on a crossing.
- `refused`: `request.refused` with the refusal's HTTP status; nothing else. -/
def step (b : Billing) (s : LedgerCfg) (L : Ledger) :
    LedgerEvent → Ledger × List LedgerWrite × List Webhook × Option ChargeHeaders
  | .charged r t =>
    match recAt L r.requestId with
    | some _ => (L, [], [], some (headers b r false L))
    | none =>
      let ws := chargeWrites b L r t
      (applyWs L ws, ws, chargeHooks b s L r t, some (headers b r true (applyWs L ws)))
  | .balanceOp op =>
    match opAt L op.opId with
    | some _ => (L, [], [], none)
    | none =>
      let ws := [.insertOp op, .upsertBalance ⟨op.owner, norm (add (balAt L op.owner) op.amount)⟩]
      (applyWs L ws, ws, lowHook s op.opId op.owner (balAt L op.owner) (add (balAt L op.owner) op.amount) b.unit, none)
  | .refused rid user route refusal =>
    (L, [], [.requestRefused rid user route refusal.shown.1 refusal], none)

/-! ## Malformed events and rows -/

def scopeName : Scope → String
  | .user => "user"
  | .account => "account"

/-- A window's key as a path segment: `scope/owner/limit/start`. -/
def keyPath (w : WindowRef) : String :=
  scopeName w.scope ++ "/" ++ w.owner ++ "/" ++ w.limit ++ "/" ++ toString w.start

def balPath (o : Scope × String) : String := "slice.balances[" ++ scopeName o.1 ++ "/" ++ o.2 ++ "].amount"

/-- The first defect of an event, of the settings, or of a row the event reads (named by its key, so
the path is the same in a state and in its slice): an empty request id or op id; a zero denominator
in the charge, the operation's amount, the threshold, a counter or a balance read. -/
def malformed (s : LedgerCfg) (L : Ledger) : LedgerEvent → Option LedgerError
  | .charged r _ =>
    if r.requestId = "" then some (.emptyId "request_id")
    else if r.charge.den = 0 then some (.zeroDenominator "event.record.charge")
    else if s.balanceLow.any (·.den == 0) then some (.zeroDenominator "settings.balance_low")
    else match r.windows.find? (fun w => (ctrAt L w).den == 0) with
      | some w => some (.zeroDenominator ("slice.counters[" ++ keyPath w ++ "].spent"))
      | none =>
        match r.balance with
        | some o => if (balAt L o).den = 0 then some (.zeroDenominator (balPath o)) else none
        | none => none
  | .balanceOp op =>
    if op.opId = "" then some (.emptyId "op_id")
    else if op.amount.den = 0 then some (.zeroDenominator "event.op.amount")
    else if s.balanceLow.any (·.den == 0) then some (.zeroDenominator "settings.balance_low")
    else if (balAt L op.owner).den = 0 then some (.zeroDenominator (balPath op.owner))
    else none
  | .refused _ _ _ _ => none

/-- The `ledgerStep` command: the config checked (in the basis), then the billing section, then the
event and the rows it reads; then the step. -/
def stepObs (c : Config) (b : Billing) (s : LedgerCfg) (L : Ledger) (e : LedgerEvent) : Obs :=
  let c := c.basis
  match c.check with
  | some err => .invalidConfig err
  | none =>
    match check c b with
    | some err => .invalidBilling err
    | none =>
      match malformed s L e with
      | some err => .ledgerError err
      | none => let (L', ws, hs, h) := step b s L e; .ledgerStepped L' ws hs h

/-! ## The usage view -/

/-- Every limit of the user and of its account in its window at `now` (as admission lays them),
spent being the counter of exactly that window (scope, owner, limit, start), else 0. -/
def uses (wh : Who) (counters : List Counter) (now : Nat) : List WindowUse :=
  wh.limits.filterMap fun (sc, owner, od, anchor, l) =>
    (window l.window anchor now).map fun (st, e) =>
      let w : WindowRef := ⟨sc, owner, l.name, st, e⟩
      useOf w l.window (ctrAt ⟨[], counters, [], [], []⟩ w) l.amount od

/-- The `usageView` command: the config (in the basis) and the billing section checked; a user or
key the section does not know, or a user with a limit that has no window at `now` (as `admit`
refuses it): unknown; else the user's id, its windows, the tightest, and the balance when the plan
is prepaid (none given: 0). -/
def viewObs (c : Config) (b : Billing) (u : UserRef) (counters : List Counter) (bal : Option Amount) (now : Nat) : Obs :=
  let c := c.basis
  match c.check with
  | some err => .invalidConfig err
  | none =>
    match check c b with
    | some err => .invalidBilling err
    | none =>
      match who b u with
      | .error _ => .unknownBillingUser u
      | .ok wh =>
        if !wh.windowed now then .unknownBillingUser u else
        let ws := uses wh counters now
        .usageViewed wh.user.id ws (tightest ws) (if wh.plan.prepaid then some (bal.getD zero) else none)

end Ledger

end Spec
