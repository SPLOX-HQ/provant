import Spec.Usage
import Spec.Router
/-
Per-user billing and limits: windows, unit conversion, the billing section's check, the end user's
effective plan, admission with downgrade, what is metered of an answer, cost and client charge, and
the charge record. The core decides and computes; the glue stores. In words: docs/SPEC.md, section
"Billing".
-/
namespace Spec

namespace Billing

/-! ## Windows -/

/-- Days since 1970-01-01 of the date `y`-`m`-`d` (month 1..12) of the proleptic Gregorian
calendar (H. Hinnant's `days_from_civil`: years counted from March, eras of 400 years). -/
def daysFromCivil (y m d : Nat) : Nat :=
  let y' := if m ≤ 2 then y - 1 else y
  let era := y' / 400
  let yoe := y' - era * 400
  let mp := if 2 < m then m - 3 else m + 9
  let doy := (153 * mp + 2) / 5 + d - 1
  let doe := yoe * 365 + yoe / 4 - yoe / 100 + doy
  era * 146097 + doe - 719468

/-- Year, month (1..12) and day of the day `z` since 1970-01-01 (its inverse, `civil_from_days`). -/
def civilFromDays (z : Nat) : Nat × Nat × Nat :=
  let z' := z + 719468
  let era := z' / 146097
  let doe := z' - era * 146097
  let yoe := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
  let doy := doe - (365 * yoe + yoe / 4 - yoe / 100)
  let mp := (5 * doy + 2) / 153
  let d := doy - (153 * mp + 2) / 5 + 1
  let m := if mp < 10 then mp + 3 else mp - 9
  (yoe + era * 400 + (if m ≤ 2 then 1 else 0), m, d)

/-- The window of length `len` seconds, laid end to end from `anchor`, that holds `now`: its start
and its reset (the next window's start). Before the anchor, the windows are laid backwards from it
(a window that would start before 1970 is none). Length 0: none. -/
def rolling (len anchor now : Nat) : Option (Nat × Nat) :=
  if len = 0 then none
  else if anchor ≤ now then
    let s := anchor + (now - anchor) / len * len
    some (s, s + len)
  else
    let r := anchor - (anchor - now - 1) / len * len
    if r < len then none else some (r - len, r)

/-- The window of a kind that holds the moment `now` (Unix seconds): start and reset. Calendar
day and month in UTC (no leap seconds); rolling windows laid from `anchor`. -/
def windowOf (k : WindowKind) (anchor now : Nat) : Option (Nat × Nat) :=
  match k with
  | .calendarDay => some (now / 86400 * 86400, now / 86400 * 86400 + 86400)
  | .calendarMonth =>
    match civilFromDays (now / 86400) with
    | (y, m, _) => some (daysFromCivil y m 1 * 86400,
        if m = 12 then daysFromCivil (y + 1) 1 1 * 86400 else daysFromCivil y (m + 1) 1 * 86400)
  | .rollingHours n => rolling (3600 * n) anchor now
  | .rollingDays n => rolling (86400 * n) anchor now

/-! ## The unit -/

/-- An amount from USD to the unit (`toUnit`) or from the unit to USD (`toUsd`), exact, in lowest
terms: USD is itself; `credits r` divides by `r` to the unit and multiplies back; tokens, requests,
or a credit worth no USD: none. -/
def convert (u : BillingUnit) (x : Ratio) (dir : Direction) : Option Ratio :=
  match u with
  | .usd => some (Ratio.norm x)
  | .credits r =>
    if r.num = 0 || r.den = 0 then none
    else match dir with
      | .toUnit => some (Ratio.norm (Ratio.div x r))
      | .toUsd => some (Ratio.norm (Ratio.mul x r))
  | .tokens | .requests => none

/-! ## The check -/

def err (path : String) (p : BillingProblem) : Option BillingError := some ⟨path, p⟩

def first (l : List (Option BillingError)) : Option BillingError := (l.filterMap id).head?

def ratio (path : String) (r : Ratio) : Option BillingError :=
  if r.den = 0 then err path .zeroDenominator else none

/-- The first name listed a second time, at that second place. -/
def dup (path : String → String) (names : List String) : Option BillingError :=
  first ((names.zipIdx).map fun (n, i) => if (names.take i).contains n then err (path n) (.duplicateName n) else none)

/-- Every rational of a token price. -/
def priceRatios (p : Price) : List Ratio :=
  [p.input, p.output, p.cacheRead, p.cacheWrite] ++ p.reasoning.toList
    ++ p.tiers.flatMap fun t => [t.input, t.output] ++ t.cacheRead.toList ++ t.cacheWrite.toList ++ t.reasoning.toList

def extraRatios (e : ExtraPrice) : List Ratio :=
  [e.perImage, e.perAudioSecond, e.perRequest] ++ e.perToolCall.map (·.price)

def ratios (path : String) (l : List Ratio) : Option BillingError := first (l.map (ratio path))

def limit (path : String) (l : LimitCfg) : Option BillingError :=
  first [match l.window with
      | .rollingHours 0 | .rollingDays 0 => err (path ++ ".window") .zeroWindow
      | _ => none,
    ratio (path ++ ".amount") l.amount]

def limits (path : String) (ls : List LimitCfg) : Option BillingError :=
  first (dup (fun n => path ++ "." ++ n) (ls.map (·.name))
    :: (ls.zipIdx).map fun (l, i) => limit (path ++ "[" ++ toString i ++ "]") l)

def routeList (c : Config) (path : String) : Option (List String) → Option BillingError
  | some rs => first (rs.map fun r => if (c.route? r).isSome then none else err path (.unknownRoute r))
  | none => none

mutual
/-- The guard predicates of a tree, in tree order. -/
def conds : Strategy → List Cond
  | .guard cd s => cd :: conds s
  | .first os | .fallback os => condsO os
  | .weighted ws | .loadbalance ws => condsW ws
  | .conditional bs os => condsB bs ++ condsO os
  | .decisionModel _ cs os => condsC cs ++ condsO os
  | _ => []
def condsO : Strategy.Options → List Cond
  | .nil => []
  | .cons s t => conds s ++ condsO t
def condsW : Strategy.Weights → List Cond
  | .nil => []
  | .cons _ s t => conds s ++ condsW t
def condsB : Strategy.Branches → List Cond
  | .nil => []
  | .cons cd s t => cd :: (conds s ++ condsB t)
def condsC : Strategy.Choices → List Cond
  | .nil => []
  | .cons _ s t => conds s ++ condsC t
end

/-- The budget guards inside a predicate. -/
def budgets : Cond → List (Scope × String × BudgetTest)
  | .budget sc l t => [(sc, l, t)]
  | .not a => budgets a
  | .and a b | .or a b => budgets a ++ budgets b
  | _ => []

/-- A budget guard: a limit some plan, user (scope user) or account (scope account) defines, and
no zero denominator. -/
def guardCheck (b : Billing) (path : String) : Scope × String × BudgetTest → Option BillingError
  | (sc, l, t) =>
    let names := match sc with
      | .user => (b.plans.flatMap PlanCfg.limits ++ b.users.flatMap UserCfg.limits).map LimitCfg.name
      | .account => (b.accounts.flatMap AccountCfg.limits).map LimitCfg.name
    if !names.contains l then err path (.unknownLimit l)
    else match t with
      | .remainingBelow x | .usedAtLeast x => ratio path x
      | .reached => none

/-- The billing section's check, against the config: the first problem in document order (unit;
plans; accounts; users; keys; default plan; prices; costs; the config's budget guards), with its
path. `none`: valid. -/
def check (c : Config) (b : Billing) : Option BillingError :=
  first ([match b.unit with
      | .credits r => if r.den = 0 then err "billing.unit" .zeroDenominator
                      else if r.num = 0 then err "billing.unit" .zeroRate else none
      | _ => none,
    dup ("billing.plans." ++ ·) (b.plans.map (·.name))]
  ++ b.plans.map (fun p => let path := "billing.plans." ++ p.name
      first [limits (path ++ ".limits") p.limits, routeList c (path ++ ".routes") p.routes,
        ratio (path ++ ".overdraft") p.overdraft])
  ++ [dup ("billing.accounts." ++ ·) (b.accounts.map (·.id))]
  ++ b.accounts.map (fun a => let path := "billing.accounts." ++ a.id
      first [limits (path ++ ".limits") a.limits, ratio (path ++ ".overdraft") a.overdraft])
  ++ [dup ("billing.users." ++ ·) (b.users.map (·.id))]
  ++ b.users.map (fun u => let path := "billing.users." ++ u.id
      first [if b.plans.any (·.name == u.plan) then none else err (path ++ ".plan") (.unknownPlan u.plan),
        match u.account with
        | some a => if b.accounts.any (·.id == a) then none else err (path ++ ".account") (.unknownAccount a)
        | none => none,
        limits (path ++ ".limits") u.limits])
  ++ [dup ("billing.keys." ++ ·) (b.keys.map (·.key))]
  ++ b.keys.map (fun k => let path := "billing.keys." ++ k.key
      first [if b.users.any (·.id == k.user) then none else err (path ++ ".user") (.unknownUser k.user),
        routeList c (path ++ ".routes") k.routes])
  ++ [match b.defaultPlan with
      | some p => if b.plans.any (·.name == p) then none else err "billing.default_plan" (.unknownPlan p)
      | none => none,
    ratio "billing.prices.markup_percent" b.prices.markupPercent,
    dup ("billing.prices.models." ++ ·) (b.prices.models.map (·.name))]
  ++ b.prices.models.map (fun e => let path := "billing.prices.models." ++ e.name
      first [if (c.model? e.name).isSome then none else err path (.unknownModel e.name),
        ratios path (priceRatios e.price.tokens ++ extraRatios e.price.extras)])
  ++ [dup ("billing.prices.routes." ++ ·) (b.prices.routes.map (·.name))]
  ++ b.prices.routes.map (fun e => let path := "billing.prices.routes." ++ e.name
      first [if (c.route? e.name).isSome then none else err path (.unknownRoute e.name),
        ratios path (priceRatios e.price.tokens ++ extraRatios e.price.extras)])
  ++ [dup ("billing.costs." ++ ·) (b.costs.map (·.model))]
  ++ b.costs.map (fun e => let path := "billing.costs." ++ e.model
      first [if (c.model? e.model).isSome then none else err path (.unknownModel e.model),
        ratios path (extraRatios e.extras)])
  ++ c.routes.map (fun r => first ((conds r.strategy).flatMap budgets |>.map
      (guardCheck b ("routes." ++ r.name ++ ".strategy")))))

/-! ## The end user -/

/-- The end user as admission and charge read it: its record (a user id with no record and a
default plan: that plan, no account, no limits of its own, not frozen, anchor 0), its plan, its
account, and the routes its virtual key allows (`none`: no narrowing). -/
structure Who where
  user : UserCfg
  plan : PlanCfg
  account : Option AccountCfg
  keyRoutes : Option (List String)

/-- The user of a reference: its record, or the default plan's stand-in for an id with no record;
an unknown key or an id with neither: the refusal. -/
def userOf (b : Billing) : UserRef → Except BillingRefusal (UserCfg × Option (List String))
  | .key k =>
    match b.keys.find? (·.key == k) with
    | none => .error (.unknownKey k)
    | some uk =>
      match b.users.find? (·.id == uk.user) with
      | some u => .ok (u, uk.routes)
      | none => .error (.unknownUser uk.user)
  | .id i =>
    match b.users.find? (·.id == i) with
    | some u => .ok (u, none)
    | none =>
      match b.defaultPlan with
      | some p => .ok (⟨i, p, none, [], none, none, false, 0⟩, none)
      | none => .error (.unknownUser i)

def who (b : Billing) (r : UserRef) : Except BillingRefusal Who :=
  match userOf b r with
  | .error e => .error e
  | .ok (u, kr) =>
    match b.plans.find? (·.name == u.plan) with
    | none => .error (.unknownUser u.id)
    | some p => .ok ⟨u, p, u.account.bind fun a => b.accounts.find? (·.id == a), kr⟩

/-- The user's limits: the plan's, each replaced by the user's limit of the same name, then the
user's other limits. -/
def Who.userLimits (w : Who) : List LimitCfg :=
  w.plan.limits.map (fun l => (w.user.limits.find? (·.name == l.name)).getD l)
    ++ w.user.limits.filter fun l => !w.plan.limits.any (·.name == l.name)

def Who.rpm (w : Who) : Option Nat := w.user.rpm.or w.plan.rpm
def Who.tpm (w : Who) : Option Nat := w.user.tpm.or w.plan.tpm

/-- Every limit of the user and of its account, with its owner, overdraft and anchor. -/
def Who.limits (w : Who) : List (Scope × String × Ratio × Nat × LimitCfg) :=
  w.userLimits.map (fun l => (.user, w.user.id, w.plan.overdraft, w.user.anchor, l))
    ++ match w.account with
      | some a => a.limits.map fun l => (.account, a.id, a.overdraft, a.anchor, l)
      | none => []

/-- The window of a limit at `now`, when it has one that holds `now` (a rolling window of length 0,
which the check refuses, or one that would start before 1970: none). -/
def window (k : WindowKind) (anchor now : Nat) : Option (Nat × Nat) :=
  (windowOf k anchor now).filter fun (s, e) => s ≤ now && now < e

/-- Every limit of the user and of its account has a window at `now`. -/
def Who.windowed (w : Who) (now : Nat) : Bool :=
  w.limits.all fun (_, _, _, anchor, l) => (window l.window anchor now).isSome

/-- A limit as admission sees it at `now`: the amount spent is a counter of that scope, limit name
and the current window's start (one that uses the limit up, if any, else the first); no such counter:
0 (a counter of an earlier window is not counted: it has reset). -/
def status (counters : List WindowSpend) (now : Nat) : Scope × String × Ratio × Nat × LimitCfg → Option WindowStatus
  | (sc, owner, od, anchor, l) =>
    (window l.window anchor now).map fun (s, e) =>
      let ms := counters.filter fun x => x.scope == sc && x.limit == l.name && x.start == s
      let spent := (((ms.find? fun x => Ratio.le (Ratio.add l.amount od) x.spent).or ms.head?).map (·.spent)).getD Ratio.zero
      ⟨sc, owner, l.name, l.window, s, e, spent, l.amount, od⟩

/-- Every limit of the user and of its account, as admission sees it. -/
def Who.statuses (w : Who) (counters : List WindowSpend) (now : Nat) : List WindowStatus :=
  w.limits.filterMap (status counters now)

/-- A limit refuses when `spent ≥ amount + overdraft`. -/
def _root_.Spec.WindowStatus.reached (w : WindowStatus) : Bool := Ratio.le (Ratio.add w.amount w.overdraft) w.spent

/-- What a budget guard says of the limit `l` of scope `sc`: the first status of that scope and
name; none: false. `remainingBelow x`: amount - spent < x; `usedAtLeast f`: spent ≥ f · amount;
`reached`: spent ≥ amount. -/
def budgetOf (ws : List WindowStatus) (sc : Scope) (l : String) (t : BudgetTest) : Bool :=
  match ws.find? fun w => w.scope == sc && w.limit == l with
  | none => false
  | some w =>
    match t with
    | .remainingBelow x => Ratio.lt w.amount (Ratio.add x w.spent)
    | .usedAtLeast f => Ratio.le (Ratio.mul f w.amount) w.spent
    | .reached => Ratio.le w.amount w.spent

/-- A predicate reads the limit `l` of scope `sc` (anywhere in it). -/
def readsLimit (sc : Scope) (l : String) : Cond → Bool
  | .budget sc' l' _ => sc' == sc && l' == l
  | .not c => readsLimit sc l c
  | .and a b | .or a b => readsLimit sc l a || readsLimit sc l b
  | _ => false

/-- A predicate has a budget guard (anywhere in it). -/
def readsBudget : Cond → Bool
  | .budget _ _ _ => true
  | .not c => readsBudget c
  | .and a b | .or a b => readsBudget a || readsBudget b
  | _ => false

mutual
/-- The named routes a tree refers to (`ref`), in tree order. -/
def refs : Strategy → List String
  | .ref rn => [rn]
  | .guard _ s => refs s
  | .first os | .fallback os => refsO os
  | .weighted ws | .loadbalance ws => refsW ws
  | .conditional bs os => refsB bs ++ refsO os
  | .decisionModel _ cs os => refsC cs ++ refsO os
  | _ => []
def refsO : Strategy.Options → List String
  | .nil => []
  | .cons s t => refs s ++ refsO t
def refsW : Strategy.Weights → List String
  | .nil => []
  | .cons _ s t => refs s ++ refsW t
def refsB : Strategy.Branches → List String
  | .nil => []
  | .cons _ s t => refs s ++ refsB t
def refsC : Strategy.Choices → List String
  | .nil => []
  | .cons _ s t => refs s ++ refsC t
end

/-- A guard predicate of the tree as written in the config satisfies `p`, following named routes
`fuel` levels deep. -/
def guardIn (c : Config) (p : Cond → Bool) : Nat → Strategy → Bool
  | 0, s => (conds s).any p
  | f + 1, s => (conds s).any p || (refs s).any fun rn =>
    match c.routes.find? (fun r => r.name == rn) with
    | some r => guardIn c p f r.strategy
    | none => false

/-- The route the request names (its `model`) has, in the config as written, a guard predicate
satisfying `p` (named routes followed as deep as there are routes, plus one). -/
def routeHas (c : Config) (req : Json) (p : Cond → Bool) : Bool :=
  match req.getStr "model" with
  | some rn =>
    match c.routes.find? (fun r => r.name == rn) with
    | some r => guardIn c p (c.routes.length + 1) r.strategy
    | none => false
  | none => false

/-- The deployment a decision sends to (send, retry, next); none for a failure. -/
def sentTo : Decision → Option String
  | .send t _ | .retry t _ | .next _ t _ => some t.deployment
  | .fail _ _ => none

/-- A balance plus a margin is above 0 (no balance, or a zero denominator: 0). -/
def positive (bal : Option Amount) (od : Ratio) : Bool :=
  match bal with
  | some a => if a.den = 0 then Decidable.decide (0 < od.num) else Decidable.decide (0 < a.num * od.den + od.num * a.den)
  | none => Decidable.decide (0 < od.num)

/-! ## Refusals -/

/-- Status, error type, code, rule text, the limit it names and when that frees. -/
def _root_.Spec.BillingRefusal.shown : BillingRefusal → Nat × String × String × String × Json × Json
  | .unknownKey _ => (401, "authentication", "unknown_key", "unknown virtual key", .null, .null)
  | .unknownUser u => (403, "permission", "unknown_user", "unknown user " ++ u, .null, .null)
  | .frozen .user o => (403, "permission", "frozen", "user " ++ o ++ " is frozen", .null, .null)
  | .frozen .account o => (403, "permission", "frozen", "account " ++ o ++ " is frozen", .null, .null)
  | .routeNotInPlan r p => (403, "permission", "route_not_in_plan", "route " ++ r ++ " not in plan " ++ p, .null, .null)
  | .routeNotInKey r => (403, "permission", "route_not_in_key", "route " ++ r ++ " not allowed for this key", .null, .null)
  | .rpmReached n t => (429, "rate_limited", "rpm_reached", "user requests per minute " ++ toString n ++ " reached",
      .str "rpm", Json.nat t)
  | .tpmReached n t => (429, "rate_limited", "tpm_reached", "user tokens per minute " ++ toString n ++ " reached",
      .str "tpm", Json.nat t)
  | .limitReached w => (402, "budget_exceeded", "limit_reached",
      (match w.scope with | .user => "user " | .account => "account ") ++ w.owner ++ " limit " ++ w.limit
        ++ " reached; resets at " ++ toString w.resetsAt, .str w.limit, Json.nat w.resetsAt)
  | .balanceExhausted sc o _ _ => (402, "budget_exceeded", "balance_exhausted",
      (match sc with | .user => "user " | .account => "account ") ++ o ++ " balance exhausted", .str "balance", .null)

/-- The client's reply to a refusal: its status, an OpenAI-shaped error body naming the limit and
when it resets. -/
def _root_.Spec.BillingRefusal.reply (r : BillingRefusal) : HttpReply :=
  let (status, type, code, rule, lim, reset) := r.shown
  ⟨status, Client.json, Json.objOf [("error", Json.objOf [("message", .str rule), ("type", .str type),
    ("code", .str code), ("param", .null),
    ("provant", Json.objOf [("origin", .str "gateway"), ("rule", .str rule), ("retryable", .bool (status = 429)),
      ("limit", lim), ("resets_at", reset)])])]⟩

/-! ## Admission -/

/-- Admission once the config and the billing section are valid, with `q` the route query in the
basis. In order, the first failing check refuses: the user is known (unknown key 401, unknown user
403); the user, then its account, is not frozen (403); the route asked for (the request's `model`)
is in the plan, then in the virtual key (403); the user's rpm, then tpm, is not reached (429, frees
at now + 60). Every limit must have a window holding now (else, as for a user with no valid record,
403). Then the router decides, its budget guards reading the statuses (when the route, as written
in `c0`, has no budget guard: no guard is read, the decision is `route`'s); a reached limit (user's
in order, then account's) refuses with 402 unless the decision sends and the route has a guard
reading that very limit (a downgrade: the guard chose the target); a prepaid plan needs balance +
overdraft > 0 (402), the balance being the account's when the user names one. Else: admitted, with
the router's decision and every status. -/
def admitChecked (c0 : Config) (q : RouteQuery) (bq : BillingQuery) (feat : Json → Features := features) : Obs :=
  let b := bq.billing
  let refuse := fun (r : BillingRefusal) => Obs.billingRefused r r.reply
  match who b bq.user with
  | .error r => refuse r
  | .ok w =>
    let route := q.request.getStr "model"
    if w.user.frozen then refuse (.frozen .user w.user.id) else
    match w.account.filter (·.frozen) with
    | some a => refuse (.frozen .account a.id)
    | none =>
    match route, w.plan.routes with
    | some r, some rs => if !rs.contains r then refuse (.routeNotInPlan r w.plan.name) else admitRest c0 q bq w feat
    | _, _ => admitRest c0 q bq w feat
where
  admitRest (c0 : Config) (q : RouteQuery) (bq : BillingQuery) (w : Who) (feat : Json → Features) : Obs :=
    let refuse := fun (r : BillingRefusal) => Obs.billingRefused r r.reply
    match q.request.getStr "model", w.keyRoutes with
    | some r, some rs => if !rs.contains r then refuse (.routeNotInKey r) else admitMoney c0 q bq w feat
    | _, _ => admitMoney c0 q bq w feat
  admitMoney (c0 : Config) (q : RouteQuery) (bq : BillingQuery) (w : Who) (feat : Json → Features) : Obs :=
    let refuse := fun (r : BillingRefusal) => Obs.billingRefused r r.reply
    if w.rpm.any (· ≤ bq.requests) then refuse (.rpmReached (w.rpm.getD 0) (q.now + 60)) else
    if w.tpm.any (· ≤ bq.tokens) then refuse (.tpmReached (w.tpm.getD 0) (q.now + 60)) else
    if !w.windowed q.now then refuse (.unknownUser w.user.id) else
    let ws := w.statuses bq.counters q.now
    let B := fun sc l t => routeHas c0 q.request readsBudget && budgetOf ws sc l t
    let d := decideB B q feat
    match ws.find? fun s => s.reached && !((sentTo d).isSome && routeHas c0 q.request (readsLimit s.scope s.limit)) with
    | some s => refuse (.limitReached s)
    | none =>
      let owner := match w.user.account with
        | some a => (Scope.account, a)
        | none => (Scope.user, w.user.id)
      if w.plan.prepaid && !positive bq.balance w.plan.overdraft then
        refuse (.balanceExhausted owner.1 owner.2 ((bq.balance.filter (·.den != 0)).getD ⟨0, 1⟩) w.plan.overdraft)
      else .admitted w.user.id d ws

/-- The `admit` command: the config checked as `route` checks it (in the basis), then the billing
section, then `admitChecked` on the query in the basis with its random number mod 2³². -/
def admitObs (q : RouteQuery) (bq : BillingQuery) (feat : Json → Features := features) : Obs :=
  let c := q.config
  let q := { q with config := q.config.basis, random := q.random % 4294967296 }
  match q.config.check with
  | some e => .invalidConfig e
  | none =>
    match check q.config bq.billing with
    | some e => .invalidBilling e
    | none => admitChecked c q bq feat

/-! ## What is metered -/

/-- Each name once, in order of first appearance, with how often it occurs. -/
def tally (names : List String) : List ToolCount := names.eraseDups.map fun t => ⟨t, names.count t⟩

/-- The body of what a deployment answered: a body itself; a stream's, the body it adds up to, as
`usage` reads it. -/
def answerBody (m : Module) : NativeResponse → Except UsageError Json
  | .body b => .ok b
  | .stream s =>
    match (wire m).events m (joined s) with
    | .error (.native _ _) => .error .noAnswer
    | .error _ => .error .notReported
    | .ok evs =>
      match (wire m).assemble m evs with
      | .error (.native _ _) => .error .noAnswer
      | .error _ => .error .notReported
      | .ok b => .ok b
  | .failed _ | .transport _ => .error .noAnswer

/-- Images generated: Gemini's `candidates[].content.parts[]` with `inlineData` of an `image/` type;
Responses' `output[]` items of type `image_generation_call`; others report none. -/
def images (m : Module) (b : Json) : Nat :=
  match m with
  | .gemini _ =>
    (((b.getArr "candidates").getD []).flatMap fun c => ((c.field? "content").bind (·.getArr "parts")).getD []).countP
      fun p => (((p.field? "inlineData").bind (·.getStr "mimeType")).map (·.startsWith "image/")).getD false
  | .responses _ => ((b.getArr "output").getD []).countP fun o => o.getStr "type" == some "image_generation_call"
  | _ => 0

/-- Server-side tool calls: Anthropic's `usage.server_tool_use.web_search_requests` (`web_search`)
and `web_fetch_requests` (`web_fetch`); Responses' `output[]` items `web_search_call`,
`file_search_call`, `code_interpreter_call` (`web_search`, `file_search`, `code_execution`);
Gemini's `groundingMetadata` on a candidate (`google_search`, once per answer); others none. -/
def toolCalls (m : Module) (b : Json) : List ToolCount :=
  match m with
  | .anthropic _ =>
    tally (List.replicate (Usage.n b ["usage", "server_tool_use", "web_search_requests"]) "web_search"
      ++ List.replicate (Usage.n b ["usage", "server_tool_use", "web_fetch_requests"]) "web_fetch")
  | .responses _ =>
    tally (((b.getArr "output").getD []).filterMap fun o =>
      match o.getStr "type" with
      | some "web_search_call" => some "web_search"
      | some "file_search_call" => some "file_search"
      | some "code_interpreter_call" => some "code_execution"
      | _ => none)
  | .gemini _ =>
    tally (if ((b.getArr "candidates").getD []).any (fun c => (c.field? "groundingMetadata").isSome)
      then ["google_search"] else [])
  | _ => []

/-- What is metered of an answer: the tokens exactly as `usage` reads them, images, audio seconds
(no supported module reports them: 0), server-side tool calls. -/
def metered (m : Module) (r : NativeResponse) : Except UsageError Metered :=
  match Usage.ofResponse m r, answerBody m r with
  | .error e, _ => .error e
  | .ok u, .ok b => .ok ⟨u, images m b, Ratio.zero, toolCalls m b⟩
  | .ok u, .error _ => .ok ⟨u, 0, Ratio.zero, []⟩

/-! ## Cost and charge -/

/-- The price of one tool's calls (a tool not listed: 0), summed over the tools called. -/
def toolsCost (ps : List ToolPrice) : List ToolCount → Ratio
  | [] => Ratio.zero
  | t :: ts => Ratio.add (Ratio.scale t.calls (((ps.find? (·.tool == t.tool)).map (·.price)).getD Ratio.zero))
      (toolsCost ps ts)

/-- The price beyond tokens: images × per image + audio seconds × per second + the tool calls + the
fixed fee. -/
def extraCost (e : ExtraPrice) (x : Metered) : Ratio :=
  Ratio.add (Ratio.scale x.images e.perImage)
    (Ratio.add (Ratio.mul x.audioSeconds e.perAudioSecond) (Ratio.add (toolsCost e.perToolCall x.toolCalls) e.perRequest))

/-- A price (tokens per 1M at the tier that applies, and beyond tokens) applied to what was
metered, in lowest terms; with the token tier. -/
def priced (p : Price) (e : ExtraPrice) (x : Metered) : Ratio × Option Nat :=
  let (t, tier) := p.cost x.tokens
  (Ratio.norm (Ratio.add t (extraCost e x)), tier)

/-- No extra price. -/
def noExtras : ExtraPrice := ⟨Ratio.zero, Ratio.zero, [], Ratio.zero⟩

/-- The provider cost in USD: the model's token price and its `billing.costs` entry. -/
def cost (b : Billing) (m : ModelCfg) (x : Metered) : Ratio × Option Nat :=
  priced m.price (((b.costs.find? (·.model == m.name)).map (·.extras)).getD noExtras) x

/-- The client charge in the unit, where its price came from, and its token tier. The most specific
price wins: the route's entry; else the served model's entry; else, for USD or credits, the cost plus
`markupPercent` percent (`cost · (100 + p) / 100`) in the unit; else the count (all five token counts, or 1 request). -/
def clientCharge (b : Billing) (route : String) (m : ModelCfg) (x : Metered) (usd : Ratio) :
    Ratio × PriceSource × Option Nat :=
  match b.prices.routes.find? (·.name == route) with
  | some e => let (c, t) := priced e.price.tokens e.price.extras x; (c, .route route, t)
  | none =>
    match b.prices.models.find? (·.name == m.name) with
    | some e => let (c, t) := priced e.price.tokens e.price.extras x; (c, .model m.name, t)
    | none =>
      let p := b.prices.markupPercent
      match convert b.unit ⟨usd.num * (100 * p.den + p.num), usd.den * (100 * p.den)⟩ .toUnit with
      | some c => (c, .markup p, none)
      | none =>
        let u := x.tokens
        (match b.unit with
         | .requests => ⟨1, 1⟩
         | _ => Ratio.ofNat (u.input + u.cacheRead + u.cacheWrite + u.output + u.reasoning), .count, none)

/-- An OpenAI embeddings answer: its cost is the token price alone, `price.input` per 1M input tokens
(`Price.cost`). -/
def isEmbeddings (m : Module) (r : NativeResponse) : Bool :=
  match answerBody m r with
  | .ok b => (Usage.embeddingsTokens b).isSome
  | .error _ => false

/-- Where a charge for user `user` on deployment `d` at time `time` gets once the config (in the
basis) and the billing section are valid: the user (unknown: the error), the deployment's provider
and model (unknown: a usage error), a user whose windows do not hold the time (unknown). -/
def reach (c : Config) (b : Billing) (user : UserRef) (d : String) (time : Nat) :
    Except Obs (Who × ProviderCfg × ModelCfg) :=
  match who b user with
  | .error (.unknownKey k) => .error (.chargeError (.unknownKey k))
  | .error (.unknownUser u) => .error (.chargeError (.unknownUser u))
  | .error _ => .error (.chargeError (.unknownUser ""))
  | .ok w =>
    match c.info d with
    | none => .error (.chargeError (.usage (.unknownDeployment d)))
    | some (_, p, m) => if !w.windowed time then .error (.chargeError (.unknownUser w.user.id)) else .ok (w, p, m)

/-- The record of what was metered, `x`, for user `w` on model `m`, route `route`, deployment `d`,
request id `rid`, time `time`, labels `labels`, priced by its tokens alone when `emb` (an OpenAI
embeddings answer), with the counts `est` names estimated: cost, client charge, the current windows
at the request's time of every limit of the user and of its account, whose balance it decreases
(prepaid: the account's, else the user's), and the labels unchanged. -/
def mkRecord (b : Billing) (w : Who) (m : ModelCfg) (route d rid : String) (time : Nat)
    (labels : List (String × String)) (x : Metered) (emb : Bool) (est : Estimated) : ChargeRecord :=
  let (usd, ct) := if emb then m.price.cost x.tokens else cost b m x
  let (ch, src, cht) := clientCharge b route m x usd
  let windows := w.limits.filterMap fun (sc, owner, _, anchor, l) =>
    (window l.window anchor time).map fun (s, e) => (⟨sc, owner, l.name, s, e⟩ : WindowRef)
  let bal := if w.plan.prepaid then some (match w.user.account with
    | some a => (Scope.account, a)
    | none => (Scope.user, w.user.id)) else none
  ⟨rid, w.user.id, w.user.plan, w.user.account, route, d, m.name,
    x, usd, ct, ch, b.unit, src, cht, windows, bal, labels, est⟩

/-- The charge once the config (in the basis) and the billing section are valid (`reach`), with
what was metered given by `meter` from the deployment's module and model: a usage error is the
error; else the record (`mkRecord`) of what was metered, whether it is priced as an embeddings
answer and which counts were estimated. -/
def recordOf (c : Config) (b : Billing) (user : UserRef) (route d rid : String) (time : Nat)
    (labels : List (String × String))
    (meter : Module → ModelCfg → Except UsageError (Metered × Bool × Estimated)) : Obs :=
  match reach c b user d time with
  | .error o => o
  | .ok (w, p, m) =>
    match meter p.module m with
    | .error e => .chargeError (.usage e)
    | .ok (x, emb, est) => .charged (mkRecord b w m route d rid time labels x emb est)

/-- The charge of an answer given raw (`charge`): what is metered of it, nothing estimated. -/
def chargeChecked (c : Config) (b : Billing) (q : ChargeQuery) : Obs :=
  recordOf c b q.user q.route q.deployment q.requestId q.time q.labels fun mod _ =>
    (metered mod q.response).map fun x => (x, isEmbeddings mod q.response, ⟨false, false⟩)

/-- The `charge` command: the config checked (in the basis), then the billing section. -/
def chargeObs (c : Config) (b : Billing) (q : ChargeQuery) : Obs :=
  let c := c.basis
  match c.check with
  | some e => .invalidConfig e
  | none =>
    match check c b with
    | some e => .invalidBilling e
    | none => chargeChecked c b q

end Billing

end Spec
