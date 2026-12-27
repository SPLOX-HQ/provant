import Spec.Config
import Spec.Client
import Spec.Seal
/-
The router: `route(config, key, request features, route state, health table, random number,
classifier answer?) → Decision`, a plain function. What the gateway knows (`Know`), the guard
predicates, the two readings of a basis tree (every deployment it may pick, `choices`; the one the
random number picks, `pick`), the route state signed with HMAC-SHA-256, the overrides, and the
decision. In words: docs/SPEC.md, section "Router".
-/
namespace Spec

/-! ## HMAC-SHA-256 and the route state -/

/-- The UTF-8 bytes of a text. -/
def utf8Bytes (s : String) : List Nat := s.toList.flatMap Sha256.utf8

/-- HMAC-SHA-256 (RFC 2104): block 64 bytes, a longer key hashed first. -/
def hmac (key msg : List Nat) : List Nat :=
  let k := if key.length > 64 then Sha256.digest key else key
  let k := k ++ List.replicate (64 - k.length) 0
  Sha256.digest (k.map (· ^^^ 0x5c) ++ Sha256.digest (k.map (· ^^^ 0x36) ++ msg))

/-- What the gateway remembers of a chat between requests: the route, the deployment the chat is
on, whether that request was inside a tool loop. -/
structure RouteState where
  route : String
  current : String
  toolLoop : Bool
  deriving DecidableEq

/-- The state as text: each part length-prefixed, so different states are different texts. -/
def RouteState.text (s : RouteState) : String :=
  strOf (Digest.str s.route ++ Digest.str s.current ++ Digest.bool s.toolLoop)

/-- The signed state carried in `provant.route`: its text, `.`, the HMAC of the text in hex. -/
def RouteState.sign (secret : String) (s : RouteState) : String :=
  s.text ++ "." ++ Sha256.hex (hmac (utf8Bytes secret) (utf8Bytes s.text))

namespace StateText
def digit (c : Char) : Bool := '0' ≤ c && c ≤ '9'
/-- `digits;` -/
def nat (cs : List Char) : Option (Nat × List Char) :=
  match cs.dropWhile digit with
  | ';' :: r =>
    let ds := cs.takeWhile digit
    if ds = [] then none else some (ds.foldl (fun n d => 10 * n + (d.toNat - '0'.toNat)) 0, r)
  | _ => none
/-- `length;text` -/
def str (cs : List Char) : Option (String × List Char) :=
  match nat cs with
  | some (n, r) => if r.length < n then none else some (strOf (r.take n), r.drop n)
  | none => none
/-- The state a signed text names, read without looking at the signature: the text before the
last 65 characters (`.` and 64 hex digits). -/
def parse (x : String) : Option RouteState :=
  let cs := x.toList
  match str (cs.take (cs.length - 65)) with
  | some (route, r) =>
    match str r with
    | some (current, ['t']) => some ⟨route, current, true⟩
    | some (current, ['f']) => some ⟨route, current, false⟩
    | _ => none
  | none => none
end StateText

/-- A carried state is read only when it is exactly the signature of the state it names; anything
else (modified, unsigned, signed with another secret) is no state. -/
def readState (secret : String) (x : String) : Option RouteState :=
  match StateText.parse x with
  | some s => if s.sign secret = x then some s else none
  | none => none

/-! ## What the request says -/

namespace Features

def messages (j : Json) : List Json := (j.getArr "messages").getD []

def role (m : Json) : Option String := m.getStr "role"

/-- The parts of a message's content array. -/
def parts (m : Json) : List Json := ((m.field? "content").bind Json.items?).getD []

/-- Image parts (`{"type":"image_url",...}`) of the messages' content arrays. -/
def images (j : Json) : Nat :=
  ((messages j).flatMap parts).countP (fun it => it.field? "type" == some (.str "image_url"))

/-- The UTF-8 bytes of a message's text: its content string, or the texts of its content parts. -/
def textBytes (m : Json) : Nat :=
  match m.field? "content" with
  | some (.str s) => s.utf8ByteSize
  | some (.arr is) => (is.toList.map fun it => ((it.getStr "text").map String.utf8ByteSize).getD 0).sum
  | _ => 0

end Features

/-- What routing reads of the client request. -/
structure Features where
  /-- In the order tools, vision, reasoning. -/
  needs : List Capability
  /-- Estimated input tokens. -/
  estimate : Nat
  /-- The last message is a user message. -/
  turnBoundary : Bool
  /-- The last message is a tool result: the agent turn is still running. -/
  toolLoop : Bool
  maxTokens : Option Nat
  effort : Option Effort

/-- The features of a client request: needs `vision` with an image part, `tools` with a tool or a
tool message or an assistant tool call, `reasoning` with a `reasoning_effort` other than `none`;
estimate = ⌈UTF-8 bytes of the messages' text / 4⌉ + 1600 per image. -/
def features (j : Json) : Features :=
  let ms := Features.messages j
  let last := (ms.getLast?.bind Features.role)
  let tools := !((j.getArr "tools").getD []).isEmpty
    || ms.any (fun m => Features.role m == some "tool" || (Client.get m "tool_calls").isSome)
  let vision := Features.images j > 0
  let effort := (j.getStr "reasoning_effort").bind Client.effortOf
  let reasoning := match j.getStr "reasoning_effort" with
    | some e => e != "none"
    | none => false
  { needs := [(Capability.tools, tools), (.vision, vision), (.reasoning, reasoning)].filterMap
      fun (c, b) => if b then some c else none
    estimate := ((ms.map Features.textBytes).sum + 3) / 4 + 1600 * Features.images j
    turnBoundary := last == some "user"
    toolLoop := last == some "tool"
    maxTokens := (j.getNat "max_completion_tokens").or (j.getNat "max_tokens")
    effort }

/-- The signed state of the request: `provant.route` of its last assistant message. -/
def carriedState (j : Json) : Option String :=
  ((Features.messages j).reverse.find? (Features.role · == some "assistant")).bind fun m =>
    (m.field? "provant").bind (·.getStr "route")

/-! ## Overrides (the client's `"provider"` member) -/

inductive SortBy where
  | price
  | latency
  deriving DecidableEq

structure Overrides where
  /-- Providers, in the order to prefer them; a provider not listed is not used. -/
  order : Option (List String)
  allowFallbacks : Bool
  sort : Option SortBy
  maxPrompt : Option Ratio
  maxCompletion : Option Ratio
  requireParameters : Bool
  denyDataCollection : Bool

def Overrides.none : Overrides := ⟨Option.none, true, Option.none, Option.none, Option.none, false, false⟩

namespace Overrides

def bad {α : Type} (param : String) (msg : String) : Except RouteError α := .error (.invalidRequest param msg)

/-- A non-negative JSON number as an exact rational. -/
def ratio? : Json → Option Ratio
  | .num m e => if m < 0 then Option.none else some ⟨m.toNat, 10 ^ e⟩
  | _ => Option.none

/-- The members a client may give, by name. -/
def known : List String :=
  ["order", "allow_fallbacks", "sort", "max_price", "require_parameters", "data_collection"]

def permitted (perm : OverridesCfg) : String → Bool
  | "order" => perm.order
  | "allow_fallbacks" => perm.allowFallbacks
  | "sort" => perm.sort
  | "max_price" => perm.maxPrice
  | "require_parameters" => perm.requireParameters
  | "data_collection" => perm.dataCollection
  | _ => false

/-- Every member, in order, is known, permitted by the config, and given once. -/
def checkMembers (perm : OverridesCfg) (seen : List String) : List (String × Json) → Except RouteError Unit
  | [] => .ok ()
  | (k, _) :: t =>
    if !known.contains k then bad ("provider." ++ k) "an unknown provider member"
    else if !permitted perm k then .error (.overrideNotAllowed k)
    else if seen.contains k then bad ("provider." ++ k) "a provider member given twice"
    else checkMembers perm (k :: seen) t

def bool (ms : Json.Members) (k : String) (dflt : Bool) : Except RouteError Bool :=
  match ms.get? k with
  | Option.none => .ok dflt
  | some (.bool b) => .ok b
  | some _ => bad ("provider." ++ k) "a value that is not a boolean"

def price (pm : Json.Members) (k : String) : Except RouteError (Option Ratio) :=
  match pm.get? k with
  | Option.none => .ok Option.none
  | some v => match ratio? v with
    | some r => .ok (some r)
    | Option.none => bad ("provider.max_price." ++ k) "a price that is not a non-negative number"

def orderOf (ms : Json.Members) : Except RouteError (Option (List String)) :=
  match ms.get? "order" with
  | Option.none => .ok Option.none
  | some v => match v.items?.bind (·.mapM Json.str?) with
    | some ns => .ok (some ns)
    | Option.none => bad "provider.order" "an order that is not a list of provider names"

def sortBy (ms : Json.Members) : Except RouteError (Option SortBy) :=
  match ms.get? "sort" with
  | Option.none => .ok Option.none
  | some (.str "price") => .ok (some .price)
  | some (.str "latency") => .ok (some .latency)
  | some _ => bad "provider.sort" "a sort that is not price or latency"

def maxPrices (ms : Json.Members) : Except RouteError (Option Ratio × Option Ratio) :=
  match ms.get? "max_price" with
  | Option.none => .ok (Option.none, Option.none)
  | some (.obj pm) =>
    if pm.toList.all (fun kv => kv.1 == "prompt" || kv.1 == "completion") then
      match price pm "prompt", price pm "completion" with
      | .ok a, .ok b => .ok (a, b)
      | .error e, _ => .error e
      | _, .error e => .error e
    else bad "provider.max_price" "a max_price member that is not prompt or completion"
  | some _ => bad "provider.max_price" "a max_price that is not an object"

def deny (ms : Json.Members) : Except RouteError Bool :=
  match ms.get? "data_collection" with
  | Option.none => .ok false
  | some (.str "allow") => .ok false
  | some (.str "deny") => .ok true
  | some _ => bad "provider.data_collection" "a data_collection that is not allow or deny"

def errOf {α : Type} : Except RouteError α → Option RouteError
  | .error e => some e
  | .ok _ => Option.none

def val {α : Type} (x : Except RouteError α) (d : α) : α :=
  match x with
  | .ok a => a
  | .error _ => d

/-- The overrides of a request: its members checked in order, then each read by name; the first
problem is the answer. -/
def read (perm : OverridesCfg) : Option Json → Except RouteError Overrides
  | Option.none | some .null => .ok Overrides.none
  | some (.obj ms) =>
    match ([errOf (checkMembers perm [] ms.toList), errOf (orderOf ms), errOf (bool ms "allow_fallbacks" true),
        errOf (sortBy ms), errOf (maxPrices ms), errOf (bool ms "require_parameters" false),
        errOf (deny ms)].filterMap id).head? with
    | some e => .error e
    | Option.none => .ok ⟨val (orderOf ms) Option.none, val (bool ms "allow_fallbacks" true) true,
        val (sortBy ms) Option.none, (val (maxPrices ms) (Option.none, Option.none)).1,
        (val (maxPrices ms) (Option.none, Option.none)).2, val (bool ms "require_parameters" false) false,
        val (deny ms) false⟩
  | some _ => bad "provider" "a provider member that is not an object"

end Overrides

/-! ## Why a deployment is passed over -/

/-- What the gateway knows when it routes. -/
structure Know where
  config : Config
  features : Features
  overrides : Overrides
  key : KeyCfg
  classifier : Option String
  health : List HealthEntry
  now : Nat
  /-- What a budget guard says of the end user's (or its account's) limit by name; `route` has no
  end user, so there it is false (`noBudget`). -/
  budget : Scope → String → BudgetTest → Bool

def Know.entry (K : Know) (d : String) : Option HealthEntry := K.health.find? (·.deployment == d)
def Know.latency (K : Know) (d : String) : Option Nat := (K.entry d).bind (·.latencyMs)

/-- The model has a level for the effort; one without levels takes `none` (`level`). -/
def ModelCfg.takes (m : ModelCfg) (e : Effort) : Bool :=
  m.efforts.any (·.1 == e) || m.efforts.isEmpty && e == .none

/-- Reasons that do not depend on health, in this order: a capability the request needs, the
context window, `require_parameters`, `order`, `max_price`, `data_collection`. A deployment the
config does not have is passed over as not in order (a checked config's trees name none). -/
def Know.unfit (K : Know) (d : String) : Option SkipReason :=
  match K.config.info d with
  | none => some .notInOrder
  | some (_, p, m) =>
    let f := K.features
    let o := K.overrides
    match f.needs.find? (!m.capabilities.has ·) with
    | some c => some (.missing c)
    | none =>
    if m.capabilities.context < f.estimate then some (.context m.capabilities.context f.estimate)
    else if o.requireParameters && !((f.maxTokens.all (· ≤ m.capabilities.maxOutput))
        && f.effort.all m.takes) then some .parameters
    else if o.order.any (fun ps => !ps.contains p.name) then some .notInOrder
    else if o.maxPrompt.any (fun x => Ratio.lt x m.price.input)
        || o.maxCompletion.any (fun x => Ratio.lt x m.price.output) then some .overMaxPrice
    else if o.denyDataCollection && p.dataCollection then some .dataCollection
    else none

/-- Health: paused until a later time; more than `allowed_fails` failures less than
`cooldown_seconds` ago (and not later than now); its requests or tokens of the last minute at its rpm or tpm. -/
def Know.unhealthy (K : Know) (d : String) : Option SkipReason :=
  match K.entry d, K.config.deployment? d with
  | some e, some dep =>
    let recent := (e.failures.filter fun t =>
      decide (t ≤ K.now ∧ K.now - t < K.config.health.cooldownSeconds)).length
    match e.pausedUntil with
    | some t => if K.now < t then some (.paused t) else Know.unhealthy.rest K e dep recent
    | none => Know.unhealthy.rest K e dep recent
  | _, _ => none
where
  rest (K : Know) (e : HealthEntry) (dep : DeploymentCfg) (recent : Nat) : Option SkipReason :=
    if recent > K.config.health.allowedFails then some (.failing recent)
    else if dep.rpm.any (· ≤ e.requests) then some .overRpm
    else if dep.tpm.any (· ≤ e.tokens) then some .overTpm
    else none

def Know.reason (K : Know) (d : String) : Option SkipReason := (K.unfit d).or (K.unhealthy d)

/-! ## Guards and the two readings of a tree -/

/-- A guard's predicate, for deployment `d` below it. -/
def Know.holds (K : Know) (d : String) : Cond → Bool
  | .always => true
  | .needs c => K.features.needs.contains c
  | .inputAtLeast n => n ≤ K.features.estimate
  | .priceInAtMost x => (K.config.modelOf d).any fun m => Ratio.le m.price.input x
  | .priceOutAtMost x => (K.config.modelOf d).any fun m => Ratio.le m.price.output x
  | .latencyAtMost ms => (K.latency d).all (· ≤ ms)
  | .key n => K.key.name == n
  | .keyTag t => K.key.tags.contains t
  | .classifier a => K.classifier == some a
  | .turnBoundary => K.features.turnBoundary
  | .toolLoop => K.features.toolLoop
  | .budget sc l t => K.budget sc l t
  | .not a => !K.holds d a
  | .and a b => K.holds d a && K.holds d b
  | .or a b => K.holds d a || K.holds d b

mutual
/-- Every deployment a basis tree may pick among those `ok` admits, over every random number, each
with the branches taken at the weighted choices on its way. `guard` admits only what its predicate
holds for; `first` is its first option that may pick anything; `weighted` is any option that may
pick anything. -/
def choices (K : Know) (ok : String → Bool) : Strategy → List (List Nat × String)
  | .leaf (.deployment d) => if ok d then [([], d)] else []
  | .guard cd s => choices K (fun d => ok d && K.holds d cd) s
  | .first os => choicesO K ok os
  | .weighted ws => choicesW K ok 0 ws
  | _ => []
def choicesO (K : Know) (ok : String → Bool) : Strategy.Options → List (List Nat × String)
  | .nil => []
  | .cons s t => if (choices K ok s).isEmpty then choicesO K ok t else choices K ok s
def choicesW (K : Know) (ok : String → Bool) (i : Nat) : Strategy.Weights → List (List Nat × String)
  | .nil => []
  | .cons _ s t => (choices K ok s).map (fun (p, d) => (i :: p, d)) ++ choicesW K ok (i + 1) t
end

/-- The total weight of the options of a weighted choice that may pick anything. -/
def liveWeight (K : Know) (ok : String → Bool) : Strategy.Weights → Ratio
  | .nil => Ratio.zero
  | .cons w s t => if (choices K ok s).isEmpty then liveWeight K ok t else Ratio.add w (liveWeight K ok t)

mutual
/-- The deployment the random number `u ∈ [0,1)` picks: at a weighted choice, among the options
that may pick anything, the one whose interval of `u · total` holds it; `u` rescaled to that
interval decides the choices below. An option is live only when `ok` admits some deployment it
may pick, and a fresh choice's `ok` is `Know.admits failed`: a deployment that failed in this
request (as unhealthy, unfit or not allowed ones) takes no part, so the same `u` is mapped onto the
intervals of the remaining options only, proportional to their weights. -/
def pick (K : Know) (ok : String → Bool) (u : Ratio) : Strategy → Option String
  | .leaf (.deployment d) => if ok d then some d else none
  | .guard cd s => pick K (fun d => ok d && K.holds d cd) u s
  | .first os => pickO K ok u os
  | .weighted ws => pickW K ok (Ratio.mul u (liveWeight K ok ws)) Ratio.zero ws
  | _ => none
def pickO (K : Know) (ok : String → Bool) (u : Ratio) : Strategy.Options → Option String
  | .nil => none
  | .cons s t => (pick K ok u s).or (pickO K ok u t)
def pickW (K : Know) (ok : String → Bool) (x cum : Ratio) : Strategy.Weights → Option String
  | .nil => none
  | .cons w s t =>
    if (choices K ok s).isEmpty then pickW K ok x cum t
    else if Ratio.lt x (Ratio.add cum w) then pick K ok (Ratio.div (Ratio.sub x cum) w) s
    else pickW K ok x (Ratio.add cum w) t
end

/-- `a` is preferred to `b` by the overrides: earlier provider in `order`, then lower price.in
(`sort: price`) or lower observed latency, an unobserved one last (`sort: latency`). -/
def Know.before (K : Know) (a b : String) : Bool :=
  let pos := fun (d : String) => match K.overrides.order, K.config.info d with
    | some ps, some (_, p, _) => ps.idxOf p.name
    | _, _ => 0
  let price := fun (d : String) => ((K.config.modelOf d).map (·.price.input)).getD Ratio.zero
  pos a < pos b || (pos a == pos b && match K.overrides.sort with
    | some .price => Ratio.lt (price a) (price b)
    | some .latency => match K.latency a, K.latency b with
      | some x, some y => x < y
      | some _, none => true
      | _, _ => false
    | none => false)

/-- A fresh choice: the random number's pick; with `order` or `sort`, the preferred one of every
deployment the tree may pick (the first in tree order among equals). -/
def Know.fresh (K : Know) (ok : String → Bool) (u : Ratio) (tree : Strategy) : Option String :=
  if K.overrides.order.isNone && K.overrides.sort.isNone then pick K ok u tree
  else match (choices K ok tree).map (·.2) with
    | [] => none
    | d :: ds => some (ds.foldl (fun b x => if K.before x b then x else b) d)

/-! ## The decision -/

/-- The core profile a deployment is sent with. -/
def profileOf (dep : DeploymentCfg) (p : ProviderCfg) (m : ModelCfg) : Profile :=
  { module := p.module, issuer := dep.issuer, account := (dep.accountScope.map ("scope:" ++ ·)).getD p.name,
    model := dep.name,
    modelFamily := m.name, accountBound := dep.accountBound || dep.accountScope.isSome,
    modelRule := dep.modelRule.getD (if dep.accountScope.isSome then .exact else .sameFamily),
    efforts := m.efforts, foreignReasoning := dep.foreignReasoning, hideProvider := false,
    contextLimit := 32 * 1024 * 1024, maxOutput := some m.capabilities.maxOutput,
    requestTail := dep.requestTail && dep.accountScope.isNone }

def Config.target? (c : Config) (d : String) : Option Target :=
  (c.info d).map fun (dep, p, m) =>
    ⟨d, p.name, m.name, profileOf dep p m, p.endpoint, p.key, dep.timeout, dep.ttftTimeout⟩

/-- The HTTP status, error type and rule text of a refusal. -/
def RouteError.shown : RouteError → Nat × String × String
  | .invalidRequest p m => (400, "invalid_request", m ++ " at " ++ p)
  | .unknownKey _ => (401, "authentication", "unknown key")
  | .keyExpired _ => (401, "authentication", "key expired")
  | .unknownRoute r => (404, "not_found", "unknown route " ++ r)
  | .routeNotAllowed r => (403, "permission", "route " ++ r ++ " not allowed for this key")
  | .overrideNotAllowed f => (400, "invalid_request", "override provider." ++ f ++ " not allowed")
  | .budgetExceeded _ _ => (402, "budget_exceeded", "budget exceeded")
  | .keyRpmExceeded _ => (429, "rate_limited", "key requests per minute exceeded")
  | .keyTpmExceeded _ => (429, "rate_limited", "key tokens per minute exceeded")
  | .noTarget _ => (503, "no_target", "no deployment qualifies")
  | .exhausted _ _ => (502, "server_error", "attempts exhausted")

/-- The client's reply to a refusal, in the core error format; when attempts are exhausted, the
last provider error's own reply. -/
def RouteError.reply (e : RouteError) : HttpReply :=
  match e with
  | .exhausted _ last => Client.errorReply last
  | _ =>
    let (status, type, rule) := e.shown
    let param := match e with
      | .invalidRequest p _ => Json.str p
      | .overrideNotAllowed f => .str ("provider." ++ f)
      | _ => .null
    ⟨status, Client.json, Json.objOf [("error", Json.objOf [("message", .str rule), ("type", .str type),
      ("code", .null), ("param", param),
      ("provant", Json.objOf [("origin", .str "gateway"), ("rule", .str rule), ("retryable", .bool (status = 429))])])]⟩

def Decision.refuse (e : RouteError) : Decision := .fail e e.reply

/-- The stick rule: a chat keeps its deployment always (`chat`), until a turn boundary (`turn`:
inside a tool loop the last message is a tool result, never a turn boundary), never (`request`). -/
def keeps : Stick → Bool → Bool
  | .chat, _ => true
  | .turn, tb => !tb
  | .request, _ => false

/-- No end user: every budget guard is false (the `route` command). -/
def noBudget : Scope → String → BudgetTest → Bool := fun _ _ _ => false

/-- What the gateway knows for a request of key `k` with overrides `ov`, with budget guards read by
`B` (of each limit, by scope and name, whether a test holds). -/
def RouteQuery.knowB (B : Scope → String → BudgetTest → Bool) (q : RouteQuery) (k : KeyCfg) (ov : Overrides)
    (feat : Json → Features := features) : Know :=
  ⟨q.config, feat q.request, ov, k, q.classifier, q.health, q.now, B⟩

/-- What the gateway knows for a request of key `k` with overrides `ov`, no end user. -/
def RouteQuery.know (q : RouteQuery) (k : KeyCfg) (ov : Overrides) : Know := q.knowB noBudget k ov

/-- The deployments failed in this request. -/
def RouteQuery.failed (q : RouteQuery) : List String := q.attempts.map (·.deployment)

/-- The random number as `u ∈ [0, 1)`: its value mod 2³², over 2³². -/
def RouteQuery.u (q : RouteQuery) : Ratio := ⟨q.random % 4294967296, 4294967296⟩

/-- A deployment a fresh choice may take: no reason to pass it over, not failed in this request. -/
def Know.admits (K : Know) (failed : List String) (d : String) : Bool :=
  (K.reason d).isNone && !failed.contains d

/-- The signed state after a decision for `d`. -/
def RouteQuery.stateFor (q : RouteQuery) (rc : RouteCfg) (d : String) (feat : Json → Features := features) : String :=
  RouteState.sign q.secret ⟨rc.name, d, (feat q.request).toolLoop⟩

/-- The decision `mk` for deployment `d`, with its target and signed state. -/
def toTarget (q : RouteQuery) (rc : RouteCfg) (mk : Target → String → Decision) (d : String)
    (feat : Json → Features := features) : Decision :=
  match q.config.target? d with
  | some t => mk t (q.stateFor rc d feat)
  | none => Decision.refuse (.noTarget [⟨d, .notInOrder⟩])

/-- The deployment a chat keeps: a valid state for this route whose deployment is still in its
tree, when the stick rule keeps it. -/
def RouteQuery.kept (q : RouteQuery) (rc : RouteCfg) (feat : Json → Features := features) : Option String :=
  let ls := (leaves (q.config.tree rc)).eraseDups
  (((carriedState q.request).bind (readState q.secret)).filter
    fun s => s.route == rc.name && ls.contains s.current).bind fun s =>
      if keeps rc.stick (feat q.request).turnBoundary then some s.current else none

/-- The decision once the key, the route and the overrides are accepted.
- Stick: the kept deployment (`kept`) is sent to when it can take the request; when it cannot
  (paused, or without a capability the request needs), the choice is fresh.
- A fresh choice: every deployment that is fit, healthy and not failed in this request is
  admitted; the random number (or the overrides' preference) picks.
- After a failed attempt: a class in `on` leaves it for a fresh choice (`next`), unless the
  client forbade fallbacks; else a retryable error is retried on the same deployment while it is
  healthy and the attempts on it are at most `retries`; else the attempts are exhausted with the
  last error in full. -/
def decideRouteB (B : Scope → String → BudgetTest → Bool) (q : RouteQuery) (k : KeyCfg) (rc : RouteCfg) (ov : Overrides)
    (feat : Json → Features := features) : Decision :=
  let K := q.knowB B k ov feat
  let tree := q.config.tree rc
  let ls := (leaves tree).eraseDups
  match q.attempts.getLast? with
  | none =>
    match (q.kept rc feat).filter fun d => (K.reason d).isNone with
    | some d => toTarget q rc .send d feat
    | none =>
      match K.fresh (K.admits q.failed) q.u tree with
      | some d => toTarget q rc .send d feat
      | none => .refuse (.noTarget (ls.filterMap fun d => (K.reason d).map (⟨d, ·⟩)))
  | some a =>
    if rc.on.contains a.error.cls.name then
      if !ov.allowFallbacks then .refuse (.exhausted q.attempts.length a.error)
      else match K.fresh (K.admits q.failed) q.u tree with
        | some d => toTarget q rc (.next a.deployment) d feat
        | none => .refuse (.exhausted q.attempts.length a.error)
    else if a.error.retryable && (q.failed.count a.deployment ≤ rc.retries)
        && ls.contains a.deployment && (K.reason a.deployment).isNone then toTarget q rc .retry a.deployment feat
    else .refuse (.exhausted q.attempts.length a.error)

/-- The decision with no end user (budget guards false). -/
def decideRoute (q : RouteQuery) (k : KeyCfg) (rc : RouteCfg) (ov : Overrides) : Decision :=
  decideRouteB noBudget q k rc ov

/-- One routing decision, budget guards read by `B`. Before any choice, in order: the key is known,
not expired; the request names a route (`model`) that exists and the key allows; its overrides are
permitted and well formed; the key's spent amount is below its budget; the key is under its rpm and
tpm. -/
def decideB (B : Scope → String → BudgetTest → Bool) (q : RouteQuery) (feat : Json → Features := features) : Decision :=
  let c := q.config
  match c.key? q.key with
  | none => .refuse (.unknownKey q.key)
  | some k =>
    match k.expires with
    | some t => if t ≤ q.now then .refuse (.keyExpired t) else decideKey q k feat
    | none => decideKey q k feat
where
  decideKey (q : RouteQuery) (k : KeyCfg) (feat : Json → Features) : Decision :=
    match q.request.getStr "model" with
    | none => .refuse (.invalidRequest "model" "a request that names no route")
    | some r =>
      match q.config.route? r with
      | none => .refuse (.unknownRoute r)
      | some rc =>
        if !k.routes.contains r then .refuse (.routeNotAllowed r) else
        match Overrides.read q.config.overrides (q.request.field? "provider") with
        | .error e => .refuse e
        | .ok ov =>
          match k.budget with
          | some b => if Ratio.le b.usd q.meter.spent then .refuse (.budgetExceeded q.meter.spent b.usd)
                      else limits q k rc ov feat
          | none => limits q k rc ov feat
  limits (q : RouteQuery) (k : KeyCfg) (rc : RouteCfg) (ov : Overrides) (feat : Json → Features) : Decision :=
    if k.rpm.any (· ≤ q.meter.requests) then .refuse (.keyRpmExceeded (k.rpm.getD 0))
    else if k.tpm.any (· ≤ q.meter.tokens) then .refuse (.keyTpmExceeded (k.tpm.getD 0))
    else decideRouteB B q k rc ov feat

/-- One routing decision with no end user. -/
def decide (q : RouteQuery) : Decision := decideB noBudget q

/-- The `route` command: a config that fails its check is refused whole. -/
def routeObs (q : RouteQuery) : Obs :=
  match q.config.check with
  | some e => .invalidConfig e
  | none => .routed (decide q)

end Spec
