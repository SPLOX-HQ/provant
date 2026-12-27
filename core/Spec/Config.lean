import Spec.Types
import Spec.Errors
/-
The tenant configuration: exact rationals, the check a config must pass (the first problem in
document order, with its path), and a route's strategy tree in the basis: references to other
routes put in place, model leaves made the ordered fallback over their deployments, and the sugar
(`single`, `fallback`, `loadbalance`, `conditional`, `decision_model`) replaced by its expansion
into `leaf`, `guard`, `first`, `weighted`. In words: docs/SPEC.md, section "Config".
-/
namespace Spec

/-! ## Exact rationals -/

namespace Ratio
def zero : Ratio := ⟨0, 1⟩
def ofNat (n : Nat) : Ratio := ⟨n, 1⟩
def add (a b : Ratio) : Ratio := ⟨a.num * b.den + b.num * a.den, a.den * b.den⟩
def mul (a b : Ratio) : Ratio := ⟨a.num * b.num, a.den * b.den⟩
/-- `a - b`, never below 0 (used only where `b ≤ a`). -/
def sub (a b : Ratio) : Ratio := ⟨a.num * b.den - b.num * a.den, a.den * b.den⟩
def div (a b : Ratio) : Ratio := ⟨a.num * b.den, a.den * b.num⟩
def lt (a b : Ratio) : Bool := a.num * b.den < b.num * a.den
def le (a b : Ratio) : Bool := a.num * b.den ≤ b.num * a.den
/-- Lowest terms. -/
def norm (r : Ratio) : Ratio :=
  if r.den = 0 then r else ⟨r.num / Nat.gcd r.num r.den, r.den / Nat.gcd r.num r.den⟩
def sum (l : List Ratio) : Ratio := l.foldl add zero
end Ratio

/-! ## Names and lookups -/

/-- A deployment's id: `provider/name`. -/
def DeploymentCfg.id (d : DeploymentCfg) : String := d.provider ++ "/" ++ d.name

def Capabilities.has (c : Capabilities) : Capability → Bool
  | .tools => c.tools
  | .vision => c.vision
  | .reasoning => c.reasoning
  | .embeddings => c.embeddings

namespace Config
def deployment? (c : Config) (d : String) : Option DeploymentCfg := c.deployments.find? (·.id == d)
def provider? (c : Config) (n : String) : Option ProviderCfg := c.providers.find? (·.name == n)
def model? (c : Config) (n : String) : Option ModelCfg := c.models.find? (·.name == n)
def route? (c : Config) (n : String) : Option RouteCfg := c.routes.find? (·.name == n)
def key? (c : Config) (n : String) : Option KeyCfg := c.keys.find? (·.name == n)
/-- A deployment with its provider and its model. -/
def info (c : Config) (d : String) : Option (DeploymentCfg × ProviderCfg × ModelCfg) := do
  let dep ← c.deployment? d
  let p ← c.provider? dep.provider
  let m ← c.model? dep.model
  pure (dep, p, m)
/-- The model of a deployment. -/
def modelOf (c : Config) (d : String) : Option ModelCfg := (c.deployment? d).bind fun dep => c.model? dep.model
end Config

/-! ## The check -/

/-- The core error classes, by their client names (`on` may name only these). -/
def errorClasses : List ErrorClass :=
  [.invalidRequest, .authentication, .permission, .notFound, .requestTooLarge,
   .contextLengthExceeded, .unsupportedFeature, .rateLimited, .quotaExceeded, .overloaded,
   .serverError, .timeout, .refused, .streamInterrupted]

namespace Check

def err (path : String) (p : ConfigProblem) : Option ConfigError := some ⟨path, p⟩

/-- The first problem of a list of checks, in order. -/
def first (l : List (Option ConfigError)) : Option ConfigError := (l.filterMap id).head?

def idx (p : String) (i : Nat) : String := p ++ "[" ++ toString i ++ "]"

def ratio (path : String) (r : Ratio) : Option ConfigError :=
  if r.den = 0 then err path .zeroDenominator else none

def optRatio (path : String) : Option Ratio → Option ConfigError
  | some r => ratio path r
  | none => none

/-- The first name listed a second time, at that second place. -/
def dup (path : String → String) (names : List String) : Option ConfigError :=
  if names.Nodup then none else
  match (names.zipIdx).find? (fun (n, i) => (names.take i).contains n) with
  | some (n, _) => err (path n) (.duplicateName n)
  | none => err (path "") (.duplicateName "")

def cond (path : String) : Cond → Option ConfigError
  | .priceInAtMost r | .priceOutAtMost r => ratio path r
  | .not a => cond path a
  | .and a b | .or a b => (cond path a).or (cond path b)
  | _ => none

def leaf (c : Config) (path : String) : Leaf → Option ConfigError
  | .deployment d => if (c.deployment? d).isSome then none else err path (.unknownDeployment d)
  | .model m => if (c.model? m).isSome then none else err path (.unknownModel m)

def weight (path : String) (w : Ratio) : Option ConfigError :=
  if w.den = 0 then err path .zeroDenominator
  else if w.num = 0 then err path .nonPositiveWeight else none

mutual
/-- A strategy tree: every reference exists, every weight is a positive rational, no list of
options is empty, no guard has a zero denominator. -/
def strategy (c : Config) (path : String) : Strategy → Option ConfigError
  | .leaf l | .single l => leaf c path l
  | .ref r => if (c.route? r).isSome then none else err path (.unknownRoute r)
  | .guard cd s => (cond (path ++ ".guard") cd).or (strategy c (path ++ ".guard") s)
  | .first os => options c (path ++ ".first") 0 os
  | .fallback os => options c (path ++ ".fallback") 0 os
  | .weighted ws => weights c (path ++ ".weighted") 0 ws
  | .loadbalance ws => weights c (path ++ ".loadbalance") 0 ws
  | .conditional bs os =>
    match bs with
    | .nil => err path .emptyOptions
    | _ => (branches c (path ++ ".conditional") 0 bs).or (optionsOpt c (path ++ ".otherwise") 0 os)
  | .decisionModel _ cs os =>
    match cs with
    | .nil => err path .emptyOptions
    | _ => (choices c (path ++ ".choices") 0 cs).or (optionsOpt c (path ++ ".otherwise") 0 os)

/-- A non-empty list of options. -/
def options (c : Config) (path : String) (i : Nat) : Strategy.Options → Option ConfigError
  | .nil => if i = 0 then err path .emptyOptions else none
  | .cons s t => (strategy c (idx path i) s).or (options c path (i + 1) t)

/-- A list of options that may be empty. -/
def optionsOpt (c : Config) (path : String) (i : Nat) : Strategy.Options → Option ConfigError
  | .nil => none
  | .cons s t => (strategy c (idx path i) s).or (optionsOpt c path (i + 1) t)

def weights (c : Config) (path : String) (i : Nat) : Strategy.Weights → Option ConfigError
  | .nil => if i = 0 then err path .emptyOptions else none
  | .cons w s t => (weight (idx path i) w).or ((strategy c (idx path i) s).or (weights c path (i + 1) t))

def branches (c : Config) (path : String) (i : Nat) : Strategy.Branches → Option ConfigError
  | .nil => none
  | .cons cd s t => (cond (idx path i) cd).or ((strategy c (idx path i) s).or (branches c path (i + 1) t))

def choices (c : Config) (path : String) (i : Nat) : Strategy.Choices → Option ConfigError
  | .nil => none
  | .cons _ s t => (strategy c (idx path i) s).or (choices c path (i + 1) t)
end

mutual
/-- The routes a tree names by `ref`. -/
def refs : Strategy → List String
  | .ref r => [r]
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

/-- The routes a route's tree names, directly. -/
def routeRefs (c : Config) (r : String) : List String := ((c.route? r).map (refs ·.strategy)).getD []

/-- Routes reachable from `rs` in at most `n` further steps of `ref`. -/
def reach (c : Config) : Nat → List String → List String
  | 0, rs => rs
  | n + 1, rs => rs ++ reach c n (rs.flatMap (routeRefs c))

/-- Route `r` reaches itself through `ref`. -/
def cyclic (c : Config) (r : String) : Bool := (reach c c.routes.length (routeRefs c r)).contains r

def price (path : String) (p : Price) : Option ConfigError :=
  first ([ratio path p.input, ratio path p.output, ratio path p.cacheRead, ratio path p.cacheWrite,
    optRatio path p.reasoning]
    ++ (p.tiers.zipIdx).map (fun (t, i) =>
      let tp := idx (path ++ ".tiers") i
      first [ratio tp t.input, ratio tp t.output, optRatio tp t.cacheRead, optRatio tp t.cacheWrite,
        optRatio tp t.reasoning])
    ++ [if (p.tiers.zip p.tiers.tail).all (fun (a, b) => a.aboveInputTokens < b.aboveInputTokens) then none
        else err (path ++ ".tiers") .unorderedTiers])

def model (m : ModelCfg) : Option ConfigError :=
  let path := "models." ++ m.name
  first [price (path ++ ".price") m.price,
    if (m.efforts.map (·.2)).Nodup ∧ ¬(m.capabilities.reasoning ∧ m.efforts = []) then none
    else err (path ++ ".efforts") .badEfforts,
    match m.bytesPerToken with
    | some r =>
      if r.den = 0 then err (path ++ ".bytes_per_token") .zeroDenominator
      else if r.num = 0 then err (path ++ ".bytes_per_token") .nonPositiveBytesPerToken else none
    | none => none]

def deployment (c : Config) (d : DeploymentCfg) (i : Nat) : Option ConfigError :=
  let path := idx "deployments" i
  first [if (c.provider? d.provider).isSome then none else err (path ++ ".provider") (.unknownProvider d.provider),
    if (c.model? d.model).isSome then none else err (path ++ ".model") (.unknownModel d.model),
    if ((c.deployments.take i).map (·.id)).contains d.id then err path (.duplicateName d.id) else none,
    optRatio (path ++ ".timeout") d.timeout, optRatio (path ++ ".ttft_timeout") d.ttftTimeout]

def route (c : Config) (r : RouteCfg) : Option ConfigError :=
  let path := "routes." ++ r.name
  first ((r.on.map fun n => if (errorClasses.map ErrorClass.name).contains n then none
      else err (path ++ ".on") (.unknownErrorClass n))
    ++ [strategy c (path ++ ".strategy") r.strategy,
        if cyclic c r.name then err (path ++ ".strategy") (.routeCycle r.name) else none])

def key (c : Config) (k : KeyCfg) : Option ConfigError :=
  let path := "keys." ++ k.name
  first ((k.routes.map fun r => if (c.route? r).isSome then none else err (path ++ ".routes") (.unknownRoute r))
    ++ [match k.budget with | some b => ratio (path ++ ".budget") b.usd | none => none])

end Check

/-! ## Sugar -/

mutual
/-- The tree with its sugar replaced by its expansion into the basis, everywhere:
`single l` = `leaf l`; `fallback os` = `first os`; `loadbalance ws` = `weighted ws`;
`conditional bs os` = `first` of `guard c s` per branch, then `os`; `decisionModel _ cs os` =
`first` of `guard (classifier name) s` per choice, then `os`. -/
def desugar : Strategy → Strategy
  | .leaf l | .single l => .leaf l
  | .ref r => .ref r
  | .guard cd s => .guard cd (desugar s)
  | .first os | .fallback os => .first (desugarO os)
  | .weighted ws | .loadbalance ws => .weighted (desugarW ws)
  | .conditional bs os => .first (desugarB (desugarO os) bs)
  | .decisionModel _ cs os => .first (desugarC (desugarO os) cs)
def desugarO : Strategy.Options → Strategy.Options
  | .nil => .nil
  | .cons s t => .cons (desugar s) (desugarO t)
def desugarW : Strategy.Weights → Strategy.Weights
  | .nil => .nil
  | .cons w s t => .cons w (desugar s) (desugarW t)
def desugarB (rest : Strategy.Options) : Strategy.Branches → Strategy.Options
  | .nil => rest
  | .cons cd s t => .cons (.guard cd (desugar s)) (desugarB rest t)
def desugarC (rest : Strategy.Options) : Strategy.Choices → Strategy.Options
  | .nil => rest
  | .cons n s t => .cons (.guard (.classifier n) (desugar s)) (desugarC rest t)
end

/-- The config with every route's tree in the basis. Every command works on it: a tree written
with sugar and the same tree written out decide, explain and fail alike (a problem in sugar is
reported at its place in the expansion). -/
def Config.basis (c : Config) : Config :=
  { c with routes := c.routes.map fun r => { r with strategy := desugar r.strategy } }

/-- The config with no model's `bytes_per_token`: what the checks of deployments, routes and keys
read (none of them reads it). -/
def Config.plain (c : Config) : Config :=
  { c with models := c.models.map fun m => { m with bytesPerToken := none } }

/-- The configuration check: the first problem, in document order (version; providers; models;
deployments; routes; keys; within each, entry by entry), with its path. `none`: valid. -/
def Config.check (c : Config) : Option ConfigError :=
  Check.first ([if c.version = 1 then none else Check.err "version" (.unsupportedVersion c.version),
      Check.dup ("providers." ++ ·) (c.providers.map (·.name)),
      Check.dup ("models." ++ ·) (c.models.map (·.name))]
    ++ c.models.map Check.model
    ++ (c.deployments.zipIdx).map (fun (d, i) => Check.deployment c.plain d i)
    ++ [Check.dup ("routes." ++ ·) (c.routes.map (·.name))]
    ++ c.routes.map (Check.route c.plain)
    ++ [Check.dup ("keys." ++ ·) (c.keys.map (·.name))]
    ++ c.keys.map (Check.key c.plain))

/-! ## The tree in the basis -/

/-- Options of a list, in order. -/
def optionsOf : List Strategy → Strategy.Options
  | [] => .nil
  | s :: t => .cons s (optionsOf t)

/-- A leaf in the basis: a deployment, or a model as the ordered fallback over its deployments in
config order. -/
def leafTree (c : Config) : Leaf → Strategy
  | .deployment d => .leaf (.deployment d)
  | .model m => .first (optionsOf ((c.deployments.filter (·.model == m)).map fun d => .leaf (.deployment d.id)))

mutual
/-- The tree with every `ref r` replaced by `sub r`, every leaf by `leafTree`, and the sugar by its
expansion: `single l` = `leaf l`; `fallback os` = `first os`; `loadbalance ws` = `weighted ws`;
`conditional bs os` = `first` of `guard c s` per branch, then `os`; `decisionModel _ cs os` =
`first` of `guard (classifier name) s` per choice, then `os`. -/
def expand (c : Config) (sub : String → Strategy) : Strategy → Strategy
  | .leaf l | .single l => leafTree c l
  | .ref r => sub r
  | .guard cd s => .guard cd (expand c sub s)
  | .first os | .fallback os => .first (expandO c sub os)
  | .weighted ws | .loadbalance ws => .weighted (expandW c sub ws)
  | .conditional bs os => .first (expandB c sub (expandO c sub os) bs)
  | .decisionModel _ cs os => .first (expandC c sub (expandO c sub os) cs)
def expandO (c : Config) (sub : String → Strategy) : Strategy.Options → Strategy.Options
  | .nil => .nil
  | .cons s t => .cons (expand c sub s) (expandO c sub t)
def expandW (c : Config) (sub : String → Strategy) : Strategy.Weights → Strategy.Weights
  | .nil => .nil
  | .cons w s t => .cons w (expand c sub s) (expandW c sub t)
def expandB (c : Config) (sub : String → Strategy) (rest : Strategy.Options) : Strategy.Branches → Strategy.Options
  | .nil => rest
  | .cons cd s t => .cons (.guard cd (expand c sub s)) (expandB c sub rest t)
def expandC (c : Config) (sub : String → Strategy) (rest : Strategy.Options) : Strategy.Choices → Strategy.Options
  | .nil => rest
  | .cons n s t => .cons (.guard (.classifier n) (expand c sub s)) (expandC c sub rest t)
end

/-- A tree with its references put in place, `n` levels deep (a reference past that, or to no
route, is an empty fallback; a checked config has no cycle, so its route count is deep enough). -/
def resolve (c : Config) : Nat → Strategy → Strategy
  | 0, s => expand c (fun _ => .first .nil) s
  | n + 1, s => expand c (fun r => match c.route? r with
      | some rc => resolve c n rc.strategy
      | none => .first .nil) s

/-- A route's tree in the basis: only `leaf (deployment _)`, `guard`, `first`, `weighted`. -/
def Config.tree (c : Config) (rc : RouteCfg) : Strategy := resolve c (c.routes.length + 1) rc.strategy

mutual
/-- The deployments of a basis tree, in tree order. -/
def leaves : Strategy → List String
  | .leaf (.deployment d) => [d]
  | .guard _ s => leaves s
  | .first os => leavesO os
  | .weighted ws => leavesW ws
  | _ => []
def leavesO : Strategy.Options → List String
  | .nil => []
  | .cons s t => leaves s ++ leavesO t
def leavesW : Strategy.Weights → List String
  | .nil => []
  | .cons _ s t => leaves s ++ leavesW t
end

end Spec
