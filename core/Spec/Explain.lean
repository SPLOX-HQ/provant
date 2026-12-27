import Spec.Router
/-
`explain`: every path a route can take, as a finite list, and the user's properties checked over
it. A path starts from what the request needs, the chat's stick state (its current deployment,
at a turn boundary, inside a tool loop) and runs the router's rules on the route's basis tree,
branching wherever the world may answer differently: which deployment a choice takes, whether
every candidate is found unhealthy, and how each attempt ends (sent, or failed with an error
class; one class stands for every class with the same effect on the route: leave by `on`, retry,
give up).

The enumeration over-approximates, so that it is complete for every key, request size, health table,
latency, classifier answer and random number at once: a choice may take any deployment of the tree
that has the needed capabilities and has not failed in this request and whose guards can hold; a
guard on the size, the latency, the key or the classifier may hold either way, the others (needs,
prices, turn boundary, tool loop) are decided. In words: docs/SPEC.md, "Explain".
-/
namespace Spec

namespace Explain

/-- What explain knows of a request. -/
structure Abs where
  config : Config
  needs : List Capability
  turnBoundary : Bool
  toolLoop : Bool

mutual
/-- The predicate can hold for deployment `d`. -/
def canTrue (A : Abs) (d : String) : Cond → Bool
  | .always => true
  | .needs c => A.needs.contains c
  | .priceInAtMost x => (A.config.modelOf d).any fun m => Ratio.le m.price.input x
  | .priceOutAtMost x => (A.config.modelOf d).any fun m => Ratio.le m.price.output x
  | .turnBoundary => A.turnBoundary
  | .toolLoop => A.toolLoop
  | .not a => canFalse A d a
  | .and a b => canTrue A d a && canTrue A d b
  | .or a b => canTrue A d a || canTrue A d b
  | _ => true
/-- The predicate can fail for deployment `d`. -/
def canFalse (A : Abs) (d : String) : Cond → Bool
  | .always => false
  | .needs c => !A.needs.contains c
  | .priceInAtMost x => !((A.config.modelOf d).any fun m => Ratio.le m.price.input x)
  | .priceOutAtMost x => !((A.config.modelOf d).any fun m => Ratio.le m.price.output x)
  | .turnBoundary => !A.turnBoundary
  | .toolLoop => !A.toolLoop
  | .not a => canTrue A d a
  | .and a b => canFalse A d a || canFalse A d b
  | .or a b => canFalse A d a && canFalse A d b
  | _ => true
end

/-- A deployment of the config with every capability the request needs. -/
def fit (A : Abs) (d : String) : Bool :=
  match A.config.info d with
  | some (_, _, m) => A.needs.all m.capabilities.has
  | none => false

mutual
/-- The deployments a choice may take: the leaves `ok` admits whose guards can hold. -/
def cands (A : Abs) (ok : String → Bool) : Strategy → List String
  | .leaf (.deployment d) => if ok d then [d] else []
  | .guard cd s => cands A (fun d => ok d && canTrue A d cd) s
  | .first os => candsO A ok os
  | .weighted ws => candsW A ok ws
  | _ => []
def candsO (A : Abs) (ok : String → Bool) : Strategy.Options → List String
  | .nil => []
  | .cons s t => cands A ok s ++ candsO A ok t
def candsW (A : Abs) (ok : String → Bool) : Strategy.Weights → List String
  | .nil => []
  | .cons _ s t => cands A ok s ++ candsW A ok t
end

/-- One error class for each effect it can have on the route: the first class in `on` (leave),
the first retryable one not in `on` (retry), the first other one (give up). -/
def classes (rc : RouteCfg) : List ErrorClass :=
  let inOn := fun (e : ErrorClass) => rc.on.contains e.name
  (errorClasses.find? inOn).toList ++ (errorClasses.find? (fun e => !inOn e && e.retryable)).toList
    ++ (errorClasses.find? (fun e => !inOn e && !e.retryable)).toList

/-- Every way the request goes on from an attempt on `d`, after the attempts on `failed`: sent;
or failed with each class, then: leaving by `on` for any candidate not failed (or none healthy:
exhausted); retrying while the retries allow (or found unhealthy: exhausted); exhausted. -/
def run (A : Abs) (rc : RouteCfg) (tree : Strategy) : Nat → List String → String → List (List Step × PathEnd)
  | 0, _, _ => []
  | n + 1, failed, d =>
    ([], .sent d) :: (classes rc).flatMap fun e =>
      let failed' := failed ++ [d]
      (if rc.on.contains e.name then
         ([], .exhausted e) :: (cands A (fun x => fit A x && !failed'.contains x) tree).flatMap (run A rc tree n failed')
       else if e.retryable && Decidable.decide (failed'.count d ≤ rc.retries) then
         ([], .exhausted e) :: run A rc tree n failed' d
       else [([], .exhausted e)]).map fun (st, en) => (.failed d e :: st, en)

/-- The capabilities a request may need: every subset, in the order tools, vision, reasoning. -/
def needSets : List (List Capability) :=
  [[], [.tools], [.vision], [.reasoning], [.tools, .vision], [.tools, .reasoning],
   [.vision, .reasoning], [.tools, .vision, .reasoning]]

/-- Every start of a route: needs × the chat's deployment (none, or one of the tree) × (turn
boundary, tool loop, neither). Size, key and classifier are left open: every size (band from 0,
unbounded), every key (`""`), any classifier answer (`none`). -/
def starts (c : Config) (rc : RouteCfg) : List PathStart :=
  needSets.flatMap fun needs =>
  (none :: (leaves (c.tree rc)).eraseDups.map some).flatMap fun cur =>
  [(true, false), (false, true), (false, false)].map fun (tb, tl) =>
    ⟨needs, ⟨0, none⟩, "", none, cur, tb, tl⟩

/-- Every path from a start: a kept deployment is attempted first when it has the needed
capabilities; a fresh choice is made when there is none, or when it cannot take the request (it may
be paused); enough attempts for every deployment of the tree to be tried `retries + 1` times. A request may also find
no target. -/
def fromStart (c : Config) (rc : RouteCfg) (s : PathStart) : List Path :=
  let A : Abs := ⟨c, s.needs, s.turnBoundary, s.toolLoop⟩
  let tree := c.tree rc
  let fuel := (leaves tree).eraseDups.length * (rc.retries + 1)
  let keep := s.current.bind fun d => if keeps rc.stick s.turnBoundary then some d else none
  let rest := match keep with
    | some d => (if fit A d then run A rc tree fuel [] d else []) ++
        ((cands A (fit A) tree).filter (· != d)).flatMap (run A rc tree fuel [])
    | none => (cands A (fit A) tree).flatMap (run A rc tree fuel [])
  (rest ++ [([], .noTarget)]).map fun (st, e) => ⟨s, [], st, e⟩

/-- The deployments a path tries: each failed one, then the one it is sent to. -/
def tried (p : Path) : List String :=
  p.steps.filterMap (fun (s : Step) => match s with
    | .failed d _ => some d
    | _ => none) ++
  (match p.finish with
   | .sent d => [d]
   | _ => [])

/-- Path `p` breaks the property. -/
def breaks (c : Config) (p : Path) : Property → Bool
  | .priceInAtMost x =>
    match p.finish with
    | .sent d => (match c.modelOf d with
      | some m => Ratio.lt x m.price.input
      | none => false)
    | _ => false
  | .priceOutAtMost x =>
    match p.finish with
    | .sent d => (match c.modelOf d with
      | some m => Ratio.lt x m.price.output
      | none => false)
    | _ => false
  | .needsUses need has =>
    p.start.needs.contains need &&
      (tried p).any (fun d => match c.modelOf d with
        | some m => !m.capabilities.has has
        | none => true)
  | .onlyDeployments ids => (tried p).any (fun d => !ids.contains d)
  | .attemptsAtMost n => Decidable.decide (n < (tried p).length)

end Explain

/-- Every path of a route: every start, in order, and every path from it. -/
def explainPaths (c : Config) (rc : RouteCfg) : List Path :=
  (Explain.starts c rc).flatMap (Explain.fromStart c rc)

/-- A property over every path: whether no path breaks it, and the first path that does. -/
def checkProperty (c : Config) (paths : List Path) (pr : Property) : Check :=
  ⟨pr, (paths.find? (Explain.breaks c · pr)).isNone, paths.find? (Explain.breaks c · pr)⟩

/-- The `explain` command. -/
def explainObs (c : Config) (r : String) (props : List Property) : Obs :=
  match c.check with
  | some e => .invalidConfig e
  | none =>
    match c.route? r with
    | none => .noSuchRoute r
    | some rc =>
      let paths := explainPaths c rc
      .explained paths (props.map (checkProperty c paths))

end Spec
