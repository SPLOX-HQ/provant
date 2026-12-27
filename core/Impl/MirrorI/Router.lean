import Impl.Core
import Impl.Prim.Types
import Impl.Prim.Json
import Impl.Mirror.JsonB
import Impl.Prim.Sha256
import Impl.Mirror.Sha256B
import Impl.Prim.Seal
import Impl.Mirror.SealB
import Impl.Mirror.Errors
import Impl.Prim.Errors
import Impl.Mirror.ErrorsB
import Impl.Mirror.Wire
import Impl.Prim.Wire
import Impl.Mirror.WireB
import Impl.Mirror.Anthropic
import Impl.Prim.Anthropic
import Impl.Mirror.AnthropicB
import Impl.Mirror.Gemini
import Impl.Prim.Gemini
import Impl.Mirror.GeminiB
import Impl.Mirror.Responses
import Impl.Prim.Responses
import Impl.Mirror.ResponsesB
import Impl.Mirror.Converse
import Impl.Mirror.Interactions
import Impl.Prim.Interactions
import Impl.Mirror.InteractionsB
import Impl.Mirror.Chat
import Impl.Prim.Chat
import Impl.Mirror.ChatB
import Impl.Mirror.Cohere
import Impl.Prim.Cohere
import Impl.Mirror.CohereB
import Impl.Mirror.Ollama
import Impl.Prim.Ollama
import Impl.Mirror.OllamaB
import Impl.Mirror.Gateway
import Impl.Mirror.Client
import Impl.Prim.Client
import Impl.Mirror.ClientB
import Impl.Prim.Routed
import Impl.Mirror.RoutedB
import Impl.Mirror.Config
import Impl.Prim.Config
import Impl.Mirror.ConfigB
import Impl.Mirror.Router
import Impl.Mirror.Usage
import Impl.Mirror.Explain
import Impl.Mirror.StreamCore
import Impl.Prim.StreamCore
import Impl.Mirror.StreamCoreB
import Impl.Mirror.StreamEvents
import Impl.Prim.StreamEvents
import Impl.Mirror.StreamEventsB
import Impl.Mirror.Stream
import Impl.Prim.Stream
import Impl.Mirror.StreamB
import Impl.Mirror.Billing
import Impl.Prim.Billing
import Impl.Mirror.BillingB
import Impl.Prim.Ledger
import Impl.Mirror.LedgerB
import Impl.Prim.Handle
import Impl.Mirror.HandleB
import Impl.Prim.Report
import Impl.Mirror.ReportB
import Impl.Mirror.ReportMerge
import Impl.Mirror.Embeddings
import Impl.Mirror.ResponsesApi
import Impl.Mirror.ResponsesStream
import Impl.Prim.ResponsesStream
import Impl.Mirror.ResponsesStreamB
import Impl.Mirror.Answer
import Impl.Mirror.Top
import Impl.Prim.Lenient
import Impl.MirrorI.Sha256

/-
Impl.MirrorI.Router: the definitions of Impl.Router that reach a recursion whose depth grows with
the input, written again on loops. Each `f` is here as `fR`, which calls the R versions (the loops
themselves are in Impl/Prim and Impl/PrimI), and `fR_eq : @fR = @f` proves the two equal. Maintained
by hand: a change of `f` needs the same change here, and the proof fails until it is made.
-/

namespace Impl.CheckFast

open Spec

def routeOkR (c : Config) (x : Idx) (r : RouteCfg) : Bool :=
  r.on.all (classNames.contains ·) && stOk x r.strategy && !Check.cyclicR c r.name

theorem routeOkR_eq : @_root_.Impl.CheckFast.routeOkR = @_root_.Impl.CheckFast.routeOk := by
  first
  | (delta _root_.Impl.CheckFast.routeOkR; (try simp only [Spec.Check.cyclicR_eq]); (try rfl); done)
  | (delta _root_.Impl.CheckFast.routeOkR _root_.Impl.CheckFast.routeOk; (try simp only [Spec.Check.cyclicR_eq]); (try rfl); done)
  | (delta _root_.Impl.CheckFast.routeOkR _root_.Impl.CheckFast.routeOkR._f _root_.Impl.CheckFast.routeOk _root_.Impl.CheckFast.routeOk._f; (try simp only [Spec.Check.cyclicR_eq]); (try rfl); done)
  | (delta _root_.Impl.CheckFast.routeOkR _root_.Impl.CheckFast.routeOkR._unary _root_.Impl.CheckFast.routeOk _root_.Impl.CheckFast.routeOk._unary; (try simp only [Spec.Check.cyclicR_eq]); (try rfl); done)

def okR (c : Config) : Bool :=
  let x := idx c.plain
  c.version == 1 && nodup (c.providers.map (·.name)) && nodup (c.models.map (·.name))
    && c.models.all (fun m => (Check.modelR m).isNone)
    && nodup (c.deployments.map (·.id)) && c.deployments.all (depOk x)
    && nodup (c.routes.map (·.name)) && c.routes.all (routeOkR c.plain x)
    && nodup (c.keys.map (·.name)) && c.keys.all (keyOk x)

theorem okR_eq : @_root_.Impl.CheckFast.okR = @_root_.Impl.CheckFast.ok := by
  first
  | (delta _root_.Impl.CheckFast.okR; (try simp only [Impl.CheckFast.routeOkR_eq, Spec.Check.modelR_eq]); (try rfl); done)
  | (delta _root_.Impl.CheckFast.okR _root_.Impl.CheckFast.ok; (try simp only [Impl.CheckFast.routeOkR_eq, Spec.Check.modelR_eq]); (try rfl); done)
  | (delta _root_.Impl.CheckFast.okR _root_.Impl.CheckFast.okR._f _root_.Impl.CheckFast.ok _root_.Impl.CheckFast.ok._f; (try simp only [Impl.CheckFast.routeOkR_eq, Spec.Check.modelR_eq]); (try rfl); done)
  | (delta _root_.Impl.CheckFast.okR _root_.Impl.CheckFast.okR._unary _root_.Impl.CheckFast.ok _root_.Impl.CheckFast.ok._unary; (try simp only [Impl.CheckFast.routeOkR_eq, Spec.Check.modelR_eq]); (try rfl); done)

end Impl.CheckFast

namespace Impl

def checkFastR (c : Spec.Config) : Option Spec.ConfigError :=
  if CheckFast.okR c then none else c.checkR

theorem checkFastR_eq : @_root_.Impl.checkFastR = @_root_.Impl.checkFast := by
  first
  | (delta _root_.Impl.checkFastR; (try simp only [Impl.CheckFast.okR_eq, Spec.Config.checkR_eq]); (try rfl); done)
  | (delta _root_.Impl.checkFastR _root_.Impl.checkFast; (try simp only [Impl.CheckFast.okR_eq, Spec.Config.checkR_eq]); (try rfl); done)
  | (delta _root_.Impl.checkFastR _root_.Impl.checkFastR._f _root_.Impl.checkFast _root_.Impl.checkFast._f; (try simp only [Impl.CheckFast.okR_eq, Spec.Config.checkR_eq]); (try rfl); done)
  | (delta _root_.Impl.checkFastR _root_.Impl.checkFastR._unary _root_.Impl.checkFast _root_.Impl.checkFast._unary; (try simp only [Impl.CheckFast.okR_eq, Spec.Config.checkR_eq]); (try rfl); done)

end Impl

namespace Impl

open Spec

def hmacFastR (key msg : List Nat) : List Nat :=
  let k := if key.length > 64 then Impl.Sha256.digestR key else key
  let k := k ++ List.replicate (64 - k.length) 0
  Impl.Sha256.digestR (k.map (· ^^^ 0x5c) ++ Impl.Sha256.digestR (k.map (· ^^^ 0x36) ++ msg))

theorem hmacFastR_eq : @_root_.Impl.hmacFastR = @_root_.Impl.hmacFast := by
  first
  | (delta _root_.Impl.hmacFastR; (try simp only [Impl.Sha256.digestR_eq]); (try rfl); done)
  | (delta _root_.Impl.hmacFastR _root_.Impl.hmacFast; (try simp only [Impl.Sha256.digestR_eq]); (try rfl); done)
  | (delta _root_.Impl.hmacFastR _root_.Impl.hmacFastR._f _root_.Impl.hmacFast _root_.Impl.hmacFast._f; (try simp only [Impl.Sha256.digestR_eq]); (try rfl); done)
  | (delta _root_.Impl.hmacFastR _root_.Impl.hmacFastR._unary _root_.Impl.hmacFast _root_.Impl.hmacFast._unary; (try simp only [Impl.Sha256.digestR_eq]); (try rfl); done)

def signFastR (secret : String) (s : RouteState) : String :=
  s.text ++ "." ++ Spec.Sha256.hex (hmacFastR (utf8Bytes secret) (utf8Bytes s.text))

theorem signFastR_eq : @_root_.Impl.signFastR = @_root_.Impl.signFast := by
  first
  | (delta _root_.Impl.signFastR; (try simp only [Impl.hmacFastR_eq]); (try rfl); done)
  | (delta _root_.Impl.signFastR _root_.Impl.signFast; (try simp only [Impl.hmacFastR_eq]); (try rfl); done)
  | (delta _root_.Impl.signFastR _root_.Impl.signFastR._f _root_.Impl.signFast _root_.Impl.signFast._f; (try simp only [Impl.hmacFastR_eq]); (try rfl); done)
  | (delta _root_.Impl.signFastR _root_.Impl.signFastR._unary _root_.Impl.signFast _root_.Impl.signFast._unary; (try simp only [Impl.hmacFastR_eq]); (try rfl); done)

def readStateFR (secret : String) (x : String) : Option RouteState :=
  match StateText.parse x with
  | some s => if signFastR secret s = x then some s else none
  | none => none

theorem readStateFR_eq : @_root_.Impl.readStateFR = @_root_.Impl.readStateF := by
  first
  | (delta _root_.Impl.readStateFR; (try simp only [Impl.signFastR_eq]); (try rfl); done)
  | (delta _root_.Impl.readStateFR _root_.Impl.readStateF; (try simp only [Impl.signFastR_eq]); (try rfl); done)
  | (delta _root_.Impl.readStateFR _root_.Impl.readStateFR._f _root_.Impl.readStateF _root_.Impl.readStateF._f; (try simp only [Impl.signFastR_eq]); (try rfl); done)
  | (delta _root_.Impl.readStateFR _root_.Impl.readStateFR._unary _root_.Impl.readStateF _root_.Impl.readStateF._unary; (try simp only [Impl.signFastR_eq]); (try rfl); done)

def stateForFR (q : RouteQuery) (rc : RouteCfg) (d : String) (feat : Json → Features) : String :=
  signFastR q.secret ⟨rc.name, d, (feat q.request).toolLoop⟩

theorem stateForFR_eq : @_root_.Impl.stateForFR = @_root_.Impl.stateForF := by
  first
  | (delta _root_.Impl.stateForFR; (try simp only [Impl.signFastR_eq]); (try rfl); done)
  | (delta _root_.Impl.stateForFR _root_.Impl.stateForF; (try simp only [Impl.signFastR_eq]); (try rfl); done)
  | (delta _root_.Impl.stateForFR _root_.Impl.stateForFR._f _root_.Impl.stateForF _root_.Impl.stateForF._f; (try simp only [Impl.signFastR_eq]); (try rfl); done)
  | (delta _root_.Impl.stateForFR _root_.Impl.stateForFR._unary _root_.Impl.stateForF _root_.Impl.stateForF._unary; (try simp only [Impl.signFastR_eq]); (try rfl); done)

def toTargetFR (q : RouteQuery) (rc : RouteCfg) (mk : Target → String → Decision) (d : String)
    (feat : Json → Features) : Decision :=
  match q.config.target? d with
  | some t => mk t (stateForFR q rc d feat)
  | none => Decision.refuseR (.noTarget [⟨d, .notInOrder⟩])

theorem toTargetFR_eq : @_root_.Impl.toTargetFR = @_root_.Impl.toTargetF := by
  first
  | (delta _root_.Impl.toTargetFR; (try simp only [Impl.stateForFR_eq, Spec.Decision.refuseR_eq]); (try rfl); done)
  | (delta _root_.Impl.toTargetFR _root_.Impl.toTargetF; (try simp only [Impl.stateForFR_eq, Spec.Decision.refuseR_eq]); (try rfl); done)
  | (delta _root_.Impl.toTargetFR _root_.Impl.toTargetFR._f _root_.Impl.toTargetF _root_.Impl.toTargetF._f; (try simp only [Impl.stateForFR_eq, Spec.Decision.refuseR_eq]); (try rfl); done)
  | (delta _root_.Impl.toTargetFR _root_.Impl.toTargetFR._unary _root_.Impl.toTargetF _root_.Impl.toTargetF._unary; (try simp only [Impl.stateForFR_eq, Spec.Decision.refuseR_eq]); (try rfl); done)

def keptFR (q : RouteQuery) (rc : RouteCfg) (feat : Json → Features) : Option String :=
  let ls := (leaves (q.config.tree rc)).eraseDups
  (((carriedStateR q.request).bind (readStateFR q.secret)).filter
    fun s => s.route == rc.name && ls.contains s.current).bind fun s =>
      if keeps rc.stick (feat q.request).turnBoundary then some s.current else none

theorem keptFR_eq : @_root_.Impl.keptFR = @_root_.Impl.keptF := by
  first
  | (delta _root_.Impl.keptFR; (try simp only [Impl.readStateFR_eq, Spec.carriedStateR_eq]); (try rfl); done)
  | (delta _root_.Impl.keptFR _root_.Impl.keptF; (try simp only [Impl.readStateFR_eq, Spec.carriedStateR_eq]); (try rfl); done)
  | (delta _root_.Impl.keptFR _root_.Impl.keptFR._f _root_.Impl.keptF _root_.Impl.keptF._f; (try simp only [Impl.readStateFR_eq, Spec.carriedStateR_eq]); (try rfl); done)
  | (delta _root_.Impl.keptFR _root_.Impl.keptFR._unary _root_.Impl.keptF _root_.Impl.keptF._unary; (try simp only [Impl.readStateFR_eq, Spec.carriedStateR_eq]); (try rfl); done)

def decideRouteFR (B : Scope → String → BudgetTest → Bool) (q : RouteQuery) (k : KeyCfg) (rc : RouteCfg) (ov : Overrides)
    (feat : Json → Features) : Decision :=
  let K := q.knowBR B k ov feat
  let tree := q.config.tree rc
  let ls := (leaves tree).eraseDups
  match q.attempts.getLast? with
  | none =>
    match (keptFR q rc feat).filter fun d => (K.reason d).isNone with
    | some d => toTargetFR q rc .send d feat
    | none =>
      match K.fresh (K.admits q.failed) q.u tree with
      | some d => toTargetFR q rc .send d feat
      | none => .refuse (.noTarget (ls.filterMap fun d => (K.reason d).map (⟨d, ·⟩)))
  | some a =>
    if rc.on.contains a.error.cls.name then
      if !ov.allowFallbacks then .refuse (.exhausted q.attempts.length a.error)
      else match K.fresh (K.admits q.failed) q.u tree with
        | some d => toTargetFR q rc (.next a.deployment) d feat
        | none => .refuse (.exhausted q.attempts.length a.error)
    else if a.error.retryable && (q.failed.count a.deployment ≤ rc.retries)
        && ls.contains a.deployment && (K.reason a.deployment).isNone then toTargetFR q rc .retry a.deployment feat
    else .refuse (.exhausted q.attempts.length a.error)

theorem decideRouteFR_eq : @_root_.Impl.decideRouteFR = @_root_.Impl.decideRouteF := by
  first
  | (delta _root_.Impl.decideRouteFR; (try simp only [Impl.keptFR_eq, Impl.toTargetFR_eq, Spec.Decision.refuseR_eq, Spec.RouteQuery.knowBR_eq, Spec.featuresR_eq]); (try rfl); done)
  | (delta _root_.Impl.decideRouteFR _root_.Impl.decideRouteF; (try simp only [Impl.keptFR_eq, Impl.toTargetFR_eq, Spec.Decision.refuseR_eq, Spec.RouteQuery.knowBR_eq, Spec.featuresR_eq]); (try rfl); done)
  | (delta _root_.Impl.decideRouteFR _root_.Impl.decideRouteFR._f _root_.Impl.decideRouteF _root_.Impl.decideRouteF._f; (try simp only [Impl.keptFR_eq, Impl.toTargetFR_eq, Spec.Decision.refuseR_eq, Spec.RouteQuery.knowBR_eq, Spec.featuresR_eq]); (try rfl); done)
  | (delta _root_.Impl.decideRouteFR _root_.Impl.decideRouteFR._unary _root_.Impl.decideRouteF _root_.Impl.decideRouteF._unary; (try simp only [Impl.keptFR_eq, Impl.toTargetFR_eq, Spec.Decision.refuseR_eq, Spec.RouteQuery.knowBR_eq, Spec.featuresR_eq]); (try rfl); done)

end Impl

namespace Impl.DecideFast

open Spec

def toTargetR (x : Look) (q : RouteQuery) (rc : RouteCfg) (mk : Target → String → Decision) (d : String)
    (feat : Json → Features) : Decision :=
  match target x d with
  | some t => mk t (stateForFR q rc d feat)
  | none => Decision.refuseR (.noTarget [⟨d, .notInOrder⟩])

theorem toTargetR_eq : @_root_.Impl.DecideFast.toTargetR = @_root_.Impl.DecideFast.toTarget := by
  first
  | (delta _root_.Impl.DecideFast.toTargetR; (try simp only [Impl.stateForFR_eq, Spec.Decision.refuseR_eq]); (try rfl); done)
  | (delta _root_.Impl.DecideFast.toTargetR _root_.Impl.DecideFast.toTarget; (try simp only [Impl.stateForFR_eq, Spec.Decision.refuseR_eq]); (try rfl); done)
  | (delta _root_.Impl.DecideFast.toTargetR _root_.Impl.DecideFast.toTargetR._f _root_.Impl.DecideFast.toTarget _root_.Impl.DecideFast.toTarget._f; (try simp only [Impl.stateForFR_eq, Spec.Decision.refuseR_eq]); (try rfl); done)
  | (delta _root_.Impl.DecideFast.toTargetR _root_.Impl.DecideFast.toTargetR._unary _root_.Impl.DecideFast.toTarget _root_.Impl.DecideFast.toTarget._unary; (try simp only [Impl.stateForFR_eq, Spec.Decision.refuseR_eq]); (try rfl); done)

end Impl.DecideFast

namespace Impl

open Spec

def decideFastR (B : Scope → String → BudgetTest → Bool) (q : RouteQuery) (k : KeyCfg) (rc : RouteCfg) (ov : Overrides)
    (feat : Json → Features) : Decision :=
  let K := q.knowBR B k ov feat
  let x := DecideFast.look q.config q.health
  let tree := q.config.tree rc
  let ls := (leaves tree).eraseDups
  let adm := DecideFast.admits x K (Std.HashSet.ofList q.failed)
  let ok := DecideFast.cached (DecideFast.okMap adm ls) adm
  match q.attempts.getLast? with
  | none =>
    match (keptFR q rc feat).filter fun d => (DecideFast.reason x K d).isNone with
    | some d => DecideFast.toTargetR x q rc .send d feat
    | none =>
      match K.fresh ok q.u tree with
      | some d => DecideFast.toTargetR x q rc .send d feat
      | none => .refuse (.noTarget (ls.filterMap fun d => (DecideFast.reason x K d).map (⟨d, ·⟩)))
  | some a =>
    if rc.on.contains a.error.cls.name then
      if !ov.allowFallbacks then .refuse (.exhausted q.attempts.length a.error)
      else match K.fresh ok q.u tree with
        | some d => DecideFast.toTargetR x q rc (.next a.deployment) d feat
        | none => .refuse (.exhausted q.attempts.length a.error)
    else if a.error.retryable && (q.failed.count a.deployment ≤ rc.retries)
        && ls.contains a.deployment && (DecideFast.reason x K a.deployment).isNone then
      DecideFast.toTargetR x q rc .retry a.deployment feat
    else .refuse (.exhausted q.attempts.length a.error)

theorem decideFastR_eq : @_root_.Impl.decideFastR = @_root_.Impl.decideFast := by
  first
  | (delta _root_.Impl.decideFastR; (try simp only [Impl.DecideFast.toTargetR_eq, Impl.keptFR_eq, Spec.Decision.refuseR_eq, Spec.RouteQuery.knowBR_eq, Spec.featuresR_eq]); (try rfl); done)
  | (delta _root_.Impl.decideFastR _root_.Impl.decideFast; (try simp only [Impl.DecideFast.toTargetR_eq, Impl.keptFR_eq, Spec.Decision.refuseR_eq, Spec.RouteQuery.knowBR_eq, Spec.featuresR_eq]); (try rfl); done)
  | (delta _root_.Impl.decideFastR _root_.Impl.decideFastR._f _root_.Impl.decideFast _root_.Impl.decideFast._f; (try simp only [Impl.DecideFast.toTargetR_eq, Impl.keptFR_eq, Spec.Decision.refuseR_eq, Spec.RouteQuery.knowBR_eq, Spec.featuresR_eq]); (try rfl); done)
  | (delta _root_.Impl.decideFastR _root_.Impl.decideFastR._unary _root_.Impl.decideFast _root_.Impl.decideFast._unary; (try simp only [Impl.DecideFast.toTargetR_eq, Impl.keptFR_eq, Spec.Decision.refuseR_eq, Spec.RouteQuery.knowBR_eq, Spec.featuresR_eq]); (try rfl); done)

end Impl

namespace Impl

open Spec

def limitsFR (B : Scope → String → BudgetTest → Bool) (q : RouteQuery) (k : KeyCfg) (rc : RouteCfg) (ov : Overrides)
    (feat : Json → Features) : Decision :=
  if k.rpm.any (· ≤ q.meter.requests) then .refuse (.keyRpmExceeded (k.rpm.getD 0))
  else if k.tpm.any (· ≤ q.meter.tokens) then .refuse (.keyTpmExceeded (k.tpm.getD 0))
  else decideFastR B q k rc ov feat

theorem limitsFR_eq : @_root_.Impl.limitsFR = @_root_.Impl.limitsF := by
  first
  | (delta _root_.Impl.limitsFR; (try simp only [Impl.decideFastR_eq, Spec.Decision.refuseR_eq]); (try rfl); done)
  | (delta _root_.Impl.limitsFR _root_.Impl.limitsF; (try simp only [Impl.decideFastR_eq, Spec.Decision.refuseR_eq]); (try rfl); done)
  | (delta _root_.Impl.limitsFR _root_.Impl.limitsFR._f _root_.Impl.limitsF _root_.Impl.limitsF._f; (try simp only [Impl.decideFastR_eq, Spec.Decision.refuseR_eq]); (try rfl); done)
  | (delta _root_.Impl.limitsFR _root_.Impl.limitsFR._unary _root_.Impl.limitsF _root_.Impl.limitsF._unary; (try simp only [Impl.decideFastR_eq, Spec.Decision.refuseR_eq]); (try rfl); done)

def decideKeyFR (B : Scope → String → BudgetTest → Bool) (q : RouteQuery) (k : KeyCfg) (feat : Json → Features) : Decision :=
  match q.request.getStr "model" with
  | none => .refuse (.invalidRequest "model" "a request that names no route")
  | some r =>
    match q.config.route? r with
    | none => .refuse (.unknownRoute r)
    | some rc =>
      if !k.routes.contains r then .refuse (.routeNotAllowed r) else
      match Overrides.readR q.config.overrides (q.request.field? "provider") with
      | .error e => .refuse e
      | .ok ov =>
        match k.budget with
        | some b => if Ratio.le b.usd q.meter.spent then .refuse (.budgetExceeded q.meter.spent b.usd)
                    else limitsFR B q k rc ov feat
        | none => limitsFR B q k rc ov feat

theorem decideKeyFR_eq : @_root_.Impl.decideKeyFR = @_root_.Impl.decideKeyF := by
  first
  | (delta _root_.Impl.decideKeyFR; (try simp only [Impl.limitsFR_eq, Spec.Decision.refuseR_eq, Spec.Overrides.readR_eq]); (try rfl); done)
  | (delta _root_.Impl.decideKeyFR _root_.Impl.decideKeyF; (try simp only [Impl.limitsFR_eq, Spec.Decision.refuseR_eq, Spec.Overrides.readR_eq]); (try rfl); done)
  | (delta _root_.Impl.decideKeyFR _root_.Impl.decideKeyFR._f _root_.Impl.decideKeyF _root_.Impl.decideKeyF._f; (try simp only [Impl.limitsFR_eq, Spec.Decision.refuseR_eq, Spec.Overrides.readR_eq]); (try rfl); done)
  | (delta _root_.Impl.decideKeyFR _root_.Impl.decideKeyFR._unary _root_.Impl.decideKeyF _root_.Impl.decideKeyF._unary; (try simp only [Impl.limitsFR_eq, Spec.Decision.refuseR_eq, Spec.Overrides.readR_eq]); (try rfl); done)

def decideFR (B : Scope → String → BudgetTest → Bool) (q : RouteQuery) (feat : Json → Features := featuresR) : Decision :=
  match q.config.key? q.key with
  | none => .refuse (.unknownKey q.key)
  | some k =>
    match k.expires with
    | some t => if t ≤ q.now then .refuse (.keyExpired t) else decideKeyFR B q k feat
    | none => decideKeyFR B q k feat

theorem decideFR_eq : @_root_.Impl.decideFR = @_root_.Impl.decideF := by
  first
  | (delta _root_.Impl.decideFR; (try simp only [Impl.decideKeyFR_eq, Spec.Decision.refuseR_eq, Spec.featuresR_eq]); (try rfl); done)
  | (delta _root_.Impl.decideFR _root_.Impl.decideF; (try simp only [Impl.decideKeyFR_eq, Spec.Decision.refuseR_eq, Spec.featuresR_eq]); (try rfl); done)
  | (delta _root_.Impl.decideFR _root_.Impl.decideFR._f _root_.Impl.decideF _root_.Impl.decideF._f; (try simp only [Impl.decideKeyFR_eq, Spec.Decision.refuseR_eq, Spec.featuresR_eq]); (try rfl); done)
  | (delta _root_.Impl.decideFR _root_.Impl.decideFR._unary _root_.Impl.decideF _root_.Impl.decideF._unary; (try simp only [Impl.decideKeyFR_eq, Spec.Decision.refuseR_eq, Spec.featuresR_eq]); (try rfl); done)

def routeObsFR (q : RouteQuery) : Obs :=
  match checkFastR q.config with
  | some e => .invalidConfig e
  | none => .routed (decideFR noBudget q)

theorem routeObsFR_eq : @_root_.Impl.routeObsFR = @_root_.Impl.routeObsF := by
  first
  | (delta _root_.Impl.routeObsFR; (try simp only [Impl.checkFastR_eq, Impl.decideFR_eq, Spec.featuresR_eq]); (try rfl); done)
  | (delta _root_.Impl.routeObsFR _root_.Impl.routeObsF; (try simp only [Impl.checkFastR_eq, Impl.decideFR_eq, Spec.featuresR_eq]); (try rfl); done)
  | (delta _root_.Impl.routeObsFR _root_.Impl.routeObsFR._f _root_.Impl.routeObsF _root_.Impl.routeObsF._f; (try simp only [Impl.checkFastR_eq, Impl.decideFR_eq, Spec.featuresR_eq]); (try rfl); done)
  | (delta _root_.Impl.routeObsFR _root_.Impl.routeObsFR._unary _root_.Impl.routeObsF _root_.Impl.routeObsF._unary; (try simp only [Impl.checkFastR_eq, Impl.decideFR_eq, Spec.featuresR_eq]); (try rfl); done)

def routeR (q : Spec.RouteQuery) : Spec.Obs :=
  routeObsFR { q with config := q.config.basis, random := q.random % 4294967296 }

theorem routeR_eq : @_root_.Impl.routeR = @_root_.Impl.route := by
  first
  | (delta _root_.Impl.routeR; (try simp only [Impl.routeObsFR_eq]); (try rfl); done)
  | (delta _root_.Impl.routeR _root_.Impl.route; (try simp only [Impl.routeObsFR_eq]); (try rfl); done)
  | (delta _root_.Impl.routeR _root_.Impl.routeR._f _root_.Impl.route _root_.Impl.route._f; (try simp only [Impl.routeObsFR_eq]); (try rfl); done)
  | (delta _root_.Impl.routeR _root_.Impl.routeR._unary _root_.Impl.route _root_.Impl.route._unary; (try simp only [Impl.routeObsFR_eq]); (try rfl); done)

end Impl
