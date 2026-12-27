import Spec
import Impl.Router
import Impl.Billing
/-
Embeddings, dialects and meter values, as Spec/Embeddings.lean and Spec/Meter.lean say them: the
config checked with `Impl.checkFast`, the routing decision with `Impl.decideF` under the embeddings
features, admission with `Impl.admit` under them.

Contract: `embeddingsRouted_eq`, `routeEmbeddings_eq`, `admitEmbeddings_eq`, `dialectOf_eq`,
`meterValue_eq`.
-/
namespace Impl
open Spec

/-- The `embeddingsRouted` command (`Spec.Embeddings.routedObs`). -/
def embeddingsRouted (c : Config) (d : String) (j : Json) : Obs :=
  let c := c.basis
  match checkFast c with
  | some e => .invalidConfig e
  | none =>
    match c.info d with
    | none => .unknownDeployment d
    | some (dep, pc, mc) =>
      let p := profileOf dep pc mc
      match Embeddings.read j with
      | .error (rule, param) => .error (gatewayError p .invalidRequest 400 rule (some param) none)
      | .ok r =>
        if !mc.capabilities.embeddings then
          .error (gatewayError p .unsupportedFeature 400 "a model without embeddings" (some "model") none)
        else
          match Embeddings.native pc.module dep.name r with
          | .error (rule, param) => .error (gatewayError p .unsupportedFeature 400 rule (some param) none)
          | .ok (path, body) => .request ⟨path, [], body⟩

theorem embeddingsRouted_eq (c : Config) (d : String) (j : Json) :
    embeddingsRouted c d j = Embeddings.routedObs c d j := by
  simp only [embeddingsRouted, Embeddings.routedObs, checkFast_eq]
  all_goals rfl

/-- The `routeEmbeddings` command (`Spec.Embeddings.routeObs`). -/
def routeEmbeddings (q : RouteQuery) : Obs :=
  let q := { q with config := q.config.basis, random := q.random % 4294967296 }
  match checkFast q.config with
  | some e => .invalidConfig e
  | none => .routed (decideF noBudget q Embeddings.features)

theorem routeEmbeddings_eq (q : RouteQuery) : routeEmbeddings q = Embeddings.routeObs q := by
  simp only [routeEmbeddings, Embeddings.routeObs, checkFast_eq, decideF_eq]
  all_goals rfl

/-- The `admitEmbeddings` command: `admit` under the embeddings features. -/
def admitEmbeddings (q : RouteQuery) (b : BillingQuery) : Obs := admit q b Embeddings.features

theorem admitEmbeddings_eq (q : RouteQuery) (b : BillingQuery) :
    admitEmbeddings q b = Billing.admitObs q b Embeddings.features := admit_eq q b Embeddings.features

/-- The `dialectOf` command (`Spec.Embeddings.dialectObs`). -/
def dialectOf (c : Config) (d : String) : Obs :=
  let c := c.basis
  match checkFast c with
  | some e => .invalidConfig e
  | none =>
    match c.info d with
    | none => .unknownDeployment d
    | some (_, p, _) => .dialect (Embeddings.dialect p.module)

theorem dialectOf_eq (c : Config) (d : String) : dialectOf c d = Embeddings.dialectObs c d := by
  simp only [dialectOf, Embeddings.dialectObs, checkFast_eq]
  all_goals rfl

/-- The `meterValue` command (`Spec.Meter.meterObs`). -/
def meterValue (amount : Ratio) (u : BillingUnit) (carry : Ratio) (r : Rounding) : Obs :=
  Meter.meterObs amount u carry r

theorem meterValue_eq (amount : Ratio) (u : BillingUnit) (carry : Ratio) (r : Rounding) :
    meterValue amount u carry r = Meter.meterObs amount u carry r := rfl

end Impl
