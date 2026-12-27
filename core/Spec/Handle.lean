import Spec.Billing
/-
The checked handle: what `load` answers for a config and a billing section, and when a handle counts
as one `load` gave. A command through such a handle answers exactly what its plain command answers
with the handle's config and billing section (Spec.lean, `answer`); of what a handle no `load` gave
answers, only `Unestimated` is required (Spec.lean, `spec`). In words: docs/SPEC.md, section "Handle".
-/
namespace Spec

namespace Handle

/-- `p` put into a list sorted by ascending key, every key once: a row of the same key already there
stays (so folding a list from its start keeps each key's first row). -/
def insertRow {α : Type} (p : String × α) : List (String × α) → List (String × α)
  | [] => [p]
  | q :: qs =>
    if p.1 < q.1 then p :: q :: qs
    else if p.1 = q.1 then q :: qs
    else q :: insertRow p qs

/-- The table of rows given with their keys: ascending key, each key's first row. -/
def tableOf {α : Type} (rows : List (String × α)) : Table α :=
  ⟨(rows.foldl (fun acc p => insertRow p acc) []).toArray⟩

/-- The table of a document's entries by a key of each. -/
def by_ {α : Type} (key : α → String) (xs : List α) : Table α := tableOf (xs.map fun x => (key x, x))

/-- The handle of a config and a billing section (none: the tenant has none): both as given, the
basis, and every table (the billing tables empty with no billing section). -/
def make (c : Config) (b : Option Billing) : Handle :=
  { config := c
    billing := b
    basis := c.basis
    providers := by_ (·.name) c.providers
    models := by_ (·.name) c.models
    deployments := by_ DeploymentCfg.id c.deployments
    modelDeployments := tableOf (c.models.map fun m => (m.name, c.deployments.filter (·.model == m.name)))
    routes := by_ (·.name) c.basis.routes
    keys := by_ (·.name) c.keys
    plans := by_ (·.name) ((b.map (·.plans)).getD [])
    accounts := by_ (·.id) ((b.map (·.accounts)).getD [])
    users := by_ (·.id) ((b.map (·.users)).getD [])
    userKeys := by_ (·.key) ((b.map (·.keys)).getD [])
    costs := by_ (·.model) ((b.map (·.costs)).getD [])
    modelPrices := tableOf (((b.map (·.prices.models)).getD []).map fun p => (p.name, p.price))
    routePrices := tableOf (((b.map (·.prices.routes)).getD []).map fun p => (p.name, p.price)) }

/-- The `load` command: the config checked as every command checks it (in the basis), then the
billing section when there is one, as `admit` and `charge` check it; the first error, else the
handle. -/
def loadObs (c : Config) (b : Option Billing) : Obs :=
  match c.basis.check with
  | some e => .invalidConfig e
  | none =>
    match b with
    | none => .loaded (make c none)
    | some bs =>
      match Billing.check c.basis bs with
      | some e => .invalidBilling e
      | none => .loaded (make c (some bs))

/-- A handle `load` gave: loading its config and billing section answers exactly it. -/
def Made (h : Handle) : Prop := loadObs h.config h.billing = .loaded h

end Handle

/-- A route query asked through a handle, with the handle's config. -/
def RouteAsk.query (q : RouteAsk) (c : Config) : RouteQuery :=
  ⟨c, q.secret, q.key, q.request, q.attempts, q.health, q.meter, q.now, q.random, q.classifier⟩

/-- A billing query asked through a handle, with the handle's billing section. -/
def BillingAsk.query (q : BillingAsk) (b : Billing) : BillingQuery :=
  ⟨b, q.user, q.counters, q.balance, q.requests, q.tokens⟩

/-- The handle an input is asked through, if any. -/
def Input.handle? : Input → Option Handle
  | .routeH h _ | .admitH h _ _ | .chargeH h _ | .ledgerStepH h _ _ _ | .usageViewH h _ _ _ _
  | .chatRoutedH h _ _ | .replyRoutedH h _ _ _ _ _ | .usageH h _ _ | .explainH h _ _ => some h
  | _ => none

end Spec
