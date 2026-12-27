import Spec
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
import Impl.Mirror.Config
import Impl.Prim.Config
import Impl.Mirror.ConfigB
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
import Impl.Mirror.Usage
import Impl.Prim.Lenient
import Impl.Mirror.Client
import Impl.Prim.Client
import Impl.Mirror.ClientB
import Impl.Mirror.Router
import Impl.Mirror.Billing
import Impl.Prim.Billing
import Impl.Mirror.BillingB
import Impl.Prim.Handle

/-
Impl.Mirror.HandleB: the definitions of Spec.Handle that reach a recursion whose depth grows with
the input, written again on loops. Each `f` is here as `fR`, which calls the R versions (the loops
themselves are in Impl/Prim and Impl/PrimI), and `fR_eq : @fR = @f` proves the two equal. Maintained
by hand: a change of `f` needs the same change here, and the proof fails until it is made.
-/

namespace Spec

namespace Handle

def tableOfR {α : Type} (rows : List (String × α)) : Table α :=
  ⟨(rows.foldl (fun acc p => insertRowR p acc) []).toArray⟩

theorem tableOfR_eq : @_root_.Spec.Handle.tableOfR = @_root_.Spec.Handle.tableOf := by
  first
  | (delta _root_.Spec.Handle.tableOfR; (try simp only [Spec.Handle.insertRowR_eq]); (try rfl); done)
  | (delta _root_.Spec.Handle.tableOfR _root_.Spec.Handle.tableOf; (try simp only [Spec.Handle.insertRowR_eq]); (try rfl); done)
  | (delta _root_.Spec.Handle.tableOfR _root_.Spec.Handle.tableOfR._f _root_.Spec.Handle.tableOf _root_.Spec.Handle.tableOf._f; (try simp only [Spec.Handle.insertRowR_eq]); (try rfl); done)
  | (delta _root_.Spec.Handle.tableOfR _root_.Spec.Handle.tableOfR._unary _root_.Spec.Handle.tableOf _root_.Spec.Handle.tableOf._unary; (try simp only [Spec.Handle.insertRowR_eq]); (try rfl); done)

def by_R {α : Type} (key : α → String) (xs : List α) : Table α := tableOfR (xs.map fun x => (key x, x))

theorem by_R_eq : @_root_.Spec.Handle.by_R = @_root_.Spec.Handle.by_ := by
  first
  | (delta _root_.Spec.Handle.by_R; (try simp only [Spec.Handle.tableOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Handle.by_R _root_.Spec.Handle.by_; (try simp only [Spec.Handle.tableOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Handle.by_R _root_.Spec.Handle.by_R._f _root_.Spec.Handle.by_ _root_.Spec.Handle.by_._f; (try simp only [Spec.Handle.tableOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Handle.by_R _root_.Spec.Handle.by_R._unary _root_.Spec.Handle.by_ _root_.Spec.Handle.by_._unary; (try simp only [Spec.Handle.tableOfR_eq]); (try rfl); done)

def makeR (c : Config) (b : Option Billing) : Handle :=
  { config := c
    billing := b
    basis := c.basis
    providers := by_R (·.name) c.providers
    models := by_R (·.name) c.models
    deployments := by_R DeploymentCfg.id c.deployments
    modelDeployments := tableOfR (c.models.map fun m => (m.name, c.deployments.filter (·.model == m.name)))
    routes := by_R (·.name) c.basis.routes
    keys := by_R (·.name) c.keys
    plans := by_R (·.name) ((b.map (·.plans)).getD [])
    accounts := by_R (·.id) ((b.map (·.accounts)).getD [])
    users := by_R (·.id) ((b.map (·.users)).getD [])
    userKeys := by_R (·.key) ((b.map (·.keys)).getD [])
    costs := by_R (·.model) ((b.map (·.costs)).getD [])
    modelPrices := tableOfR (((b.map (·.prices.models)).getD []).map fun p => (p.name, p.price))
    routePrices := tableOfR (((b.map (·.prices.routes)).getD []).map fun p => (p.name, p.price)) }

theorem makeR_eq : @_root_.Spec.Handle.makeR = @_root_.Spec.Handle.make := by
  first
  | (delta _root_.Spec.Handle.makeR; (try simp only [Spec.Handle.by_R_eq, Spec.Handle.tableOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Handle.makeR _root_.Spec.Handle.make; (try simp only [Spec.Handle.by_R_eq, Spec.Handle.tableOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Handle.makeR _root_.Spec.Handle.makeR._f _root_.Spec.Handle.make _root_.Spec.Handle.make._f; (try simp only [Spec.Handle.by_R_eq, Spec.Handle.tableOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Handle.makeR _root_.Spec.Handle.makeR._unary _root_.Spec.Handle.make _root_.Spec.Handle.make._unary; (try simp only [Spec.Handle.by_R_eq, Spec.Handle.tableOfR_eq]); (try rfl); done)

def loadObsR (c : Config) (b : Option Billing) : Obs :=
  match c.basis.checkR with
  | some e => .invalidConfig e
  | none =>
    match b with
    | none => .loaded (makeR c none)
    | some bs =>
      match Billing.check c.basis bs with
      | some e => .invalidBilling e
      | none => .loaded (makeR c (some bs))

theorem loadObsR_eq : @_root_.Spec.Handle.loadObsR = @_root_.Spec.Handle.loadObs := by
  first
  | (delta _root_.Spec.Handle.loadObsR; (try simp only [Spec.Config.checkR_eq, Spec.Handle.makeR_eq]); (try rfl); done)
  | (delta _root_.Spec.Handle.loadObsR _root_.Spec.Handle.loadObs; (try simp only [Spec.Config.checkR_eq, Spec.Handle.makeR_eq]); (try rfl); done)
  | (delta _root_.Spec.Handle.loadObsR _root_.Spec.Handle.loadObsR._f _root_.Spec.Handle.loadObs _root_.Spec.Handle.loadObs._f; (try simp only [Spec.Config.checkR_eq, Spec.Handle.makeR_eq]); (try rfl); done)
  | (delta _root_.Spec.Handle.loadObsR _root_.Spec.Handle.loadObsR._unary _root_.Spec.Handle.loadObs _root_.Spec.Handle.loadObs._unary; (try simp only [Spec.Config.checkR_eq, Spec.Handle.makeR_eq]); (try rfl); done)

def MadeR (h : Handle) : Prop := loadObsR h.config h.billing = .loaded h

theorem MadeR_eq : @_root_.Spec.Handle.MadeR = @_root_.Spec.Handle.Made := by
  first
  | (delta _root_.Spec.Handle.MadeR; (try simp only [Spec.Handle.loadObsR_eq]); (try rfl); done)
  | (delta _root_.Spec.Handle.MadeR _root_.Spec.Handle.Made; (try simp only [Spec.Handle.loadObsR_eq]); (try rfl); done)
  | (delta _root_.Spec.Handle.MadeR _root_.Spec.Handle.MadeR._f _root_.Spec.Handle.Made _root_.Spec.Handle.Made._f; (try simp only [Spec.Handle.loadObsR_eq]); (try rfl); done)
  | (delta _root_.Spec.Handle.MadeR _root_.Spec.Handle.MadeR._unary _root_.Spec.Handle.Made _root_.Spec.Handle.Made._unary; (try simp only [Spec.Handle.loadObsR_eq]); (try rfl); done)

end Handle

end Spec
