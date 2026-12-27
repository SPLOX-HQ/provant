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
import Impl.MirrorI.Router
import Impl.MirrorI.Billing

/-
Impl.MirrorI.Embeddings: the definitions of Impl.Embeddings that reach a recursion whose depth grows
with the input, written again on loops. Each `f` is here as `fR`, which calls the R versions (the
loops themselves are in Impl/Prim and Impl/PrimI), and `fR_eq : @fR = @f` proves the two equal.
Maintained by hand: a change of `f` needs the same change here, and the proof fails until it is
made.
-/

namespace Impl

open Spec

def embeddingsRoutedR (c : Config) (d : String) (j : Json) : Obs :=
  let c := c.basis
  match checkFastR c with
  | some e => .invalidConfig e
  | none =>
    match c.info d with
    | none => .unknownDeployment d
    | some (dep, pc, mc) =>
      let p := profileOf dep pc mc
      match Embeddings.readR j with
      | .error (rule, param) => .error (gatewayError p .invalidRequest 400 rule (some param) none)
      | .ok r =>
        if !mc.capabilities.embeddings then
          .error (gatewayError p .unsupportedFeature 400 "a model without embeddings" (some "model") none)
        else
          match Embeddings.nativeR pc.module dep.name r with
          | .error (rule, param) => .error (gatewayError p .unsupportedFeature 400 rule (some param) none)
          | .ok (path, body) => .request ⟨path, [], body⟩

theorem embeddingsRoutedR_eq : @_root_.Impl.embeddingsRoutedR = @_root_.Impl.embeddingsRouted := by
  first
  | (delta _root_.Impl.embeddingsRoutedR; (try simp only [Impl.checkFastR_eq, Spec.Embeddings.nativeR_eq, Spec.Embeddings.readR_eq]); (try rfl); done)
  | (delta _root_.Impl.embeddingsRoutedR _root_.Impl.embeddingsRouted; (try simp only [Impl.checkFastR_eq, Spec.Embeddings.nativeR_eq, Spec.Embeddings.readR_eq]); (try rfl); done)
  | (delta _root_.Impl.embeddingsRoutedR _root_.Impl.embeddingsRoutedR._f _root_.Impl.embeddingsRouted _root_.Impl.embeddingsRouted._f; (try simp only [Impl.checkFastR_eq, Spec.Embeddings.nativeR_eq, Spec.Embeddings.readR_eq]); (try rfl); done)
  | (delta _root_.Impl.embeddingsRoutedR _root_.Impl.embeddingsRoutedR._unary _root_.Impl.embeddingsRouted _root_.Impl.embeddingsRouted._unary; (try simp only [Impl.checkFastR_eq, Spec.Embeddings.nativeR_eq, Spec.Embeddings.readR_eq]); (try rfl); done)

def routeEmbeddingsR (q : RouteQuery) : Obs :=
  let q := { q with config := q.config.basis, random := q.random % 4294967296 }
  match checkFastR q.config with
  | some e => .invalidConfig e
  | none => .routed (decideFR noBudget q Embeddings.featuresR)

theorem routeEmbeddingsR_eq : @_root_.Impl.routeEmbeddingsR = @_root_.Impl.routeEmbeddings := by
  first
  | (delta _root_.Impl.routeEmbeddingsR; (try simp only [Impl.checkFastR_eq, Impl.decideFR_eq, Spec.Embeddings.featuresR_eq, Spec.featuresR_eq]); (try rfl); done)
  | (delta _root_.Impl.routeEmbeddingsR _root_.Impl.routeEmbeddings; (try simp only [Impl.checkFastR_eq, Impl.decideFR_eq, Spec.Embeddings.featuresR_eq, Spec.featuresR_eq]); (try rfl); done)
  | (delta _root_.Impl.routeEmbeddingsR _root_.Impl.routeEmbeddingsR._f _root_.Impl.routeEmbeddings _root_.Impl.routeEmbeddings._f; (try simp only [Impl.checkFastR_eq, Impl.decideFR_eq, Spec.Embeddings.featuresR_eq, Spec.featuresR_eq]); (try rfl); done)
  | (delta _root_.Impl.routeEmbeddingsR _root_.Impl.routeEmbeddingsR._unary _root_.Impl.routeEmbeddings _root_.Impl.routeEmbeddings._unary; (try simp only [Impl.checkFastR_eq, Impl.decideFR_eq, Spec.Embeddings.featuresR_eq, Spec.featuresR_eq]); (try rfl); done)

def admitEmbeddingsR (q : RouteQuery) (b : BillingQuery) : Obs := admitR q b Embeddings.featuresR

theorem admitEmbeddingsR_eq : @_root_.Impl.admitEmbeddingsR = @_root_.Impl.admitEmbeddings := by
  first
  | (delta _root_.Impl.admitEmbeddingsR; (try simp only [Impl.admitR_eq, Spec.Embeddings.featuresR_eq, Spec.featuresR_eq]); (try rfl); done)
  | (delta _root_.Impl.admitEmbeddingsR _root_.Impl.admitEmbeddings; (try simp only [Impl.admitR_eq, Spec.Embeddings.featuresR_eq, Spec.featuresR_eq]); (try rfl); done)
  | (delta _root_.Impl.admitEmbeddingsR _root_.Impl.admitEmbeddingsR._f _root_.Impl.admitEmbeddings _root_.Impl.admitEmbeddings._f; (try simp only [Impl.admitR_eq, Spec.Embeddings.featuresR_eq, Spec.featuresR_eq]); (try rfl); done)
  | (delta _root_.Impl.admitEmbeddingsR _root_.Impl.admitEmbeddingsR._unary _root_.Impl.admitEmbeddings _root_.Impl.admitEmbeddings._unary; (try simp only [Impl.admitR_eq, Spec.Embeddings.featuresR_eq, Spec.featuresR_eq]); (try rfl); done)

def dialectOfR (c : Config) (d : String) : Obs :=
  let c := c.basis
  match checkFastR c with
  | some e => .invalidConfig e
  | none =>
    match c.info d with
    | none => .unknownDeployment d
    | some (_, p, _) => .dialect (Embeddings.dialect p.module)

theorem dialectOfR_eq : @_root_.Impl.dialectOfR = @_root_.Impl.dialectOf := by
  first
  | (delta _root_.Impl.dialectOfR; (try simp only [Impl.checkFastR_eq]); (try rfl); done)
  | (delta _root_.Impl.dialectOfR _root_.Impl.dialectOf; (try simp only [Impl.checkFastR_eq]); (try rfl); done)
  | (delta _root_.Impl.dialectOfR _root_.Impl.dialectOfR._f _root_.Impl.dialectOf _root_.Impl.dialectOf._f; (try simp only [Impl.checkFastR_eq]); (try rfl); done)
  | (delta _root_.Impl.dialectOfR _root_.Impl.dialectOfR._unary _root_.Impl.dialectOf _root_.Impl.dialectOf._unary; (try simp only [Impl.checkFastR_eq]); (try rfl); done)

end Impl
