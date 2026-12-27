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

/-
Impl.Mirror.Usage: the definitions of Spec.Usage that reach a recursion whose depth grows with the
input, written again on loops. Each `f` is here as `fR`, which calls the R versions (the loops
themselves are in Impl/Prim and Impl/PrimI), and `fR_eq : @fR = @f` proves the two equal. Maintained
by hand: a change of `f` needs the same change here, and the proof fails until it is made.
-/

namespace Spec

namespace Usage

def embeddingsTokensR (b : Json) : Option Nat :=
  if b.getStr "object" = some "list" ∧ (b.getArrR "data").isSome then
    (b.path ["usage", "prompt_tokens"]).bind Json.nat?
  else Option.none

theorem embeddingsTokensR_eq : @_root_.Spec.Usage.embeddingsTokensR = @_root_.Spec.Usage.embeddingsTokens := by
  first
  | (delta _root_.Spec.Usage.embeddingsTokensR; (try simp only [Spec.Json.getArrR_eq]); (try rfl); done)
  | (delta _root_.Spec.Usage.embeddingsTokensR _root_.Spec.Usage.embeddingsTokens; (try simp only [Spec.Json.getArrR_eq]); (try rfl); done)
  | (delta _root_.Spec.Usage.embeddingsTokensR _root_.Spec.Usage.embeddingsTokensR._f _root_.Spec.Usage.embeddingsTokens _root_.Spec.Usage.embeddingsTokens._f; (try simp only [Spec.Json.getArrR_eq]); (try rfl); done)
  | (delta _root_.Spec.Usage.embeddingsTokensR _root_.Spec.Usage.embeddingsTokensR._unary _root_.Spec.Usage.embeddingsTokens _root_.Spec.Usage.embeddingsTokens._unary; (try simp only [Spec.Json.getArrR_eq]); (try rfl); done)

def embeddingsCountR (b : Json) : Option (Option Nat) :=
  if b.getStr "object" = some "list" ∧ (b.getArrR "data").isSome then count? b ["usage", "prompt_tokens"]
  else Option.none

theorem embeddingsCountR_eq : @_root_.Spec.Usage.embeddingsCountR = @_root_.Spec.Usage.embeddingsCount := by
  first
  | (delta _root_.Spec.Usage.embeddingsCountR; (try simp only [Spec.Json.getArrR_eq]); (try rfl); done)
  | (delta _root_.Spec.Usage.embeddingsCountR _root_.Spec.Usage.embeddingsCount; (try simp only [Spec.Json.getArrR_eq]); (try rfl); done)
  | (delta _root_.Spec.Usage.embeddingsCountR _root_.Spec.Usage.embeddingsCountR._f _root_.Spec.Usage.embeddingsCount _root_.Spec.Usage.embeddingsCount._f; (try simp only [Spec.Json.getArrR_eq]); (try rfl); done)
  | (delta _root_.Spec.Usage.embeddingsCountR _root_.Spec.Usage.embeddingsCountR._unary _root_.Spec.Usage.embeddingsCount _root_.Spec.Usage.embeddingsCount._unary; (try simp only [Spec.Json.getArrR_eq]); (try rfl); done)

def ofBodyR (m : Module) (b : Json) : Except UsageError UsageRecord :=
  match embeddingsCountR b with
  | some (some k) => .ok ⟨k, 0, 0, 0, 0⟩
  | some Option.none => .error (.invalid "usage.prompt_tokens")
  | Option.none =>
    match fields m b with
    | .error .notReported => .error .notReported
    | r =>
      match invalid? b (counts m b) with
      | some f => .error (.invalid f)
      | Option.none => r

theorem ofBodyR_eq : @_root_.Spec.Usage.ofBodyR = @_root_.Spec.Usage.ofBody := by
  first
  | (delta _root_.Spec.Usage.ofBodyR; (try simp only [Spec.Usage.embeddingsCountR_eq]); (try rfl); done)
  | (delta _root_.Spec.Usage.ofBodyR _root_.Spec.Usage.ofBody; (try simp only [Spec.Usage.embeddingsCountR_eq]); (try rfl); done)
  | (delta _root_.Spec.Usage.ofBodyR _root_.Spec.Usage.ofBodyR._f _root_.Spec.Usage.ofBody _root_.Spec.Usage.ofBody._f; (try simp only [Spec.Usage.embeddingsCountR_eq]); (try rfl); done)
  | (delta _root_.Spec.Usage.ofBodyR _root_.Spec.Usage.ofBodyR._unary _root_.Spec.Usage.ofBody _root_.Spec.Usage.ofBody._unary; (try simp only [Spec.Usage.embeddingsCountR_eq]); (try rfl); done)

def ofResponseR (m : Module) : NativeResponse → Except UsageError UsageRecord
  | .body b => ofBodyR m b
  | .stream s =>
    match (wireR m).events m (joined s) with
    | .error (.native _ _) => .error .noAnswer
    | .error _ => .error .notReported
    | .ok evs =>
      match (wireR m).assemble m evs with
      | .error (.native _ _) => .error .noAnswer
      | .error _ => .error .notReported
      | .ok b => ofBodyR m b
  | .failed _ | .transport _ => .error .noAnswer

theorem ofResponseR_eq : @_root_.Spec.Usage.ofResponseR = @_root_.Spec.Usage.ofResponse := by
  first
  | (delta _root_.Spec.Usage.ofResponseR; (try simp only [Spec.Usage.ofBodyR_eq, Spec.wireR_eq]); (try rfl); done)
  | (delta _root_.Spec.Usage.ofResponseR _root_.Spec.Usage.ofResponse; (try simp only [Spec.Usage.ofBodyR_eq, Spec.wireR_eq]); (try rfl); done)
  | (delta _root_.Spec.Usage.ofResponseR _root_.Spec.Usage.ofResponseR._f _root_.Spec.Usage.ofResponse _root_.Spec.Usage.ofResponse._f; (try simp only [Spec.Usage.ofBodyR_eq, Spec.wireR_eq]); (try rfl); done)
  | (delta _root_.Spec.Usage.ofResponseR _root_.Spec.Usage.ofResponseR._unary _root_.Spec.Usage.ofResponse _root_.Spec.Usage.ofResponse._unary; (try simp only [Spec.Usage.ofBodyR_eq, Spec.wireR_eq]); (try rfl); done)

end Usage

def usageObsR (c : Config) (d : String) (r : NativeResponse) : Obs :=
  match c.checkR with
  | some e => .invalidConfig e
  | none =>
    match c.info d with
    | none => .usageError (.unknownDeployment d)
    | some (_, p, m) =>
      match Usage.ofResponseR p.module r with
      | .error e => .usageError e
      | .ok u => let (cost, t) := m.price.cost u; .usage u cost t

theorem usageObsR_eq : @_root_.Spec.usageObsR = @_root_.Spec.usageObs := by
  first
  | (delta _root_.Spec.usageObsR; (try simp only [Spec.Config.checkR_eq, Spec.Usage.ofResponseR_eq]); (try rfl); done)
  | (delta _root_.Spec.usageObsR _root_.Spec.usageObs; (try simp only [Spec.Config.checkR_eq, Spec.Usage.ofResponseR_eq]); (try rfl); done)
  | (delta _root_.Spec.usageObsR _root_.Spec.usageObsR._f _root_.Spec.usageObs _root_.Spec.usageObs._f; (try simp only [Spec.Config.checkR_eq, Spec.Usage.ofResponseR_eq]); (try rfl); done)
  | (delta _root_.Spec.usageObsR _root_.Spec.usageObsR._unary _root_.Spec.usageObs _root_.Spec.usageObs._unary; (try simp only [Spec.Config.checkR_eq, Spec.Usage.ofResponseR_eq]); (try rfl); done)

end Spec
