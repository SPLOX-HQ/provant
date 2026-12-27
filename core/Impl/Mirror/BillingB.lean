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
import Impl.Prim.Billing
import Impl.Mirror.Billing

/-
Impl.Mirror.BillingB: the definitions of Spec.Billing that reach a recursion whose depth grows with
the input, written again on loops. Each `f` is here as `fR`, which calls the R versions (the loops
themselves are in Impl/Prim and Impl/PrimI), and `fR_eq : @fR = @f` proves the two equal. Maintained
by hand: a change of `f` needs the same change here, and the proof fails until it is made.
-/

namespace Spec

namespace Billing

def meteredR (m : Module) (r : NativeResponse) : Except UsageError Metered :=
  match Usage.ofResponseR m r, answerBodyR m r with
  | .error e, _ => .error e
  | .ok u, .ok b => .ok ⟨u, imagesR m b, Ratio.zero, toolCallsR m b⟩
  | .ok u, .error _ => .ok ⟨u, 0, Ratio.zero, []⟩

theorem meteredR_eq : @_root_.Spec.Billing.meteredR = @_root_.Spec.Billing.metered := by
  first
  | (delta _root_.Spec.Billing.meteredR; (try simp only [Spec.Billing.answerBodyR_eq, Spec.Billing.imagesR_eq, Spec.Billing.toolCallsR_eq, Spec.Usage.ofResponseR_eq]); (try rfl); done)
  | (delta _root_.Spec.Billing.meteredR _root_.Spec.Billing.metered; (try simp only [Spec.Billing.answerBodyR_eq, Spec.Billing.imagesR_eq, Spec.Billing.toolCallsR_eq, Spec.Usage.ofResponseR_eq]); (try rfl); done)
  | (delta _root_.Spec.Billing.meteredR _root_.Spec.Billing.meteredR._f _root_.Spec.Billing.metered _root_.Spec.Billing.metered._f; (try simp only [Spec.Billing.answerBodyR_eq, Spec.Billing.imagesR_eq, Spec.Billing.toolCallsR_eq, Spec.Usage.ofResponseR_eq]); (try rfl); done)
  | (delta _root_.Spec.Billing.meteredR _root_.Spec.Billing.meteredR._unary _root_.Spec.Billing.metered _root_.Spec.Billing.metered._unary; (try simp only [Spec.Billing.answerBodyR_eq, Spec.Billing.imagesR_eq, Spec.Billing.toolCallsR_eq, Spec.Usage.ofResponseR_eq]); (try rfl); done)

def chargeObsR (c : Config) (b : Billing) (q : ChargeQuery) : Obs :=
  let c := c.basis
  match c.checkR with
  | some e => .invalidConfig e
  | none =>
    match check c b with
    | some e => .invalidBilling e
    | none => chargeCheckedR c b q

theorem chargeObsR_eq : @_root_.Spec.Billing.chargeObsR = @_root_.Spec.Billing.chargeObs := by
  first
  | (delta _root_.Spec.Billing.chargeObsR; (try simp only [Spec.Billing.chargeCheckedR_eq, Spec.Config.checkR_eq]); (try rfl); done)
  | (delta _root_.Spec.Billing.chargeObsR _root_.Spec.Billing.chargeObs; (try simp only [Spec.Billing.chargeCheckedR_eq, Spec.Config.checkR_eq]); (try rfl); done)
  | (delta _root_.Spec.Billing.chargeObsR _root_.Spec.Billing.chargeObsR._f _root_.Spec.Billing.chargeObs _root_.Spec.Billing.chargeObs._f; (try simp only [Spec.Billing.chargeCheckedR_eq, Spec.Config.checkR_eq]); (try rfl); done)
  | (delta _root_.Spec.Billing.chargeObsR _root_.Spec.Billing.chargeObsR._unary _root_.Spec.Billing.chargeObs _root_.Spec.Billing.chargeObs._unary; (try simp only [Spec.Billing.chargeCheckedR_eq, Spec.Config.checkR_eq]); (try rfl); done)

end Billing

end Spec
