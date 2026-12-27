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
import Impl.Prim.Lenient
import Impl.Mirror.Client
import Impl.Prim.Client
import Impl.Mirror.ClientB
import Impl.Mirror.Router

/-
Impl.Mirror.Explain: the definitions of Spec.Explain that reach a recursion whose depth grows with
the input, written again on loops. Each `f` is here as `fR`, which calls the R versions (the loops
themselves are in Impl/Prim and Impl/PrimI), and `fR_eq : @fR = @f` proves the two equal. Maintained
by hand: a change of `f` needs the same change here, and the proof fails until it is made.
-/

namespace Spec

namespace Explain

end Explain

def explainObsR (c : Config) (r : String) (props : List Property) : Obs :=
  match c.checkR with
  | some e => .invalidConfig e
  | none =>
    match c.route? r with
    | none => .noSuchRoute r
    | some rc =>
      let paths := explainPaths c rc
      .explained paths (props.map (checkProperty c paths))

theorem explainObsR_eq : @_root_.Spec.explainObsR = @_root_.Spec.explainObs := by
  first
  | (delta _root_.Spec.explainObsR; (try simp only [Spec.Config.checkR_eq]); (try rfl); done)
  | (delta _root_.Spec.explainObsR _root_.Spec.explainObs; (try simp only [Spec.Config.checkR_eq]); (try rfl); done)
  | (delta _root_.Spec.explainObsR _root_.Spec.explainObsR._f _root_.Spec.explainObs _root_.Spec.explainObs._f; (try simp only [Spec.Config.checkR_eq]); (try rfl); done)
  | (delta _root_.Spec.explainObsR _root_.Spec.explainObsR._unary _root_.Spec.explainObs _root_.Spec.explainObs._unary; (try simp only [Spec.Config.checkR_eq]); (try rfl); done)

end Spec
