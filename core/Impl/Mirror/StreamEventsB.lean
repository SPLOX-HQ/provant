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
import Impl.Prim.Routed
import Impl.Mirror.RoutedB
import Impl.Mirror.StreamCore
import Impl.Prim.StreamCore
import Impl.Mirror.StreamCoreB
import Impl.Prim.StreamEvents
import Impl.Mirror.StreamEvents

/-
Impl.Mirror.StreamEventsB: the definitions of Spec.StreamEvents that reach a recursion whose depth
grows with the input, written again on loops. Each `f` is here as `fR`, which calls the R versions
(the loops themselves are in Impl/Prim and Impl/PrimI), and `fR_eq : @fR = @f` proves the two equal.
Maintained by hand: a change of `f` needs the same change here, and the proof fails until it is
made.
-/

namespace Spec.Stream

open Json

def geminiR (st : St) (e : Json) : _root_.Spec.Stream.Step :=
  if (e.field? "error").isSome then .error (Fail.inBand Gemini.classifyR e) else
  let st := match Gemini.blockReason e with
    | some b => { st with refusal := st.refusal.or (some (Gemini.blockClass b, some b)), finished := true }
    | none => st
  let st := match Gemini.blockReason e with
    | some b => if (st.reported.get? "promptFeedback").isSome then st
                else st.meterR "promptFeedback" (objOfR [("blockReason", .str b)])
    | none => st
  let st := match e.field? "usageMetadata" with
    | some u => { st.meterR "usageMetadata" u with usage := Gemini.usage (objOfR [("usageMetadata", u)]) }
    | none => st
  match (e.field? "candidates").bind items?R with
  | some (cand :: _) =>
    match Gemini.candidatePartsR cand with
    | some ps =>
      let (st, ds) := geminiPartsR (geminiImagesR st ps) true ps
      match cand.getStr "finishReason" with
      | some fr =>
        .ok ({ st with stop := some (Gemini.stopReason false fr), finished := true,
                       refusal := st.refusal.or ((Gemini.refusal fr).map (·, some fr)) }, ds)
      | none => .ok (st, ds)
    | none => .error (.malformed "a candidate's parts")
  | _ => .ok (st, [])

theorem geminiR_eq : @_root_.Spec.Stream.geminiR = @_root_.Spec.Stream.gemini := by
  first
  | (delta _root_.Spec.Stream.geminiR; (try simp only [Spec.Gemini.candidatePartsR_eq, Spec.Gemini.classifyR_eq, Spec.Json.items?R_eq, Spec.Json.objOfR_eq, Spec.Stream.geminiImagesR_eq, Spec.Stream.geminiPartsR_eq, Spec.StreamState.meterR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.geminiR _root_.Spec.Stream.gemini; (try simp only [Spec.Gemini.candidatePartsR_eq, Spec.Gemini.classifyR_eq, Spec.Json.items?R_eq, Spec.Json.objOfR_eq, Spec.Stream.geminiImagesR_eq, Spec.Stream.geminiPartsR_eq, Spec.StreamState.meterR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.geminiR _root_.Spec.Stream.geminiR._f _root_.Spec.Stream.gemini _root_.Spec.Stream.gemini._f; (try simp only [Spec.Gemini.candidatePartsR_eq, Spec.Gemini.classifyR_eq, Spec.Json.items?R_eq, Spec.Json.objOfR_eq, Spec.Stream.geminiImagesR_eq, Spec.Stream.geminiPartsR_eq, Spec.StreamState.meterR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.geminiR _root_.Spec.Stream.geminiR._unary _root_.Spec.Stream.gemini _root_.Spec.Stream.gemini._unary; (try simp only [Spec.Gemini.candidatePartsR_eq, Spec.Gemini.classifyR_eq, Spec.Json.items?R_eq, Spec.Json.objOfR_eq, Spec.Stream.geminiImagesR_eq, Spec.Stream.geminiPartsR_eq, Spec.StreamState.meterR_eq]); (try rfl); done)

def eventR (st : St) (e : Json) : _root_.Spec.Stream.Step :=
  match st.setup.profile.module with
  | .anthropic _ => anthropicR st e
  | .gemini _ => geminiR st e
  | .geminiInteractions => .error (.malformed "Interactions streams are read whole")
  | .responses _ => responsesR st e
  | .bedrockConverse => converseR st e
  | .chat _ _ | .mistral => chatR st e
  | .cohere => cohereR st e
  | .ollama => ollamaR st e

theorem eventR_eq : @_root_.Spec.Stream.eventR = @_root_.Spec.Stream.event := by
  first
  | (delta _root_.Spec.Stream.eventR; (try simp only [Spec.Stream.anthropicR_eq, Spec.Stream.chatR_eq, Spec.Stream.cohereR_eq, Spec.Stream.converseR_eq, Spec.Stream.geminiR_eq, Spec.Stream.ollamaR_eq, Spec.Stream.responsesR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.eventR _root_.Spec.Stream.event; (try simp only [Spec.Stream.anthropicR_eq, Spec.Stream.chatR_eq, Spec.Stream.cohereR_eq, Spec.Stream.converseR_eq, Spec.Stream.geminiR_eq, Spec.Stream.ollamaR_eq, Spec.Stream.responsesR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.eventR _root_.Spec.Stream.eventR._f _root_.Spec.Stream.event _root_.Spec.Stream.event._f; (try simp only [Spec.Stream.anthropicR_eq, Spec.Stream.chatR_eq, Spec.Stream.cohereR_eq, Spec.Stream.converseR_eq, Spec.Stream.geminiR_eq, Spec.Stream.ollamaR_eq, Spec.Stream.responsesR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.eventR _root_.Spec.Stream.eventR._unary _root_.Spec.Stream.event _root_.Spec.Stream.event._unary; (try simp only [Spec.Stream.anthropicR_eq, Spec.Stream.chatR_eq, Spec.Stream.cohereR_eq, Spec.Stream.converseR_eq, Spec.Stream.geminiR_eq, Spec.Stream.ollamaR_eq, Spec.Stream.responsesR_eq]); (try rfl); done)

end Spec.Stream
