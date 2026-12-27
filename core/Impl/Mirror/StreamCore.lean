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

/-
Impl.Mirror.StreamCore: the definitions of Spec.StreamCore that reach a recursion whose depth grows
with the input, written again on loops. Each `f` is here as `fR`, which calls the R versions (the
loops themselves are in Impl/Prim and Impl/PrimI), and `fR_eq : @fR = @f` proves the two equal.
Maintained by hand: a change of `f` needs the same change here, and the proof fails until it is
made.
-/

namespace Spec.Stream

open Json

def textR (bs : List UInt8) : List Char := Utf8.goR (bs.map UInt8.toNat) 0 0

theorem textR_eq : @_root_.Spec.Stream.textR = @_root_.Spec.Stream.text := by
  first
  | (delta _root_.Spec.Stream.textR; (try simp only [Spec.Utf8.goR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.textR _root_.Spec.Stream.text; (try simp only [Spec.Utf8.goR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.textR _root_.Spec.Stream.textR._f _root_.Spec.Stream.text _root_.Spec.Stream.text._f; (try simp only [Spec.Utf8.goR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.textR _root_.Spec.Stream.textR._unary _root_.Spec.Stream.text _root_.Spec.Stream.text._unary; (try simp only [Spec.Utf8.goR_eq]); (try rfl); done)

def frameEventR (m : Module) (f : EventFrame) : Except Fail Json :=
  match frameError f with
  | some e => .error (.native ((wireR m).classify e) e)
  | none =>
    match m with
    | .anthropic _ =>
      match ((f.payload.getStr "bytes").bind base64TextR).bind readJsonR with
      | some j => .ok j
      | none => .error (.malformed "an event-stream frame without a base64 JSON event")
    | _ => .ok (objOfR [((header f.headers ":event-type").getD "", f.payload)])

theorem frameEventR_eq : @_root_.Spec.Stream.frameEventR = @_root_.Spec.Stream.frameEvent := by
  first
  | (delta _root_.Spec.Stream.frameEventR; (try simp only [Spec.Json.objOfR_eq, Spec.base64TextR_eq, Spec.readJsonR_eq, Spec.wireR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.frameEventR _root_.Spec.Stream.frameEvent; (try simp only [Spec.Json.objOfR_eq, Spec.base64TextR_eq, Spec.readJsonR_eq, Spec.wireR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.frameEventR _root_.Spec.Stream.frameEventR._f _root_.Spec.Stream.frameEvent _root_.Spec.Stream.frameEvent._f; (try simp only [Spec.Json.objOfR_eq, Spec.base64TextR_eq, Spec.readJsonR_eq, Spec.wireR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.frameEventR _root_.Spec.Stream.frameEventR._unary _root_.Spec.Stream.frameEvent _root_.Spec.Stream.frameEvent._unary; (try simp only [Spec.Json.objOfR_eq, Spec.base64TextR_eq, Spec.readJsonR_eq, Spec.wireR_eq]); (try rfl); done)

def unitR (st : St) : Item → Except Fail (St × Option Json)
  | .bad r => .error (.malformed r)
  | .frame f => (frameEventR st.setup.profile.module f).map fun j => (st, some j)
  | .line l =>
    match framing st.setup.profile.module with
    | .ndjson =>
      if l = [] then .ok (st, none) else
      match Lenient.readJsonR (strOf l) with
      | some j => .ok (st, some j)
      | none => .error (.malformed "an NDJSON line that is not JSON")
    | _ =>
      if l = [] then
        if st.lines = [] then .ok (st, none) else
        let d := charsR ("\n".intercalate st.lines)
        if d = "[DONE]".toList then .ok ({ st with lines := [] }, some (.str "[DONE]")) else
        match Lenient.readJsonR (strOf d) with
        | some j => .ok ({ st with lines := [] }, some j)
        | none => .error (.malformed "stream event that is not JSON")
      else
        let (name, rest) := l.span (fun c => c != ':')
        let v := match rest with
          | ':' :: ' ' :: v => v
          | ':' :: v => v
          | _ => []
        if name = "data".toList then .ok ({ st with lines := st.lines ++ [strOf v] }, none)
        else .ok (st, none)

theorem unitR_eq : @_root_.Spec.Stream.unitR = @_root_.Spec.Stream.unit := by
  first
  | (delta _root_.Spec.Stream.unitR; (try simp only [Spec.Stream.Lenient.readJsonR_eq, Spec.Stream.frameEventR_eq, Spec.charsR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.unitR _root_.Spec.Stream.unit; (try simp only [Spec.Stream.Lenient.readJsonR_eq, Spec.Stream.frameEventR_eq, Spec.charsR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.unitR _root_.Spec.Stream.unitR._f _root_.Spec.Stream.unit _root_.Spec.Stream.unit._f; (try simp only [Spec.Stream.Lenient.readJsonR_eq, Spec.Stream.frameEventR_eq, Spec.charsR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.unitR _root_.Spec.Stream.unitR._unary _root_.Spec.Stream.unit _root_.Spec.Stream.unit._unary; (try simp only [Spec.Stream.Lenient.readJsonR_eq, Spec.Stream.frameEventR_eq, Spec.charsR_eq]); (try rfl); done)

def _root_.Spec.StreamState.meterR (st : St) (k : String) (v : Json) : St :=
  { st with reported := ((setMemberR k v (.obj st.reported)).members?).getD .nil }

theorem _root_.Spec.StreamState.meterR_eq : @_root_.Spec.StreamState.meterR = @_root_.Spec.StreamState.meter := by
  first
  | (delta _root_.Spec.StreamState.meterR; (try simp only [Spec.setMemberR_eq]); (try rfl); done)
  | (delta _root_.Spec.StreamState.meterR _root_.Spec.StreamState.meter; (try simp only [Spec.setMemberR_eq]); (try rfl); done)
  | (delta _root_.Spec.StreamState.meterR _root_.Spec.StreamState.meterR._f _root_.Spec.StreamState.meter _root_.Spec.StreamState.meter._f; (try simp only [Spec.setMemberR_eq]); (try rfl); done)
  | (delta _root_.Spec.StreamState.meterR _root_.Spec.StreamState.meterR._unary _root_.Spec.StreamState.meter _root_.Spec.StreamState.meter._unary; (try simp only [Spec.setMemberR_eq]); (try rfl); done)

end Spec.Stream
