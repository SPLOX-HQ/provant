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
import Impl.Mirror.Chat
import Impl.Prim.Chat
import Impl.Mirror.ChatB
import Impl.Prim.Ollama
import Impl.Mirror.Ollama

/-
Impl.Mirror.OllamaB: the definitions of Spec.Ollama that reach a recursion whose depth grows with
the input, written again on loops. Each `f` is here as `fR`, which calls the R versions (the loops
themselves are in Impl/Prim and Impl/PrimI), and `fR_eq : @fR = @f` proves the two equal. Maintained
by hand: a change of `f` needs the same change here, and the proof fails until it is made.
-/

namespace Spec.Ollama

open Json

def encodeR (x : Ctx) : Except Reject NativeRequest := do
  let tools := x.tools
  let _ ← globalStrict tools false
  if !tools.isEmpty && x.s.toolChoice != .auto then unsupported "a tool choice other than auto" (some (.setting "tool_choice"))
  if !tools.isEmpty && !x.s.parallelToolCalls then
    unsupported "a limit of one tool call per turn" (some (.setting "parallel_tool_calls"))
  if x.s.asks "response_format" && (jsonFormat x.s).isNone then refuse "response_format"
  let system ← (indexedR x.system).mapM fun (j, y) =>
    match y.common with
    | .text t => pure (objOfR [("role", .str "system"), ("content", .str t)])
    | _ => unsupported "a top system prompt that is not text" (some (.system j))
  let messages ← (nativeTurns x.turns).mapM fun (k, t) =>
    match t.role with
    | .user => userMessagesR x k (indexedR t.parts) [] []
    | .assistant => (assistantMessageR x k t).map ([·])
    | .system none => pure (t.parts.filterMap fun y => match y.common with
        | .text s => some (objOfR [("role", .str "system"), ("content", .str s)])
        | _ => none)
    | .system (some _) => unsupported "a system message cleared at the next user message" (some (.turn k))
  let options := (match x.s.maxOutputTokens with | some n => [("num_predict", nat n)] | none => [])
    ++ (match x.s.temperature with | some d => [("temperature", dec d)] | none => [])
    ++ (match x.s.topP with | some d => [("top_p", dec d)] | none => [])
    ++ (if x.s.stopSequences.isEmpty then [] else [("stop", arrOfR (x.s.stopSequences.map Json.str))])
    ++ (match x.s.seed with | some n => [("seed", Json.num n 0)] | none => [])
    ++ (match x.s.presencePenalty with | some d => [("presence_penalty", dec d)] | none => [])
    ++ (match x.s.frequencyPenalty with | some d => [("frequency_penalty", dec d)] | none => [])
  pure ⟨"/api/chat", [], objOfR ([("model", .str x.p.model), ("messages", arrOfR (system ++ messages.flatten))]
    ++ (if tools.isEmpty then [] else
          [("tools", arrOfR (tools.map fun t => objOfR [("type", .str "function"), ("function", objOfR
              [("name", .str t.name), ("description", .str t.description), ("parameters", t.inputSchema)])]))])
    ++ [("stream", .bool x.s.stream)] ++ (if x.level = "" then [] else [("think", think x)])
    ++ (if options.isEmpty then [] else [("options", objOfR options)])
    ++ (match jsonFormat x.s with
        | some "json_schema" => [("format", (formatSchema x.s).getD (.str "json"))]
        | some _ => [("format", .str "json")]
        | none => []))⟩

theorem encodeR_eq : @_root_.Spec.Ollama.encodeR = @_root_.Spec.Ollama.encode := by
  first
  | (delta _root_.Spec.Ollama.encodeR; (try simp only [Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq, Spec.Ollama.assistantMessageR_eq, Spec.Ollama.userMessagesR_eq, Spec.indexedR_eq]); (try rfl); done)
  | (delta _root_.Spec.Ollama.encodeR _root_.Spec.Ollama.encode; (try simp only [Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq, Spec.Ollama.assistantMessageR_eq, Spec.Ollama.userMessagesR_eq, Spec.indexedR_eq]); (try rfl); done)
  | (delta _root_.Spec.Ollama.encodeR _root_.Spec.Ollama.encodeR._f _root_.Spec.Ollama.encode _root_.Spec.Ollama.encode._f; (try simp only [Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq, Spec.Ollama.assistantMessageR_eq, Spec.Ollama.userMessagesR_eq, Spec.indexedR_eq]); (try rfl); done)
  | (delta _root_.Spec.Ollama.encodeR _root_.Spec.Ollama.encodeR._unary _root_.Spec.Ollama.encode _root_.Spec.Ollama.encode._unary; (try simp only [Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq, Spec.Ollama.assistantMessageR_eq, Spec.Ollama.userMessagesR_eq, Spec.indexedR_eq]); (try rfl); done)

def wireR : Wire := { encode := _root_.Spec.Ollama.encodeR, decode := _root_.Spec.Ollama.decodeR, events := eventsR, assemble := assembleR, classify := classifyR, idOk := fun _ => true }

theorem wireR_eq : @_root_.Spec.Ollama.wireR = @_root_.Spec.Ollama.wire := by
  first
  | (delta _root_.Spec.Ollama.wireR; (try simp only [Spec.Ollama.assembleR_eq, Spec.Ollama.classifyR_eq, Spec.Ollama.decodeR_eq, Spec.Ollama.encodeR_eq, Spec.Ollama.eventsR_eq]); (try rfl); done)
  | (delta _root_.Spec.Ollama.wireR _root_.Spec.Ollama.wire; (try simp only [Spec.Ollama.assembleR_eq, Spec.Ollama.classifyR_eq, Spec.Ollama.decodeR_eq, Spec.Ollama.encodeR_eq, Spec.Ollama.eventsR_eq]); (try rfl); done)
  | (delta _root_.Spec.Ollama.wireR _root_.Spec.Ollama.wireR._f _root_.Spec.Ollama.wire _root_.Spec.Ollama.wire._f; (try simp only [Spec.Ollama.assembleR_eq, Spec.Ollama.classifyR_eq, Spec.Ollama.decodeR_eq, Spec.Ollama.encodeR_eq, Spec.Ollama.eventsR_eq]); (try rfl); done)
  | (delta _root_.Spec.Ollama.wireR _root_.Spec.Ollama.wireR._unary _root_.Spec.Ollama.wire _root_.Spec.Ollama.wire._unary; (try simp only [Spec.Ollama.assembleR_eq, Spec.Ollama.classifyR_eq, Spec.Ollama.decodeR_eq, Spec.Ollama.encodeR_eq, Spec.Ollama.eventsR_eq]); (try rfl); done)

end Spec.Ollama
