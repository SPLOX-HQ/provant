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
import Impl.Prim.Cohere
import Impl.Mirror.Cohere

/-
Impl.Mirror.CohereB: the definitions of Spec.Cohere that reach a recursion whose depth grows with
the input, written again on loops. Each `f` is here as `fR`, which calls the R versions (the loops
themselves are in Impl/Prim and Impl/PrimI), and `fR_eq : @fR = @f` proves the two equal. Maintained
by hand: a change of `f` needs the same change here, and the proof fails until it is made.
-/

namespace Spec.Cohere

open Json

def encodeR (x : Ctx) : Except Reject NativeRequest := do
  let tools := x.tools
  let strict ← globalStrict tools true
  if !tools.isEmpty && !x.s.parallelToolCalls then
    unsupported "a limit of one tool call per turn" (some (.setting "parallel_tool_calls"))
  if x.s.asks "response_format" && (jsonFormat x.s).isNone then refuse "response_format"
  let choice ← match x.s.toolChoice with
    | .auto => pure []
    | .none => pure [("tool_choice", Json.str "NONE")]
    | .required => pure [("tool_choice", Json.str "REQUIRED")]
    | .named _ => if tools.isEmpty then pure [] else unsupported "a named tool choice" (some (.setting "tool_choice"))
  let system ← (indexedR x.system).mapM fun (j, y) =>
    match y.common with
    | .text t => pure (objOfR [("role", .str "system"), ("content", .str t)])
    | _ => unsupported "a top system prompt that is not text" (some (.system j))
  let messages ← (nativeTurns x.turns).mapM fun (k, t) =>
    match t.role with
    | .user => userMessagesR k (indexedR t.parts) []
    | .assistant => (assistantMessageR x k t).map ([·])
    | .system none => pure (t.parts.filterMap fun y => match y.common with
        | .text s => some (objOfR [("role", .str "system"), ("content", .str s)])
        | _ => none)
    | .system (some _) => unsupported "a system message cleared at the next user message" (some (.turn k))
  pure ⟨"/chat", [], objOfR ([("model", .str x.p.model), ("messages", arrOfR (system ++ messages.flatten))]
    ++ (if tools.isEmpty then [] else
          [("tools", arrOfR (tools.map fun t => objOfR [("type", .str "function"), ("function", objOfR
              [("name", .str t.name), ("description", .str t.description), ("parameters", t.inputSchema)])]))]
          ++ (strict.map fun b => ("strict_tools", Json.bool b)).toList ++ choice)
    ++ (if x.level = "" then [] else
          [("thinking", objOfR [("type", .str (if x.s.effort = .none then "disabled" else "enabled"))])])
    ++ (match x.s.maxOutputTokens with | some n => [("max_tokens", nat n)] | none => [])
    ++ (match x.s.temperature with | some d => [("temperature", dec d)] | none => [])
    ++ (match x.s.topP with | some d => [("p", dec d)] | none => [])
    ++ (if x.s.stopSequences.isEmpty then [] else [("stop_sequences", arrOfR (x.s.stopSequences.map Json.str))])
    ++ [("stream", .bool x.s.stream)]
    ++ extraR x.s)⟩

theorem encodeR_eq : @_root_.Spec.Cohere.encodeR = @_root_.Spec.Cohere.encode := by
  first
  | (delta _root_.Spec.Cohere.encodeR; (try simp only [Spec.Cohere.assistantMessageR_eq, Spec.Cohere.extraR_eq, Spec.Cohere.userMessagesR_eq, Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq, Spec.indexedR_eq]); (try rfl); done)
  | (delta _root_.Spec.Cohere.encodeR _root_.Spec.Cohere.encode; (try simp only [Spec.Cohere.assistantMessageR_eq, Spec.Cohere.extraR_eq, Spec.Cohere.userMessagesR_eq, Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq, Spec.indexedR_eq]); (try rfl); done)
  | (delta _root_.Spec.Cohere.encodeR _root_.Spec.Cohere.encodeR._f _root_.Spec.Cohere.encode _root_.Spec.Cohere.encode._f; (try simp only [Spec.Cohere.assistantMessageR_eq, Spec.Cohere.extraR_eq, Spec.Cohere.userMessagesR_eq, Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq, Spec.indexedR_eq]); (try rfl); done)
  | (delta _root_.Spec.Cohere.encodeR _root_.Spec.Cohere.encodeR._unary _root_.Spec.Cohere.encode _root_.Spec.Cohere.encode._unary; (try simp only [Spec.Cohere.assistantMessageR_eq, Spec.Cohere.extraR_eq, Spec.Cohere.userMessagesR_eq, Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq, Spec.indexedR_eq]); (try rfl); done)

def wireR : Wire := { encode := _root_.Spec.Cohere.encodeR, decode := _root_.Spec.Cohere.decodeR, events := fun _ => sseJsonR, assemble := assembleR, classify := classifyR, idOk := fun i => !i.isEmpty }

theorem wireR_eq : @_root_.Spec.Cohere.wireR = @_root_.Spec.Cohere.wire := by
  first
  | (delta _root_.Spec.Cohere.wireR; (try simp only [Spec.Cohere.assembleR_eq, Spec.Cohere.classifyR_eq, Spec.Cohere.decodeR_eq, Spec.Cohere.encodeR_eq, Spec.sseJsonR_eq]); (try rfl); done)
  | (delta _root_.Spec.Cohere.wireR _root_.Spec.Cohere.wire; (try simp only [Spec.Cohere.assembleR_eq, Spec.Cohere.classifyR_eq, Spec.Cohere.decodeR_eq, Spec.Cohere.encodeR_eq, Spec.sseJsonR_eq]); (try rfl); done)
  | (delta _root_.Spec.Cohere.wireR _root_.Spec.Cohere.wireR._f _root_.Spec.Cohere.wire _root_.Spec.Cohere.wire._f; (try simp only [Spec.Cohere.assembleR_eq, Spec.Cohere.classifyR_eq, Spec.Cohere.decodeR_eq, Spec.Cohere.encodeR_eq, Spec.sseJsonR_eq]); (try rfl); done)
  | (delta _root_.Spec.Cohere.wireR _root_.Spec.Cohere.wireR._unary _root_.Spec.Cohere.wire _root_.Spec.Cohere.wire._unary; (try simp only [Spec.Cohere.assembleR_eq, Spec.Cohere.classifyR_eq, Spec.Cohere.decodeR_eq, Spec.Cohere.encodeR_eq, Spec.sseJsonR_eq]); (try rfl); done)

end Spec.Cohere
