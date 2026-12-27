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
import Impl.Prim.Responses
import Impl.Mirror.Responses

/-
Impl.Mirror.ResponsesB: the definitions of Spec.Responses that reach a recursion whose depth grows
with the input, written again on loops. Each `f` is here as `fR`, which calls the R versions (the
loops themselves are in Impl/Prim and Impl/PrimI), and `fR_eq : @fR = @f` proves the two equal.
Maintained by hand: a change of `f` needs the same change here, and the proof fails until it is
made.
-/

namespace Spec.Responses

open Json

def turnItemsR (x : Ctx) (k : Nat) (t : Turn) : Except Reject (List Json) :=
  match t.role with
  | .user => userItemsR k (indexedR t.parts) []
  | .assistant => do
    let is ← (indexedR t.parts).mapM fun (j, y) => assistantItemR x k j y
    pure (is.filterMap id)
  | .system none => pure [messageR "developer" (t.parts.filterMap fun y =>
      match y.common with | .text s => some (textItemR "input_text" s) | _ => none)]
  | .system (some _) => unsupported "a system message cleared at the next user message" (some (.turn k))

theorem turnItemsR_eq : @_root_.Spec.Responses.turnItemsR = @_root_.Spec.Responses.turnItems := by
  first
  | (delta _root_.Spec.Responses.turnItemsR; (try simp only [Spec.Responses.assistantItemR_eq, Spec.Responses.messageR_eq, Spec.Responses.textItemR_eq, Spec.Responses.userItemsR_eq, Spec.indexedR_eq]); (try rfl); done)
  | (delta _root_.Spec.Responses.turnItemsR _root_.Spec.Responses.turnItems; (try simp only [Spec.Responses.assistantItemR_eq, Spec.Responses.messageR_eq, Spec.Responses.textItemR_eq, Spec.Responses.userItemsR_eq, Spec.indexedR_eq]); (try rfl); done)
  | (delta _root_.Spec.Responses.turnItemsR _root_.Spec.Responses.turnItemsR._f _root_.Spec.Responses.turnItems _root_.Spec.Responses.turnItems._f; (try simp only [Spec.Responses.assistantItemR_eq, Spec.Responses.messageR_eq, Spec.Responses.textItemR_eq, Spec.Responses.userItemsR_eq, Spec.indexedR_eq]); (try rfl); done)
  | (delta _root_.Spec.Responses.turnItemsR _root_.Spec.Responses.turnItemsR._unary _root_.Spec.Responses.turnItems _root_.Spec.Responses.turnItems._unary; (try simp only [Spec.Responses.assistantItemR_eq, Spec.Responses.messageR_eq, Spec.Responses.textItemR_eq, Spec.Responses.userItemsR_eq, Spec.indexedR_eq]); (try rfl); done)

def encodeR (x : Ctx) : Except Reject NativeRequest := do
  if !x.s.stopSequences.isEmpty then unsupported "stop sequences" (some (.setting "stop"))
  if x.s.asks "response_format" && (jsonFormat x.s).isNone then refuse "response_format"
  let system ← (indexedR x.system).mapM fun (j, y) =>
    match y.common with
    | .text t => pure (textItemR "input_text" t)
    | _ => unsupported "a top system prompt that is not text" (some (.system j))
  let items ← (nativeTurns x.turns).mapM fun (k, t) => turnItemsR x k t
  let tools := x.tools
  pure ⟨"/responses", [], objOfR ([("model", .str x.p.model)]
    ++ (if tools.isEmpty then [] else [("tools", arrOfR (tools.map (toolJsonR x.s.strictTools)))])
    ++ [("input", arrOfR ((if system.isEmpty then [] else [messageR "system" system]) ++ items.flatten))]
    ++ (if tools.isEmpty then [] else [("tool_choice", choiceJsonR x.s.toolChoice)]
          ++ (if x.s.parallelToolCalls then [] else [("parallel_tool_calls", .bool false)]))
    ++ (match x.s.maxOutputTokens with | some n => [("max_output_tokens", nat n)] | none => [])
    ++ (if x.level = "" then [] else
          [("reasoning", objOfR ([("effort", .str x.level)]
            ++ if x.s.effort = .none then [] else [("summary", .str "auto")]))])
    ++ [("include", arrOfR [.str "reasoning.encrypted_content"]), ("store", .bool false),
        ("stream", .bool x.s.stream)]
    ++ (match x.s.temperature with | some d => [("temperature", dec d)] | none => [])
    ++ (match x.s.topP with | some d => [("top_p", dec d)] | none => [])
    ++ (match x.s.endUser, x.p.module with
        | some u, .responses .xai => [("user", .str u)]
        | some u, _ => [("safety_identifier", .str u)]
        | none, _ => [])
    ++ (match textFormatR x.s with
        | some f => [("text", objOfR [("format", f)])]
        | none => []))⟩

theorem encodeR_eq : @_root_.Spec.Responses.encodeR = @_root_.Spec.Responses.encode := by
  first
  | (delta _root_.Spec.Responses.encodeR; (try simp only [Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq, Spec.Responses.choiceJsonR_eq, Spec.Responses.messageR_eq, Spec.Responses.textFormatR_eq, Spec.Responses.textItemR_eq, Spec.Responses.toolJsonR_eq, Spec.Responses.turnItemsR_eq, Spec.indexedR_eq]); (try rfl); done)
  | (delta _root_.Spec.Responses.encodeR _root_.Spec.Responses.encode; (try simp only [Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq, Spec.Responses.choiceJsonR_eq, Spec.Responses.messageR_eq, Spec.Responses.textFormatR_eq, Spec.Responses.textItemR_eq, Spec.Responses.toolJsonR_eq, Spec.Responses.turnItemsR_eq, Spec.indexedR_eq]); (try rfl); done)
  | (delta _root_.Spec.Responses.encodeR _root_.Spec.Responses.encodeR._f _root_.Spec.Responses.encode _root_.Spec.Responses.encode._f; (try simp only [Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq, Spec.Responses.choiceJsonR_eq, Spec.Responses.messageR_eq, Spec.Responses.textFormatR_eq, Spec.Responses.textItemR_eq, Spec.Responses.toolJsonR_eq, Spec.Responses.turnItemsR_eq, Spec.indexedR_eq]); (try rfl); done)
  | (delta _root_.Spec.Responses.encodeR _root_.Spec.Responses.encodeR._unary _root_.Spec.Responses.encode _root_.Spec.Responses.encode._unary; (try simp only [Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq, Spec.Responses.choiceJsonR_eq, Spec.Responses.messageR_eq, Spec.Responses.textFormatR_eq, Spec.Responses.textItemR_eq, Spec.Responses.toolJsonR_eq, Spec.Responses.turnItemsR_eq, Spec.indexedR_eq]); (try rfl); done)

def wireR : Wire :=
  { encode := _root_.Spec.Responses.encodeR, decode := _root_.Spec.Responses.decodeR, events := fun _ => sseJsonR, assemble := assembleR, classify := classifyR, idOk := fun i => !i.isEmpty }

theorem wireR_eq : @_root_.Spec.Responses.wireR = @_root_.Spec.Responses.wire := by
  first
  | (delta _root_.Spec.Responses.wireR; (try simp only [Spec.Responses.assembleR_eq, Spec.Responses.classifyR_eq, Spec.Responses.decodeR_eq, Spec.Responses.encodeR_eq, Spec.sseJsonR_eq]); (try rfl); done)
  | (delta _root_.Spec.Responses.wireR _root_.Spec.Responses.wire; (try simp only [Spec.Responses.assembleR_eq, Spec.Responses.classifyR_eq, Spec.Responses.decodeR_eq, Spec.Responses.encodeR_eq, Spec.sseJsonR_eq]); (try rfl); done)
  | (delta _root_.Spec.Responses.wireR _root_.Spec.Responses.wireR._f _root_.Spec.Responses.wire _root_.Spec.Responses.wire._f; (try simp only [Spec.Responses.assembleR_eq, Spec.Responses.classifyR_eq, Spec.Responses.decodeR_eq, Spec.Responses.encodeR_eq, Spec.sseJsonR_eq]); (try rfl); done)
  | (delta _root_.Spec.Responses.wireR _root_.Spec.Responses.wireR._unary _root_.Spec.Responses.wire _root_.Spec.Responses.wire._unary; (try simp only [Spec.Responses.assembleR_eq, Spec.Responses.classifyR_eq, Spec.Responses.decodeR_eq, Spec.Responses.encodeR_eq, Spec.sseJsonR_eq]); (try rfl); done)

end Spec.Responses
