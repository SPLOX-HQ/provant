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
import Impl.Prim.Interactions
import Impl.Mirror.Interactions

/-
Impl.Mirror.InteractionsB: the definitions of Spec.Interactions that reach a recursion whose depth
grows with the input, written again on loops. Each `f` is here as `fR`, which calls the R versions
(the loops themselves are in Impl/Prim and Impl/PrimI), and `fR_eq : @fR = @f` proves the two equal.
Maintained by hand: a change of `f` needs the same change here, and the proof fails until it is
made.
-/

namespace Spec.Interactions

open Json

def encodeR (x : Ctx) : Except Reject NativeRequest := do
  if x.s.stream then unsupported "streaming" (some (.setting "stream"))
  let tools := x.tools
  if !tools.isEmpty && !x.s.parallelToolCalls then
    unsupported "a limit of one tool call per turn" (some (.setting "parallel_tool_calls"))
  let system ← (indexedR x.system).mapM fun (j, y) =>
    match y.common with
    | .text t => pure t
    | _ => unsupported "a top system prompt that is not text" (some (.system j))
  let steps ← x.turns.mapM fun (k, t) =>
    match t.role with
    | .user => userStepsR x k (indexedR t.parts) []
    | .assistant => do
      let ss ← (indexedR t.parts).mapM fun (j, y) => assistantStepR x k j y
      pure (ss.filterMap id)
    | .system _ => unsupported "a mid-conversation system message" (some (.turn k))
  let strict ← globalStrict tools true
  let config := (match x.s.maxOutputTokens with | some n => [("max_output_tokens", nat n)] | none => [])
    ++ (if x.level = "" then [] else
          [("thinking_level", .str x.level),
           ("thinking_summaries", .str (if x.s.effort = .none then "none" else "auto"))])
    ++ (if tools.isEmpty then [] else [("tool_choice", choiceJsonR (strict.getD x.s.strictTools) x.s.toolChoice)])
    ++ (match x.s.temperature with | some d => [("temperature", dec d)] | none => [])
    ++ (match x.s.topP with | some d => [("top_p", dec d)] | none => [])
    ++ (if x.s.stopSequences.isEmpty then [] else [("stop_sequences", arrOfR (x.s.stopSequences.map Json.str))])
    ++ (match x.s.seed with | some n => [("seed", Json.num n 0)] | none => [])
  pure ⟨"/interactions", [], objOfR ([("model", .str x.p.model)]
    ++ (if system.isEmpty then [] else [("system_instruction", .str ("\n".intercalate system))])
    ++ (if tools.isEmpty then [] else [("tools", arrOfR (tools.map fun t => objOfR [("type", .str "function"),
          ("name", .str t.name), ("description", .str t.description), ("parameters", t.inputSchema)]))])
    ++ [("input", arrOfR steps.flatten), ("generation_config", objOfR config),
        ("store", .bool false), ("stream", .bool false)])⟩

theorem encodeR_eq : @_root_.Spec.Interactions.encodeR = @_root_.Spec.Interactions.encode := by
  first
  | (delta _root_.Spec.Interactions.encodeR; (try simp only [Spec.Interactions.assistantStepR_eq, Spec.Interactions.choiceJsonR_eq, Spec.Interactions.userStepsR_eq, Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq, Spec.indexedR_eq]); (try rfl); done)
  | (delta _root_.Spec.Interactions.encodeR _root_.Spec.Interactions.encode; (try simp only [Spec.Interactions.assistantStepR_eq, Spec.Interactions.choiceJsonR_eq, Spec.Interactions.userStepsR_eq, Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq, Spec.indexedR_eq]); (try rfl); done)
  | (delta _root_.Spec.Interactions.encodeR _root_.Spec.Interactions.encodeR._f _root_.Spec.Interactions.encode _root_.Spec.Interactions.encode._f; (try simp only [Spec.Interactions.assistantStepR_eq, Spec.Interactions.choiceJsonR_eq, Spec.Interactions.userStepsR_eq, Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq, Spec.indexedR_eq]); (try rfl); done)
  | (delta _root_.Spec.Interactions.encodeR _root_.Spec.Interactions.encodeR._unary _root_.Spec.Interactions.encode _root_.Spec.Interactions.encode._unary; (try simp only [Spec.Interactions.assistantStepR_eq, Spec.Interactions.choiceJsonR_eq, Spec.Interactions.userStepsR_eq, Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq, Spec.indexedR_eq]); (try rfl); done)

def wireR : Wire := { encode := _root_.Spec.Interactions.encodeR, decode := _root_.Spec.Interactions.decodeR, events := fun _ => sseJsonR, assemble := assembleR, classify := classifyR, idOk := fun _ => true }

theorem wireR_eq : @_root_.Spec.Interactions.wireR = @_root_.Spec.Interactions.wire := by
  first
  | (delta _root_.Spec.Interactions.wireR; (try simp only [Spec.Interactions.assembleR_eq, Spec.Interactions.classifyR_eq, Spec.Interactions.decodeR_eq, Spec.Interactions.encodeR_eq, Spec.sseJsonR_eq]); (try rfl); done)
  | (delta _root_.Spec.Interactions.wireR _root_.Spec.Interactions.wire; (try simp only [Spec.Interactions.assembleR_eq, Spec.Interactions.classifyR_eq, Spec.Interactions.decodeR_eq, Spec.Interactions.encodeR_eq, Spec.sseJsonR_eq]); (try rfl); done)
  | (delta _root_.Spec.Interactions.wireR _root_.Spec.Interactions.wireR._f _root_.Spec.Interactions.wire _root_.Spec.Interactions.wire._f; (try simp only [Spec.Interactions.assembleR_eq, Spec.Interactions.classifyR_eq, Spec.Interactions.decodeR_eq, Spec.Interactions.encodeR_eq, Spec.sseJsonR_eq]); (try rfl); done)
  | (delta _root_.Spec.Interactions.wireR _root_.Spec.Interactions.wireR._unary _root_.Spec.Interactions.wire _root_.Spec.Interactions.wire._unary; (try simp only [Spec.Interactions.assembleR_eq, Spec.Interactions.classifyR_eq, Spec.Interactions.decodeR_eq, Spec.Interactions.encodeR_eq, Spec.sseJsonR_eq]); (try rfl); done)

end Spec.Interactions
