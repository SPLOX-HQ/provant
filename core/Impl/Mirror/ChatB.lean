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
import Impl.Prim.Chat
import Impl.Mirror.Chat

/-
Impl.Mirror.ChatB: the definitions of Spec.Chat that reach a recursion whose depth grows with the
input, written again on loops. Each `f` is here as `fR`, which calls the R versions (the loops
themselves are in Impl/Prim and Impl/PrimI), and `fR_eq : @fR = @f` proves the two equal. Maintained
by hand: a change of `f` needs the same change here, and the proof fails until it is made.
-/

namespace Spec.Chat

open Json

def turnMessagesR (x : Ctx) (k : Nat) (t : Turn) : Except Reject (List Json) :=
  match t.role with
  | .user => userMessagesR x k (indexedR t.parts) []
  | .assistant => do
    let a ← collectR x k (indexedR t.parts)
    pure [assistantMessageR (flavor x.p.module) (sendsReasoning (flavor x.p.module) x.tools) a]
  | .system none => pure (t.parts.filterMap fun y => match y.common with
      | .text s => some (objOfR [("role", .str "system"), ("content", .str s)])
      | _ => none)
  | .system (some _) => unsupported "a system message cleared at the next user message" (some (.turn k))

theorem turnMessagesR_eq : @_root_.Spec.Chat.turnMessagesR = @_root_.Spec.Chat.turnMessages := by
  first
  | (delta _root_.Spec.Chat.turnMessagesR; (try simp only [Spec.Chat.assistantMessageR_eq, Spec.Chat.collectR_eq, Spec.Chat.userMessagesR_eq, Spec.Json.objOfR_eq, Spec.indexedR_eq]); (try rfl); done)
  | (delta _root_.Spec.Chat.turnMessagesR _root_.Spec.Chat.turnMessages; (try simp only [Spec.Chat.assistantMessageR_eq, Spec.Chat.collectR_eq, Spec.Chat.userMessagesR_eq, Spec.Json.objOfR_eq, Spec.indexedR_eq]); (try rfl); done)
  | (delta _root_.Spec.Chat.turnMessagesR _root_.Spec.Chat.turnMessagesR._f _root_.Spec.Chat.turnMessages _root_.Spec.Chat.turnMessages._f; (try simp only [Spec.Chat.assistantMessageR_eq, Spec.Chat.collectR_eq, Spec.Chat.userMessagesR_eq, Spec.Json.objOfR_eq, Spec.indexedR_eq]); (try rfl); done)
  | (delta _root_.Spec.Chat.turnMessagesR _root_.Spec.Chat.turnMessagesR._unary _root_.Spec.Chat.turnMessages _root_.Spec.Chat.turnMessages._unary; (try simp only [Spec.Chat.assistantMessageR_eq, Spec.Chat.collectR_eq, Spec.Chat.userMessagesR_eq, Spec.Json.objOfR_eq, Spec.indexedR_eq]); (try rfl); done)

def encodeR (x : Ctx) : Except Reject NativeRequest := do
  let f := flavor x.p.module
  let tools := x.tools
  let system ← (indexedR x.system).mapM fun (j, y) =>
    match y.common with
    | .text t => pure (objOfR [("role", .str "system"), ("content", .str t)])
    | _ => unsupported "a top system prompt that is not text" (some (.system j))
  let messages ← (nativeTurns x.turns).mapM fun (k, t) => turnMessagesR x k t
  let maxKey := match f with | .dialect .none _ => "max_completion_tokens" | _ => "max_tokens"
  pure ⟨"/chat/completions", [], objOfR ([("model", .str x.p.model), ("messages", arrOfR (system ++ messages.flatten))]
    ++ (if tools.isEmpty then [] else
          [("tools", arrOfR (tools.map fun t => objOfR [("type", .str "function"), ("function", objOfR
              ([("name", .str t.name), ("description", .str t.description), ("parameters", t.inputSchema)]
                ++ strictMember t.strict))])),
           ("tool_choice", choiceJsonR f x.s.toolChoice)]
          ++ (if x.s.parallelToolCalls then [] else [("parallel_tool_calls", .bool false)]))
    ++ (match x.s.maxOutputTokens with | some n => [(maxKey, nat n)] | none => [])
    ++ (if x.level = "" then [] else [("reasoning_effort", .str x.level)])
    ++ [("stream", .bool x.s.stream)]
    ++ (match f with
        | .mistral => []
        | _ => if x.s.stream then [("stream_options", objOfR [("include_usage", .bool true)])] else [])
    ++ (match x.s.temperature with | some d => [("temperature", dec d)] | none => [])
    ++ (match x.s.topP with | some d => [("top_p", dec d)] | none => [])
    ++ (if x.s.stopSequences.isEmpty then [] else [("stop", arrOfR (x.s.stopSequences.map Json.str))])
    ++ (match f, x.s.endUser with
        | .dialect .., some u => [("user", .str u)]
        | _, _ => [])
    ++ standard f x.s)⟩

theorem encodeR_eq : @_root_.Spec.Chat.encodeR = @_root_.Spec.Chat.encode := by
  first
  | (delta _root_.Spec.Chat.encodeR; (try simp only [Spec.Chat.choiceJsonR_eq, Spec.Chat.turnMessagesR_eq, Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq, Spec.indexedR_eq]); (try rfl); done)
  | (delta _root_.Spec.Chat.encodeR _root_.Spec.Chat.encode; (try simp only [Spec.Chat.choiceJsonR_eq, Spec.Chat.turnMessagesR_eq, Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq, Spec.indexedR_eq]); (try rfl); done)
  | (delta _root_.Spec.Chat.encodeR _root_.Spec.Chat.encodeR._f _root_.Spec.Chat.encode _root_.Spec.Chat.encode._f; (try simp only [Spec.Chat.choiceJsonR_eq, Spec.Chat.turnMessagesR_eq, Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq, Spec.indexedR_eq]); (try rfl); done)
  | (delta _root_.Spec.Chat.encodeR _root_.Spec.Chat.encodeR._unary _root_.Spec.Chat.encode _root_.Spec.Chat.encode._unary; (try simp only [Spec.Chat.choiceJsonR_eq, Spec.Chat.turnMessagesR_eq, Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq, Spec.indexedR_eq]); (try rfl); done)

def splitThinkR (s : String) : Option (String × String) :=
  if "<think>".toList.isPrefixOf s.toList then
    (splitOnR "</think>".toList (s.toList.drop 7)).map fun (a, b) => (strOf a, strOf b)
  else none

theorem splitThinkR_eq : @_root_.Spec.Chat.splitThinkR = @_root_.Spec.Chat.splitThink := by
  first
  | (delta _root_.Spec.Chat.splitThinkR; (try simp only [Spec.Chat.splitOnR_eq]); (try rfl); done)
  | (delta _root_.Spec.Chat.splitThinkR _root_.Spec.Chat.splitThink; (try simp only [Spec.Chat.splitOnR_eq]); (try rfl); done)
  | (delta _root_.Spec.Chat.splitThinkR _root_.Spec.Chat.splitThinkR._f _root_.Spec.Chat.splitThink _root_.Spec.Chat.splitThink._f; (try simp only [Spec.Chat.splitOnR_eq]); (try rfl); done)
  | (delta _root_.Spec.Chat.splitThinkR _root_.Spec.Chat.splitThinkR._unary _root_.Spec.Chat.splitThink _root_.Spec.Chat.splitThink._unary; (try simp only [Spec.Chat.splitOnR_eq]); (try rfl); done)

def reasoningAndTextR (f : Flavor) (m : Json) : Option (String × String) × String :=
  let content := (m.getStr "content").getD ""
  let some' := fun (r g : String) => if r = "" && g = "" then none else some (r, g)
  match f with
  | .dialect .reasoningContent _ => (some' ((m.getStr "reasoning_content").getD "") "", content)
  | .dialect .reasoning _ => (some' ((m.getStr "reasoning").getD "") "", content)
  | .dialect .reasoningDetails _ =>
    match m.getArrR "reasoning_details" with
    | some (d :: ds) => (some ((m.getStr "reasoning").getD "", (arrOfR (d :: ds)).compactR), content)
    | _ => (some' ((m.getStr "reasoning").getD "") "", content)
  | .dialect .think _ =>
    match splitThinkR content with
    | some (r, rest) => (some (r, ""), rest)
    | none => (none, content)
  | .dialect .encryptedOnMessage _ =>
    (some' ((m.getStr "reasoning_content").getD "") ((m.getStr "encrypted_content").getD ""), content)
  | .dialect .none _ => (none, content)
  | .mistral =>
    match m.getArrR "content" with
    | some cs => let (r, t) := chunksR cs; (some' r "", t)
    | none => (none, content)

theorem reasoningAndTextR_eq : @_root_.Spec.Chat.reasoningAndTextR = @_root_.Spec.Chat.reasoningAndText := by
  first
  | (delta _root_.Spec.Chat.reasoningAndTextR; (try simp only [Spec.Chat.chunksR_eq, Spec.Chat.splitThinkR_eq, Spec.Json.arrOfR_eq, Spec.Json.compactR_eq, Spec.Json.getArrR_eq]); (try rfl); done)
  | (delta _root_.Spec.Chat.reasoningAndTextR _root_.Spec.Chat.reasoningAndText; (try simp only [Spec.Chat.chunksR_eq, Spec.Chat.splitThinkR_eq, Spec.Json.arrOfR_eq, Spec.Json.compactR_eq, Spec.Json.getArrR_eq]); (try rfl); done)
  | (delta _root_.Spec.Chat.reasoningAndTextR _root_.Spec.Chat.reasoningAndTextR._f _root_.Spec.Chat.reasoningAndText _root_.Spec.Chat.reasoningAndText._f; (try simp only [Spec.Chat.chunksR_eq, Spec.Chat.splitThinkR_eq, Spec.Json.arrOfR_eq, Spec.Json.compactR_eq, Spec.Json.getArrR_eq]); (try rfl); done)
  | (delta _root_.Spec.Chat.reasoningAndTextR _root_.Spec.Chat.reasoningAndTextR._unary _root_.Spec.Chat.reasoningAndText _root_.Spec.Chat.reasoningAndText._unary; (try simp only [Spec.Chat.chunksR_eq, Spec.Chat.splitThinkR_eq, Spec.Json.arrOfR_eq, Spec.Json.compactR_eq, Spec.Json.getArrR_eq]); (try rfl); done)

def decodeR (m : Module) (r : Json) : Except Fail Reply :=
  if (r.getObj "error").isSome then .error (Fail.inBand classifyR r) else
  match (r.getArrR "choices").bind List.head? with
  | none => .error (.malformed "a completion with no choice")
  | some ch =>
    let fr := (ch.getStr "finish_reason").getD ""
    if fr = "content_filter" then .ok (.refused .policy (some "content_filter")) else
    match ch.field? "message" with
    | none => .error (.malformed "a choice without message")
    | some msg =>
      if ((msg.getStr "refusal").getD "") ≠ "" then .ok (.refused .policy none) else
      let (rs, text) := reasoningAndTextR (flavor m) msg
      match ((msg.getArrR "tool_calls").getD []).mapM toolCallR with
      | none => .error (.malformed "a tool call without id, name or arguments")
      | some calls =>
        let tag := sealTag m
        let ps := (match rs with | some (s, g) => [⟨.reasoning s, some ⟨tag, g⟩, false⟩] | none => [])
          ++ (if text = "" then [] else [⟨.text text, none, false⟩]) ++ calls
        .ok (.turn ⟨.assistant, ps⟩ (stopReason fr) (usage r))

theorem decodeR_eq : @_root_.Spec.Chat.decodeR = @_root_.Spec.Chat.decode := by
  first
  | (delta _root_.Spec.Chat.decodeR; (try simp only [Spec.Chat.classifyR_eq, Spec.Chat.reasoningAndTextR_eq, Spec.Chat.toolCallR_eq, Spec.Json.getArrR_eq]); (try rfl); done)
  | (delta _root_.Spec.Chat.decodeR _root_.Spec.Chat.decode; (try simp only [Spec.Chat.classifyR_eq, Spec.Chat.reasoningAndTextR_eq, Spec.Chat.toolCallR_eq, Spec.Json.getArrR_eq]); (try rfl); done)
  | (delta _root_.Spec.Chat.decodeR _root_.Spec.Chat.decodeR._f _root_.Spec.Chat.decode _root_.Spec.Chat.decode._f; (try simp only [Spec.Chat.classifyR_eq, Spec.Chat.reasoningAndTextR_eq, Spec.Chat.toolCallR_eq, Spec.Json.getArrR_eq]); (try rfl); done)
  | (delta _root_.Spec.Chat.decodeR _root_.Spec.Chat.decodeR._unary _root_.Spec.Chat.decode _root_.Spec.Chat.decode._unary; (try simp only [Spec.Chat.classifyR_eq, Spec.Chat.reasoningAndTextR_eq, Spec.Chat.toolCallR_eq, Spec.Json.getArrR_eq]); (try rfl); done)

def wireR : Wire :=
  { encode := _root_.Spec.Chat.encodeR, decode := _root_.Spec.Chat.decodeR, events := fun _ => sseJsonR, assemble := assembleR, classify := classifyR, idOk := fun i => !i.isEmpty }

theorem wireR_eq : @_root_.Spec.Chat.wireR = @_root_.Spec.Chat.wire := by
  first
  | (delta _root_.Spec.Chat.wireR; (try simp only [Spec.Chat.assembleR_eq, Spec.Chat.classifyR_eq, Spec.Chat.decodeR_eq, Spec.Chat.encodeR_eq, Spec.sseJsonR_eq]); (try rfl); done)
  | (delta _root_.Spec.Chat.wireR _root_.Spec.Chat.wire; (try simp only [Spec.Chat.assembleR_eq, Spec.Chat.classifyR_eq, Spec.Chat.decodeR_eq, Spec.Chat.encodeR_eq, Spec.sseJsonR_eq]); (try rfl); done)
  | (delta _root_.Spec.Chat.wireR _root_.Spec.Chat.wireR._f _root_.Spec.Chat.wire _root_.Spec.Chat.wire._f; (try simp only [Spec.Chat.assembleR_eq, Spec.Chat.classifyR_eq, Spec.Chat.decodeR_eq, Spec.Chat.encodeR_eq, Spec.sseJsonR_eq]); (try rfl); done)
  | (delta _root_.Spec.Chat.wireR _root_.Spec.Chat.wireR._unary _root_.Spec.Chat.wire _root_.Spec.Chat.wire._unary; (try simp only [Spec.Chat.assembleR_eq, Spec.Chat.classifyR_eq, Spec.Chat.decodeR_eq, Spec.Chat.encodeR_eq, Spec.sseJsonR_eq]); (try rfl); done)

def mistralWireR : Wire := { _root_.Spec.Chat.wireR with idOk := mistralIdOk }

theorem mistralWireR_eq : @_root_.Spec.Chat.mistralWireR = @_root_.Spec.Chat.mistralWire := by
  first
  | (delta _root_.Spec.Chat.mistralWireR; (try simp only [Spec.Chat.wireR_eq]); (try rfl); done)
  | (delta _root_.Spec.Chat.mistralWireR _root_.Spec.Chat.mistralWire; (try simp only [Spec.Chat.wireR_eq]); (try rfl); done)
  | (delta _root_.Spec.Chat.mistralWireR _root_.Spec.Chat.mistralWireR._f _root_.Spec.Chat.mistralWire _root_.Spec.Chat.mistralWire._f; (try simp only [Spec.Chat.wireR_eq]); (try rfl); done)
  | (delta _root_.Spec.Chat.mistralWireR _root_.Spec.Chat.mistralWireR._unary _root_.Spec.Chat.mistralWire _root_.Spec.Chat.mistralWire._unary; (try simp only [Spec.Chat.wireR_eq]); (try rfl); done)

end Spec.Chat
