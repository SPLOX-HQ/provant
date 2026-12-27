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

/-
Impl.Mirror.Converse: the definitions of Spec.Converse that reach a recursion whose depth grows with
the input, written again on loops. Each `f` is here as `fR`, which calls the R versions (the loops
themselves are in Impl/Prim and Impl/PrimI), and `fR_eq : @fR = @f` proves the two equal. Maintained
by hand: a change of `f` needs the same change here, and the proof fails until it is made.
-/

namespace Spec.Converse

open Json

def bytesSourceR (d : String) : Json := objOfR [("bytes", .str d)]

theorem bytesSourceR_eq : @_root_.Spec.Converse.bytesSourceR = @_root_.Spec.Converse.bytesSource := by
  first
  | (delta _root_.Spec.Converse.bytesSourceR; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Converse.bytesSourceR _root_.Spec.Converse.bytesSource; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Converse.bytesSourceR _root_.Spec.Converse.bytesSourceR._f _root_.Spec.Converse.bytesSource _root_.Spec.Converse.bytesSource._f; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Converse.bytesSourceR _root_.Spec.Converse.bytesSourceR._unary _root_.Spec.Converse.bytesSource _root_.Spec.Converse.bytesSource._unary; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)

def imageR (k j : Nat) : Media → Except Reject Json
  | .inline m d =>
    match imageFormats.lookup m with
    | some f => pure (objOfR [("image", objOfR [("format", .str f), ("source", bytesSourceR d)])])
    | none => unsupported ("an image of type " ++ m) (some (.part k j))
  | .url .. => unsupported "an image by URL" (some (.part k j))

theorem imageR_eq : @_root_.Spec.Converse.imageR = @_root_.Spec.Converse.image := by
  first
  | (delta _root_.Spec.Converse.imageR; (try simp only [Spec.Converse.bytesSourceR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Converse.imageR _root_.Spec.Converse.image; (try simp only [Spec.Converse.bytesSourceR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Converse.imageR _root_.Spec.Converse.imageR._f _root_.Spec.Converse.image _root_.Spec.Converse.image._f; (try simp only [Spec.Converse.bytesSourceR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Converse.imageR _root_.Spec.Converse.imageR._unary _root_.Spec.Converse.image _root_.Spec.Converse.image._unary; (try simp only [Spec.Converse.bytesSourceR_eq, Spec.Json.objOfR_eq]); (try rfl); done)

def resultItemR (k j : Nat) : ResultItem → Except Reject Json
  | .text s => pure (objOfR [("text", .str s)])
  | .json v => pure (objOfR [("json", v)])
  | .image m => imageR k j m

theorem resultItemR_eq : @_root_.Spec.Converse.resultItemR = @_root_.Spec.Converse.resultItem := by
  first
  | (delta _root_.Spec.Converse.resultItemR; (try simp only [Spec.Converse.imageR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Converse.resultItemR _root_.Spec.Converse.resultItem; (try simp only [Spec.Converse.imageR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Converse.resultItemR _root_.Spec.Converse.resultItemR._f _root_.Spec.Converse.resultItem _root_.Spec.Converse.resultItem._f; (try simp only [Spec.Converse.imageR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Converse.resultItemR _root_.Spec.Converse.resultItemR._unary _root_.Spec.Converse.resultItem _root_.Spec.Converse.resultItem._unary; (try simp only [Spec.Converse.imageR_eq, Spec.Json.objOfR_eq]); (try rfl); done)

def cachePointR : Json := objOfR [("cachePoint", objOfR [("type", .str "default")])]

theorem cachePointR_eq : @_root_.Spec.Converse.cachePointR = @_root_.Spec.Converse.cachePoint := by
  first
  | (delta _root_.Spec.Converse.cachePointR; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Converse.cachePointR _root_.Spec.Converse.cachePoint; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Converse.cachePointR _root_.Spec.Converse.cachePointR._f _root_.Spec.Converse.cachePoint _root_.Spec.Converse.cachePoint._f; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Converse.cachePointR _root_.Spec.Converse.cachePointR._unary _root_.Spec.Converse.cachePoint _root_.Spec.Converse.cachePoint._unary; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)

def blocksR (x : Ctx) (k j : Nat) (y : Part) : Except Reject (List Json) := do
  let own := own y
  let b ← match y.common, own with
    | .text s, _ => pure (if blankR s then none else some (objOfR [("text", .str s)]))
    | .image m, _ => (imageR k j m).map some
    | .file (.inline m d) n, _ =>
      match documentFormats.lookup m with
      | some f => pure (some (objOfR [("document", objOfR [("format", .str f), ("name", .str (n.getD "document")),
          ("source", bytesSourceR d)])]))
      | none => unsupported ("a file of type " ++ m) (some (.part k j))
    | .file (.url ..) _, _ => unsupported "a file by URL" (some (.part k j))
    | .toolCall id n a, _ => pure (some (objOfR [("toolUse", objOfR [("toolUseId", .str id), ("name", .str n), ("input", .obj a)])]))
    | .toolResult id items e, _ => do
      let content ← items.mapM (resultItemR k j)
      pure (some (objOfR [("toolResult", objOfR [("toolUseId", .str id), ("content", arrOfR content),
        ("status", .str (if e then "error" else "success"))])]))
    | .reasoning s, some g =>
      match g.toList with
      | 's' :: sig => pure (some (objOfR [("reasoningContent", objOfR [("reasoningText", objOfR
          ([("text", .str s)] ++ if sig = [] then [] else [("signature", .str (strOf sig))]))])]))
      | _ => pure none
    | .artifact, some g =>
      match g.toList with
      | 'r' :: d => pure (some (objOfR [("reasoningContent", objOfR [("redactedContent", .str (strOf d))])]))
      | 'j' :: t => pure (readCharsR t)
      | _ => pure none
    | _, _ => pure none
  pure (match b with
    | some b => b :: (if y.cacheBreakpoint then [cachePointR] else [])
    | none => [])

theorem blocksR_eq : @_root_.Spec.Converse.blocksR = @_root_.Spec.Converse.blocks := by
  first
  | (delta _root_.Spec.Converse.blocksR; (try simp only [Spec.Converse.bytesSourceR_eq, Spec.Converse.cachePointR_eq, Spec.Converse.imageR_eq, Spec.Converse.resultItemR_eq, Spec.Json.arrOfR_eq, Spec.blankR_eq, Spec.Json.objOfR_eq, Spec.readCharsR_eq]); (try rfl); done)
  | (delta _root_.Spec.Converse.blocksR _root_.Spec.Converse.blocks; (try simp only [Spec.Converse.bytesSourceR_eq, Spec.Converse.cachePointR_eq, Spec.Converse.imageR_eq, Spec.Converse.resultItemR_eq, Spec.Json.arrOfR_eq, Spec.blankR_eq, Spec.Json.objOfR_eq, Spec.readCharsR_eq]); (try rfl); done)
  | (delta _root_.Spec.Converse.blocksR _root_.Spec.Converse.blocksR._f _root_.Spec.Converse.blocks _root_.Spec.Converse.blocks._f; (try simp only [Spec.Converse.bytesSourceR_eq, Spec.Converse.cachePointR_eq, Spec.Converse.imageR_eq, Spec.Converse.resultItemR_eq, Spec.Json.arrOfR_eq, Spec.blankR_eq, Spec.Json.objOfR_eq, Spec.readCharsR_eq]); (try rfl); done)
  | (delta _root_.Spec.Converse.blocksR _root_.Spec.Converse.blocksR._unary _root_.Spec.Converse.blocks _root_.Spec.Converse.blocks._unary; (try simp only [Spec.Converse.bytesSourceR_eq, Spec.Converse.cachePointR_eq, Spec.Converse.imageR_eq, Spec.Converse.resultItemR_eq, Spec.Json.arrOfR_eq, Spec.blankR_eq, Spec.Json.objOfR_eq, Spec.readCharsR_eq]); (try rfl); done)

def toolChoiceR : ToolChoice → Option Json
  | .auto => some (objOfR [("auto", objOfR [])])
  | .required => some (objOfR [("any", objOfR [])])
  | .named n => some (objOfR [("tool", objOfR [("name", .str n)])])
  | .none => none

theorem toolChoiceR_eq : @_root_.Spec.Converse.toolChoiceR = @_root_.Spec.Converse.toolChoice := by
  first
  | (delta _root_.Spec.Converse.toolChoiceR; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Converse.toolChoiceR _root_.Spec.Converse.toolChoice; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Converse.toolChoiceR _root_.Spec.Converse.toolChoiceR._f _root_.Spec.Converse.toolChoice _root_.Spec.Converse.toolChoice._f; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Converse.toolChoiceR _root_.Spec.Converse.toolChoiceR._unary _root_.Spec.Converse.toolChoice _root_.Spec.Converse.toolChoice._unary; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)

def toolJsonR (t : Tool) : Json :=
  objOfR [("toolSpec", objOfR ([("name", .str t.name)]
    ++ (if t.description = "" then [] else [("description", .str t.description)])
    ++ [("inputSchema", objOfR [("json", t.inputSchema)])] ++ strictMember t.strict))]

theorem toolJsonR_eq : @_root_.Spec.Converse.toolJsonR = @_root_.Spec.Converse.toolJson := by
  first
  | (delta _root_.Spec.Converse.toolJsonR; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Converse.toolJsonR _root_.Spec.Converse.toolJson; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Converse.toolJsonR _root_.Spec.Converse.toolJsonR._f _root_.Spec.Converse.toolJson _root_.Spec.Converse.toolJson._f; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Converse.toolJsonR _root_.Spec.Converse.toolJsonR._unary _root_.Spec.Converse.toolJson _root_.Spec.Converse.toolJson._unary; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)

def encodeR (x : Ctx) : Except Reject NativeRequest := do
  if x.s.effort != .none then unsupported "a reasoning effort" (some (.setting "reasoning_effort"))
  let tools := x.tools
  if !tools.isEmpty && x.s.toolChoice == .none then unsupported "tool choice none" (some (.setting "tool_choice"))
  if !tools.isEmpty && !x.s.parallelToolCalls then
    unsupported "a limit of one tool call per turn" (some (.setting "parallel_tool_calls"))
  let system ← (indexedR x.system).mapM fun (j, y) =>
    match y.common with
    | .text t => pure (if blankR t then [] else
        [objOfR [("text", .str t)]] ++ if y.cacheBreakpoint then [cachePointR] else [])
    | _ => unsupported "a top system prompt that is not text" (some (.system j))
  let messages ← x.turns.mapM fun (k, t) =>
    if t.role.isSystem then unsupported "a mid-conversation system message" (some (.turn k))
    else do
      let bs ← (indexedR t.parts).mapM fun (j, y) => blocksR x k j y
      pure (roleName t.role, bs.flatten)
  let messages := ((messages.filter (!·.2.isEmpty)).foldr join []).map fun (r, bs) =>
    objOfR [("role", .str r), ("content", arrOfR bs)]
  let inference := (match x.s.maxOutputTokens with | some n => [("maxTokens", nat n)] | none => [])
    ++ (match x.s.temperature with | some d => [("temperature", dec d)] | none => [])
    ++ (match x.s.topP with | some d => [("topP", dec d)] | none => [])
    ++ (if x.s.stopSequences.isEmpty then [] else [("stopSequences", arrOfR (x.s.stopSequences.map Json.str))])
  pure ⟨"/model/" ++ x.p.model ++ (if x.s.stream then "/converse-stream" else "/converse"), [],
    objOfR ((if system.flatten.isEmpty then [] else [("system", arrOfR system.flatten)])
      ++ [("messages", arrOfR messages)]
      ++ (if tools.isEmpty then [] else [("toolConfig", objOfR ([("tools", arrOfR (tools.map toolJsonR))]
            ++ ((toolChoiceR x.s.toolChoice).map fun j => ("toolChoice", j)).toList))])
      ++ (if inference.isEmpty then [] else [("inferenceConfig", objOfR inference)]))⟩

theorem encodeR_eq : @_root_.Spec.Converse.encodeR = @_root_.Spec.Converse.encode := by
  first
  | (delta _root_.Spec.Converse.encodeR; (try simp only [Spec.Converse.blocksR_eq, Spec.Converse.cachePointR_eq, Spec.Converse.toolChoiceR_eq, Spec.Converse.toolJsonR_eq, Spec.Json.arrOfR_eq, Spec.blankR_eq, Spec.Json.objOfR_eq, Spec.indexedR_eq]); (try rfl); done)
  | (delta _root_.Spec.Converse.encodeR _root_.Spec.Converse.encode; (try simp only [Spec.Converse.blocksR_eq, Spec.Converse.cachePointR_eq, Spec.Converse.toolChoiceR_eq, Spec.Converse.toolJsonR_eq, Spec.Json.arrOfR_eq, Spec.blankR_eq, Spec.Json.objOfR_eq, Spec.indexedR_eq]); (try rfl); done)
  | (delta _root_.Spec.Converse.encodeR _root_.Spec.Converse.encodeR._f _root_.Spec.Converse.encode _root_.Spec.Converse.encode._f; (try simp only [Spec.Converse.blocksR_eq, Spec.Converse.cachePointR_eq, Spec.Converse.toolChoiceR_eq, Spec.Converse.toolJsonR_eq, Spec.Json.arrOfR_eq, Spec.blankR_eq, Spec.Json.objOfR_eq, Spec.indexedR_eq]); (try rfl); done)
  | (delta _root_.Spec.Converse.encodeR _root_.Spec.Converse.encodeR._unary _root_.Spec.Converse.encode _root_.Spec.Converse.encode._unary; (try simp only [Spec.Converse.blocksR_eq, Spec.Converse.cachePointR_eq, Spec.Converse.toolChoiceR_eq, Spec.Converse.toolJsonR_eq, Spec.Json.arrOfR_eq, Spec.blankR_eq, Spec.Json.objOfR_eq, Spec.indexedR_eq]); (try rfl); done)

def partR (tag : Tag) (b : Json) : Option Part :=
  match b.getStr "text", b.getObj "toolUse", b.field? "reasoningContent" with
  | some s, _, _ => some ⟨.text s, none, false⟩
  | none, some _, _ => do
    let u ← b.field? "toolUse"
    pure ⟨.toolCall (← u.getStr "toolUseId") (← u.getStr "name") (← u.getObj "input"), none, false⟩
  | none, none, some rc =>
    match rc.field? "reasoningText", rc.getStr "redactedContent" with
    | some rt, _ => do
      let t ← rt.getStr "text"
      pure ⟨.reasoning t, some ⟨tag, "s" ++ (rt.getStr "signature").getD ""⟩, false⟩
    | none, some d => some ⟨.artifact, some ⟨tag, "r" ++ d⟩, false⟩
    | none, none => none
  | none, none, none => some ⟨.artifact, some ⟨tag, "j" ++ b.compactR⟩, false⟩

theorem partR_eq : @_root_.Spec.Converse.partR = @_root_.Spec.Converse.part := by
  first
  | (delta _root_.Spec.Converse.partR; (try simp only [Spec.Json.compactR_eq]); (try rfl); done)
  | (delta _root_.Spec.Converse.partR _root_.Spec.Converse.part; (try simp only [Spec.Json.compactR_eq]); (try rfl); done)
  | (delta _root_.Spec.Converse.partR _root_.Spec.Converse.partR._f _root_.Spec.Converse.part _root_.Spec.Converse.part._f; (try simp only [Spec.Json.compactR_eq]); (try rfl); done)
  | (delta _root_.Spec.Converse.partR _root_.Spec.Converse.partR._unary _root_.Spec.Converse.part _root_.Spec.Converse.part._unary; (try simp only [Spec.Json.compactR_eq]); (try rfl); done)

def classifyR : NativeError → ErrorClass := classifyWithR awsTable

theorem classifyR_eq : @_root_.Spec.Converse.classifyR = @_root_.Spec.Converse.classify := by
  first
  | (delta _root_.Spec.Converse.classifyR; (try simp only [Spec.classifyWithR_eq]); (try rfl); done)
  | (delta _root_.Spec.Converse.classifyR _root_.Spec.Converse.classify; (try simp only [Spec.classifyWithR_eq]); (try rfl); done)
  | (delta _root_.Spec.Converse.classifyR _root_.Spec.Converse.classifyR._f _root_.Spec.Converse.classify _root_.Spec.Converse.classify._f; (try simp only [Spec.classifyWithR_eq]); (try rfl); done)
  | (delta _root_.Spec.Converse.classifyR _root_.Spec.Converse.classifyR._unary _root_.Spec.Converse.classify _root_.Spec.Converse.classify._unary; (try simp only [Spec.classifyWithR_eq]); (try rfl); done)

def decodeR (m : Module) (r : Json) : Except Fail Reply :=
  match r.getStr "stopReason" with
  | some "guardrail_intervened" => .ok (.refused .policy (some "guardrail_intervened"))
  | some "content_filtered" => .ok (.refused .policy (some "content_filtered"))
  | some sr =>
    match ((r.path ["output", "message", "content"]).bind items?R).bind (·.mapM (partR (sealTag m))) with
    | some ps => .ok (.turn ⟨.assistant, ps⟩ (stopReason sr) (usage r))
    | none => .error (.malformed "output.message.content")
  | none => .error (.malformed "a response without stopReason")

theorem decodeR_eq : @_root_.Spec.Converse.decodeR = @_root_.Spec.Converse.decode := by
  first
  | (delta _root_.Spec.Converse.decodeR; (try simp only [Spec.Converse.partR_eq, Spec.Json.items?R_eq]); (try rfl); done)
  | (delta _root_.Spec.Converse.decodeR _root_.Spec.Converse.decode; (try simp only [Spec.Converse.partR_eq, Spec.Json.items?R_eq]); (try rfl); done)
  | (delta _root_.Spec.Converse.decodeR _root_.Spec.Converse.decodeR._f _root_.Spec.Converse.decode _root_.Spec.Converse.decode._f; (try simp only [Spec.Converse.partR_eq, Spec.Json.items?R_eq]); (try rfl); done)
  | (delta _root_.Spec.Converse.decodeR _root_.Spec.Converse.decodeR._unary _root_.Spec.Converse.decode _root_.Spec.Converse.decode._unary; (try simp only [Spec.Converse.partR_eq, Spec.Json.items?R_eq]); (try rfl); done)

def SBlock.jsonR : SBlock → Json
  | .text s => objOfR [("text", .str s)]
  | .tool i n x => objOfR [("toolUse", objOfR [("toolUseId", .str i), ("name", .str n), ("input", .obj (argsObjectR x))])]
  | .reasoning t g => objOfR [("reasoningContent", objOfR [("reasoningText", objOfR
      ([("text", .str t)] ++ if g = "" then [] else [("signature", .str g)]))])]
  | .redacted d => objOfR [("reasoningContent", objOfR [("redactedContent", .str d)])]

theorem SBlock.jsonR_eq : @_root_.Spec.Converse.SBlock.jsonR = @_root_.Spec.Converse.SBlock.json := by
  first
  | (delta _root_.Spec.Converse.SBlock.jsonR; (try simp only [Spec.Json.objOfR_eq, Spec.argsObjectR_eq]); (try rfl); done)
  | (delta _root_.Spec.Converse.SBlock.jsonR _root_.Spec.Converse.SBlock.json; (try simp only [Spec.Json.objOfR_eq, Spec.argsObjectR_eq]); (try rfl); done)
  | (delta _root_.Spec.Converse.SBlock.jsonR _root_.Spec.Converse.SBlock.jsonR._f _root_.Spec.Converse.SBlock.json _root_.Spec.Converse.SBlock.json._f; (try simp only [Spec.Json.objOfR_eq, Spec.argsObjectR_eq]); (try rfl); done)
  | (delta _root_.Spec.Converse.SBlock.jsonR _root_.Spec.Converse.SBlock.jsonR._unary _root_.Spec.Converse.SBlock.json _root_.Spec.Converse.SBlock.json._unary; (try simp only [Spec.Json.objOfR_eq, Spec.argsObjectR_eq]); (try rfl); done)

def stepR (m : Module) (a : _root_.Spec.Converse.Acc) (e : Json) : Except Fail _root_.Spec.Converse.Acc :=
  match e.field? "contentBlockStart", e.field? "contentBlockDelta", e.field? "messageStop", e.field? "metadata" with
  | some s, _, _, _ =>
    match s.getNat "contentBlockIndex", (s.path ["start", "toolUse"]) with
    | some i, some u =>
      match u.getStr "toolUseId", u.getStr "name" with
      | some id, some n =>
        if i = a.blocks.length then .ok { a with blocks := a.blocks ++ [.tool id n ""] }
        else .error (.malformed "a content block out of order")
      | _, _ => .error (.malformed "contentBlockStart")
    | _, _ => .ok a
  | none, some d, _, _ =>
    match d.getNat "contentBlockIndex", d.field? "delta" with
    | some i, some dl =>
      if i < a.blocks.length then
        match Anthropic.updateAtR (fun b => SBlock.add dl (some b)) a.blocks i with
        | some bs => .ok { a with blocks := bs }
        | none => .error (.malformed "contentBlockDelta")
      else if i = a.blocks.length then
        match SBlock.add dl none with
        | some b => .ok { a with blocks := a.blocks ++ [b] }
        | none => .error (.malformed "contentBlockDelta")
      else .error (.malformed "a content block out of order")
    | _, _ => .error (.malformed "contentBlockDelta")
  | none, none, some m, _ => .ok { a with stop := (m.getStr "stopReason").or (some "") }
  | none, none, none, some m => .ok { a with usage := (m.field? "usage").or a.usage }
  | none, none, none, none => .ok a

theorem stepR_eq : @_root_.Spec.Converse.stepR = @_root_.Spec.Converse.step := by
  first
  | (delta _root_.Spec.Converse.stepR; (try simp only [Spec.Anthropic.updateAtR_eq]); (try rfl); done)
  | (delta _root_.Spec.Converse.stepR _root_.Spec.Converse.step; (try simp only [Spec.Anthropic.updateAtR_eq]); (try rfl); done)
  | (delta _root_.Spec.Converse.stepR _root_.Spec.Converse.stepR._f _root_.Spec.Converse.step _root_.Spec.Converse.step._f; (try simp only [Spec.Anthropic.updateAtR_eq]); (try rfl); done)
  | (delta _root_.Spec.Converse.stepR _root_.Spec.Converse.stepR._unary _root_.Spec.Converse.step _root_.Spec.Converse.step._unary; (try simp only [Spec.Anthropic.updateAtR_eq]); (try rfl); done)

def assembleR (m : Module) (events : List Json) : Except Fail Json := do
  let a ← events.foldlM (stepR m) ⟨[], none, none⟩
  match a.stop with
  | none => .error .interrupted
  | some sr =>
    pure (objOfR ([("output", objOfR [("message", objOfR [("role", .str "assistant"),
        ("content", arrOfR (a.blocks.map SBlock.jsonR))])]),
      ("stopReason", .str sr)] ++ (match a.usage with | some u => [("usage", u)] | none => [])))

theorem assembleR_eq : @_root_.Spec.Converse.assembleR = @_root_.Spec.Converse.assemble := by
  first
  | (delta _root_.Spec.Converse.assembleR; (try simp only [Spec.Converse.SBlock.jsonR_eq, Spec.Converse.stepR_eq, Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Converse.assembleR _root_.Spec.Converse.assemble; (try simp only [Spec.Converse.SBlock.jsonR_eq, Spec.Converse.stepR_eq, Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Converse.assembleR _root_.Spec.Converse.assembleR._f _root_.Spec.Converse.assemble _root_.Spec.Converse.assemble._f; (try simp only [Spec.Converse.SBlock.jsonR_eq, Spec.Converse.stepR_eq, Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Converse.assembleR _root_.Spec.Converse.assembleR._unary _root_.Spec.Converse.assemble _root_.Spec.Converse.assemble._unary; (try simp only [Spec.Converse.SBlock.jsonR_eq, Spec.Converse.stepR_eq, Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)

def eventsR (m : Module) : StreamInput → Except Fail (List Json)
  | .events fs => fs.mapM fun f =>
    match frameError f with
    | some e => .error (.native (classifyR e) e)
    | none => .ok (objOfR [((header f.headers ":event-type").getD "", f.payload)])
  | .text _ => .error (.malformed "a text stream where an AWS event-stream was expected")

theorem eventsR_eq : @_root_.Spec.Converse.eventsR = @_root_.Spec.Converse.events := by
  first
  | (delta _root_.Spec.Converse.eventsR; (try simp only [Spec.Converse.classifyR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Converse.eventsR _root_.Spec.Converse.events; (try simp only [Spec.Converse.classifyR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Converse.eventsR _root_.Spec.Converse.eventsR._f _root_.Spec.Converse.events _root_.Spec.Converse.events._f; (try simp only [Spec.Converse.classifyR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Converse.eventsR _root_.Spec.Converse.eventsR._unary _root_.Spec.Converse.events _root_.Spec.Converse.events._unary; (try simp only [Spec.Converse.classifyR_eq, Spec.Json.objOfR_eq]); (try rfl); done)

def wireR : Wire := { encode := _root_.Spec.Converse.encodeR, decode := _root_.Spec.Converse.decodeR, events := eventsR, assemble := assembleR, classify := classifyR, idOk }

theorem wireR_eq : @_root_.Spec.Converse.wireR = @_root_.Spec.Converse.wire := by
  first
  | (delta _root_.Spec.Converse.wireR; (try simp only [Spec.Converse.assembleR_eq, Spec.Converse.classifyR_eq, Spec.Converse.decodeR_eq, Spec.Converse.encodeR_eq, Spec.Converse.eventsR_eq]); (try rfl); done)
  | (delta _root_.Spec.Converse.wireR _root_.Spec.Converse.wire; (try simp only [Spec.Converse.assembleR_eq, Spec.Converse.classifyR_eq, Spec.Converse.decodeR_eq, Spec.Converse.encodeR_eq, Spec.Converse.eventsR_eq]); (try rfl); done)
  | (delta _root_.Spec.Converse.wireR _root_.Spec.Converse.wireR._f _root_.Spec.Converse.wire _root_.Spec.Converse.wire._f; (try simp only [Spec.Converse.assembleR_eq, Spec.Converse.classifyR_eq, Spec.Converse.decodeR_eq, Spec.Converse.encodeR_eq, Spec.Converse.eventsR_eq]); (try rfl); done)
  | (delta _root_.Spec.Converse.wireR _root_.Spec.Converse.wireR._unary _root_.Spec.Converse.wire _root_.Spec.Converse.wire._unary; (try simp only [Spec.Converse.assembleR_eq, Spec.Converse.classifyR_eq, Spec.Converse.decodeR_eq, Spec.Converse.encodeR_eq, Spec.Converse.eventsR_eq]); (try rfl); done)

end Spec.Converse
