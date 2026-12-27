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
Impl.Mirror.Chat: the definitions of Spec.Chat that reach a recursion whose depth grows with the
input, written again on loops. Each `f` is here as `fR`, which calls the R versions (the loops
themselves are in Impl/Prim and Impl/PrimI), and `fR_eq : @fR = @f` proves the two equal. Maintained
by hand: a change of `f` needs the same change here, and the proof fails until it is made.
-/

namespace Spec.Chat

open Json

def textChunkR (s : String) : Json := objOfR [("type", .str "text"), ("text", .str s)]

theorem textChunkR_eq : @_root_.Spec.Chat.textChunkR = @_root_.Spec.Chat.textChunk := by
  first
  | (delta _root_.Spec.Chat.textChunkR; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Chat.textChunkR _root_.Spec.Chat.textChunk; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Chat.textChunkR _root_.Spec.Chat.textChunkR._f _root_.Spec.Chat.textChunk _root_.Spec.Chat.textChunk._f; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Chat.textChunkR _root_.Spec.Chat.textChunkR._unary _root_.Spec.Chat.textChunk _root_.Spec.Chat.textChunk._unary; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)

def userContentR (k j : Nat) (x : Part) : Except Reject Json :=
  match x.common with
  | .text s => pure (textChunkR s)
  | .image m => pure (objOfR [("type", .str "image_url"), ("image_url", objOfR [("url", .str m.uri)])])
  | .file .. => unsupported "a file" (some (.part k j))
  | _ => invalid "a part a user message cannot hold" (some (.part k j))

theorem userContentR_eq : @_root_.Spec.Chat.userContentR = @_root_.Spec.Chat.userContent := by
  first
  | (delta _root_.Spec.Chat.userContentR; (try simp only [Spec.Chat.textChunkR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Chat.userContentR _root_.Spec.Chat.userContent; (try simp only [Spec.Chat.textChunkR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Chat.userContentR _root_.Spec.Chat.userContentR._f _root_.Spec.Chat.userContent _root_.Spec.Chat.userContent._f; (try simp only [Spec.Chat.textChunkR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Chat.userContentR _root_.Spec.Chat.userContentR._unary _root_.Spec.Chat.userContent _root_.Spec.Chat.userContent._unary; (try simp only [Spec.Chat.textChunkR_eq, Spec.Json.objOfR_eq]); (try rfl); done)

def userMessageR (run : List Json) : List Json :=
  match run.reverse with
  | [] => []
  | [c] => match c.getStr "type", c.getStr "text" with
    | some "text", some s => [objOfR [("role", .str "user"), ("content", .str s)]]
    | _, _ => [objOfR [("role", .str "user"), ("content", arrOfR [c])]]
  | cs => [objOfR [("role", .str "user"), ("content", arrOfR cs)]]

theorem userMessageR_eq : @_root_.Spec.Chat.userMessageR = @_root_.Spec.Chat.userMessage := by
  first
  | (delta _root_.Spec.Chat.userMessageR; (try simp only [Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Chat.userMessageR _root_.Spec.Chat.userMessage; (try simp only [Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Chat.userMessageR _root_.Spec.Chat.userMessageR._f _root_.Spec.Chat.userMessage _root_.Spec.Chat.userMessage._f; (try simp only [Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Chat.userMessageR _root_.Spec.Chat.userMessageR._unary _root_.Spec.Chat.userMessage _root_.Spec.Chat.userMessage._unary; (try simp only [Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)

def callJsonR (id n : String) (a : Json.Members) : Json :=
  objOfR [("id", .str id), ("type", .str "function"),
         ("function", objOfR [("name", .str n), ("arguments", .str (Json.obj a).compactR)])]

theorem callJsonR_eq : @_root_.Spec.Chat.callJsonR = @_root_.Spec.Chat.callJson := by
  first
  | (delta _root_.Spec.Chat.callJsonR; (try simp only [Spec.Json.compactR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Chat.callJsonR _root_.Spec.Chat.callJson; (try simp only [Spec.Json.compactR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Chat.callJsonR _root_.Spec.Chat.callJsonR._f _root_.Spec.Chat.callJson _root_.Spec.Chat.callJson._f; (try simp only [Spec.Json.compactR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Chat.callJsonR _root_.Spec.Chat.callJsonR._unary _root_.Spec.Chat.callJson _root_.Spec.Chat.callJson._unary; (try simp only [Spec.Json.compactR_eq, Spec.Json.objOfR_eq]); (try rfl); done)

def assistantMessageR (f : Flavor) (send : Bool) (a : Assistant) : Json :=
  let r := String.join (a.own.map (·.1))
  let blob := String.join (a.own.map (·.2))
  let has := send && !a.own.isEmpty
  let plain := fun (t : String) => if t = "" && !a.calls.isEmpty then Json.null else .str t
  let content : Json := match f with
    | .dialect .think _ => plain (if has then "<think>" ++ r ++ "</think>" ++ a.text else a.text)
    | .mistral =>
      if has then arrOfR ([objOfR [("type", .str "thinking"), ("thinking", arrOfR [textChunkR r])]]
        ++ if a.text = "" then [] else [textChunkR a.text])
      else plain a.text
    | _ => plain a.text
  let carried : List (String × Json) := match f with
    | .dialect .reasoningContent _ => if send then [("reasoning_content", .str r)] else []
    | .dialect .reasoning _ => if send then [("reasoning", .str r)] else []
    | .dialect .reasoningDetails _ =>
      if has && blob == "" && r != "" then [("reasoning", .str r)]
      else if has then [("reasoning_details", arrOfR (a.own.flatMap fun (_, g) => ((readJsonR g).bind items?R).getD []))]
      else []
    | .dialect .encryptedOnMessage _ =>
      if has then [("reasoning_content", .str r)] ++ (if blob = "" then [] else [("encrypted_content", .str blob)])
      else []
    | _ => []
  objOfR ([("role", .str "assistant"), ("content", content)] ++ carried
    ++ if a.calls.isEmpty then [] else [("tool_calls", arrOfR a.calls)])

theorem assistantMessageR_eq : @_root_.Spec.Chat.assistantMessageR = @_root_.Spec.Chat.assistantMessage := by
  first
  | (delta _root_.Spec.Chat.assistantMessageR; (try simp only [Spec.Chat.textChunkR_eq, Spec.Json.arrOfR_eq, Spec.Json.items?R_eq, Spec.Json.objOfR_eq, Spec.readJsonR_eq]); (try rfl); done)
  | (delta _root_.Spec.Chat.assistantMessageR _root_.Spec.Chat.assistantMessage; (try simp only [Spec.Chat.textChunkR_eq, Spec.Json.arrOfR_eq, Spec.Json.items?R_eq, Spec.Json.objOfR_eq, Spec.readJsonR_eq]); (try rfl); done)
  | (delta _root_.Spec.Chat.assistantMessageR _root_.Spec.Chat.assistantMessageR._f _root_.Spec.Chat.assistantMessage _root_.Spec.Chat.assistantMessage._f; (try simp only [Spec.Chat.textChunkR_eq, Spec.Json.arrOfR_eq, Spec.Json.items?R_eq, Spec.Json.objOfR_eq, Spec.readJsonR_eq]); (try rfl); done)
  | (delta _root_.Spec.Chat.assistantMessageR _root_.Spec.Chat.assistantMessageR._unary _root_.Spec.Chat.assistantMessage _root_.Spec.Chat.assistantMessage._unary; (try simp only [Spec.Chat.textChunkR_eq, Spec.Json.arrOfR_eq, Spec.Json.items?R_eq, Spec.Json.objOfR_eq, Spec.readJsonR_eq]); (try rfl); done)

def choiceJsonR (f : Flavor) : ToolChoice → Json
  | .auto => .str "auto"
  | .none => .str "none"
  | .required => .str (match f with | .mistral => "any" | _ => "required")
  | .named n => objOfR [("type", .str "function"), ("function", objOfR [("name", .str n)])]

theorem choiceJsonR_eq : @_root_.Spec.Chat.choiceJsonR = @_root_.Spec.Chat.choiceJson := by
  first
  | (delta _root_.Spec.Chat.choiceJsonR; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Chat.choiceJsonR _root_.Spec.Chat.choiceJson; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Chat.choiceJsonR _root_.Spec.Chat.choiceJsonR._f _root_.Spec.Chat.choiceJson _root_.Spec.Chat.choiceJson._f; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Chat.choiceJsonR _root_.Spec.Chat.choiceJsonR._unary _root_.Spec.Chat.choiceJson _root_.Spec.Chat.choiceJson._unary; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)

def chunksR (cs : List Json) : String × String :=
  (String.join (cs.filterMap fun c => if c.getStr "type" = some "thinking"
      then some (String.join (((c.getArrR "thinking").getD []).filterMap (·.getStr "text"))) else none),
   String.join (cs.filterMap fun c => if c.getStr "type" = some "text" then c.getStr "text" else none))

theorem chunksR_eq : @_root_.Spec.Chat.chunksR = @_root_.Spec.Chat.chunks := by
  first
  | (delta _root_.Spec.Chat.chunksR; (try simp only [Spec.Json.getArrR_eq]); (try rfl); done)
  | (delta _root_.Spec.Chat.chunksR _root_.Spec.Chat.chunks; (try simp only [Spec.Json.getArrR_eq]); (try rfl); done)
  | (delta _root_.Spec.Chat.chunksR _root_.Spec.Chat.chunksR._f _root_.Spec.Chat.chunks _root_.Spec.Chat.chunks._f; (try simp only [Spec.Json.getArrR_eq]); (try rfl); done)
  | (delta _root_.Spec.Chat.chunksR _root_.Spec.Chat.chunksR._unary _root_.Spec.Chat.chunks _root_.Spec.Chat.chunks._unary; (try simp only [Spec.Json.getArrR_eq]); (try rfl); done)

def toolCallR (j : Json) : Option Part := do
  let fn ← j.field? "function"
  pure ⟨.toolCall (← j.getStr "id") (← fn.getStr "name") (argsObjectR (← fn.getStr "arguments")), none, false⟩

theorem toolCallR_eq : @_root_.Spec.Chat.toolCallR = @_root_.Spec.Chat.toolCall := by
  first
  | (delta _root_.Spec.Chat.toolCallR; (try simp only [Spec.argsObjectR_eq]); (try rfl); done)
  | (delta _root_.Spec.Chat.toolCallR _root_.Spec.Chat.toolCall; (try simp only [Spec.argsObjectR_eq]); (try rfl); done)
  | (delta _root_.Spec.Chat.toolCallR _root_.Spec.Chat.toolCallR._f _root_.Spec.Chat.toolCall _root_.Spec.Chat.toolCall._f; (try simp only [Spec.argsObjectR_eq]); (try rfl); done)
  | (delta _root_.Spec.Chat.toolCallR _root_.Spec.Chat.toolCallR._unary _root_.Spec.Chat.toolCall _root_.Spec.Chat.toolCall._unary; (try simp only [Spec.argsObjectR_eq]); (try rfl); done)

def classifyR : NativeError → ErrorClass := classifyWithR openaiTable

theorem classifyR_eq : @_root_.Spec.Chat.classifyR = @_root_.Spec.Chat.classify := by
  first
  | (delta _root_.Spec.Chat.classifyR; (try simp only [Spec.classifyWithR_eq]); (try rfl); done)
  | (delta _root_.Spec.Chat.classifyR _root_.Spec.Chat.classify; (try simp only [Spec.classifyWithR_eq]); (try rfl); done)
  | (delta _root_.Spec.Chat.classifyR _root_.Spec.Chat.classifyR._f _root_.Spec.Chat.classify _root_.Spec.Chat.classify._f; (try simp only [Spec.classifyWithR_eq]); (try rfl); done)
  | (delta _root_.Spec.Chat.classifyR _root_.Spec.Chat.classifyR._unary _root_.Spec.Chat.classify _root_.Spec.Chat.classify._unary; (try simp only [Spec.classifyWithR_eq]); (try rfl); done)

def addCallR (calls : List Call) (d : Json) : Option (List Call) := do
  let i ← d.getNat "index"
  let fn := (d.field? "function").getD (objOfR [])
  let upd := fun (c : Call) => some { id := (d.getStr "id").getD c.id, name := (fn.getStr "name").getD c.name,
                                      args := addStr c.args (fn.getStr "arguments") }
  if i < calls.length then Anthropic.updateAtR upd calls i
  else if i = calls.length then (upd ⟨"", "", ""⟩).map (calls ++ [·])
  else none

theorem addCallR_eq : @_root_.Spec.Chat.addCallR = @_root_.Spec.Chat.addCall := by
  first
  | (delta _root_.Spec.Chat.addCallR; (try simp only [Spec.Anthropic.updateAtR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Chat.addCallR _root_.Spec.Chat.addCall; (try simp only [Spec.Anthropic.updateAtR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Chat.addCallR _root_.Spec.Chat.addCallR._f _root_.Spec.Chat.addCall _root_.Spec.Chat.addCall._f; (try simp only [Spec.Anthropic.updateAtR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Chat.addCallR _root_.Spec.Chat.addCallR._unary _root_.Spec.Chat.addCall _root_.Spec.Chat.addCall._unary; (try simp only [Spec.Anthropic.updateAtR_eq, Spec.Json.objOfR_eq]); (try rfl); done)

def stepR (m : Module) (a : _root_.Spec.Chat.Acc) (e : Json) : Except Fail _root_.Spec.Chat.Acc :=
  if e = .str "[DONE]" then .ok { a with done := true } else
  if (e.getObj "error").isSome then .error (Fail.inBand classifyR e) else
  let a := { a with usage := (e.getObj "usage").map Json.obj |>.or a.usage }
  match (e.getArrR "choices").bind List.head? with
  | none => .ok a
  | some ch =>
    let a := { a with finish := (ch.getStr "finish_reason").or a.finish }
    match ch.field? "delta" with
    | none => .ok a
    | some d =>
      let (th, tx) := match d.getArrR "content" with
        | some cs => chunksR cs
        | none => ("", (d.getStr "content").getD "")
      match ((d.getArrR "tool_calls").getD []).foldlM addCallR a.calls with
      | none => .error (.malformed "a tool call delta")
      | some calls =>
        .ok { a with content := a.content ++ tx, thinking := a.thinking ++ th,
                     reasoningContent := addStr a.reasoningContent (d.getStr "reasoning_content"),
                     reasoning := addStr a.reasoning (d.getStr "reasoning"),
                     details := a.details ++ (d.getArrR "reasoning_details").getD [],
                     encrypted := addStr a.encrypted (d.getStr "encrypted_content"),
                     refusal := addStr a.refusal (d.getStr "refusal"), calls }

theorem stepR_eq : @_root_.Spec.Chat.stepR = @_root_.Spec.Chat.step := by
  first
  | (delta _root_.Spec.Chat.stepR; (try simp only [Spec.Chat.addCallR_eq, Spec.Chat.chunksR_eq, Spec.Chat.classifyR_eq, Spec.Json.getArrR_eq]); (try rfl); done)
  | (delta _root_.Spec.Chat.stepR _root_.Spec.Chat.step; (try simp only [Spec.Chat.addCallR_eq, Spec.Chat.chunksR_eq, Spec.Chat.classifyR_eq, Spec.Json.getArrR_eq]); (try rfl); done)
  | (delta _root_.Spec.Chat.stepR _root_.Spec.Chat.stepR._f _root_.Spec.Chat.step _root_.Spec.Chat.step._f; (try simp only [Spec.Chat.addCallR_eq, Spec.Chat.chunksR_eq, Spec.Chat.classifyR_eq, Spec.Json.getArrR_eq]); (try rfl); done)
  | (delta _root_.Spec.Chat.stepR _root_.Spec.Chat.stepR._unary _root_.Spec.Chat.step _root_.Spec.Chat.step._unary; (try simp only [Spec.Chat.addCallR_eq, Spec.Chat.chunksR_eq, Spec.Chat.classifyR_eq, Spec.Json.getArrR_eq]); (try rfl); done)

def assembleR (m : Module) (events : List Json) : Except Fail Json := do
  let a ← events.foldlM (stepR m) ⟨"", "", "", "", [], "", "", [], none, none, false⟩
  if !a.done then .error .interrupted else
  let content : Json := if a.thinking = "" then .str a.content
    else arrOfR [objOfR [("type", .str "thinking"), ("thinking", arrOfR [textChunkR a.thinking])], textChunkR a.content]
  let message := objOfR ([("role", .str "assistant"), ("content", content)]
    ++ nonemptyStr "reasoning_content" a.reasoningContent ++ nonemptyStr "reasoning" a.reasoning
    ++ (if a.details.isEmpty then [] else [("reasoning_details", arrOfR a.details)])
    ++ nonemptyStr "encrypted_content" a.encrypted ++ nonemptyStr "refusal" a.refusal
    ++ (if a.calls.isEmpty then [] else [("tool_calls", arrOfR (a.calls.map fun c =>
          objOfR [("id", .str c.id), ("type", .str "function"),
                 ("function", objOfR [("name", .str c.name), ("arguments", .str c.args)])]))]))
  pure (objOfR ([("choices", arrOfR [objOfR [("message", message), ("finish_reason", (a.finish.map Json.str).getD .null)]])]
    ++ (match a.usage with | some u => [("usage", u)] | none => [])))

theorem assembleR_eq : @_root_.Spec.Chat.assembleR = @_root_.Spec.Chat.assemble := by
  first
  | (delta _root_.Spec.Chat.assembleR; (try simp only [Spec.Chat.stepR_eq, Spec.Chat.textChunkR_eq, Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Chat.assembleR _root_.Spec.Chat.assemble; (try simp only [Spec.Chat.stepR_eq, Spec.Chat.textChunkR_eq, Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Chat.assembleR _root_.Spec.Chat.assembleR._f _root_.Spec.Chat.assemble _root_.Spec.Chat.assemble._f; (try simp only [Spec.Chat.stepR_eq, Spec.Chat.textChunkR_eq, Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Chat.assembleR _root_.Spec.Chat.assembleR._unary _root_.Spec.Chat.assemble _root_.Spec.Chat.assemble._unary; (try simp only [Spec.Chat.stepR_eq, Spec.Chat.textChunkR_eq, Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)

end Spec.Chat
