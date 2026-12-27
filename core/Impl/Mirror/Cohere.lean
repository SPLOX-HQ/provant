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

/-
Impl.Mirror.Cohere: the definitions of Spec.Cohere that reach a recursion whose depth grows with the
input, written again on loops. Each `f` is here as `fR`, which calls the R versions (the loops
themselves are in Impl/Prim and Impl/PrimI), and `fR_eq : @fR = @f` proves the two equal. Maintained
by hand: a change of `f` needs the same change here, and the proof fails until it is made.
-/

namespace Spec.Cohere

open Json

def textItemR (s : String) : Json := objOfR [("type", .str "text"), ("text", .str s)]

theorem textItemR_eq : @_root_.Spec.Cohere.textItemR = @_root_.Spec.Cohere.textItem := by
  first
  | (delta _root_.Spec.Cohere.textItemR; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Cohere.textItemR _root_.Spec.Cohere.textItem; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Cohere.textItemR _root_.Spec.Cohere.textItemR._f _root_.Spec.Cohere.textItem _root_.Spec.Cohere.textItem._f; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Cohere.textItemR _root_.Spec.Cohere.textItemR._unary _root_.Spec.Cohere.textItem _root_.Spec.Cohere.textItem._unary; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)

def userContentR (k j : Nat) (x : Part) : Except Reject Json :=
  match x.common with
  | .text s => pure (textItemR s)
  | .image m => pure (objOfR [("type", .str "image_url"), ("image_url", objOfR [("url", .str m.uri)])])
  | .file .. => unsupported "a file" (some (.part k j))
  | _ => invalid "a part a user message cannot hold" (some (.part k j))

theorem userContentR_eq : @_root_.Spec.Cohere.userContentR = @_root_.Spec.Cohere.userContent := by
  first
  | (delta _root_.Spec.Cohere.userContentR; (try simp only [Spec.Cohere.textItemR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Cohere.userContentR _root_.Spec.Cohere.userContent; (try simp only [Spec.Cohere.textItemR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Cohere.userContentR _root_.Spec.Cohere.userContentR._f _root_.Spec.Cohere.userContent _root_.Spec.Cohere.userContent._f; (try simp only [Spec.Cohere.textItemR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Cohere.userContentR _root_.Spec.Cohere.userContentR._unary _root_.Spec.Cohere.userContent _root_.Spec.Cohere.userContent._unary; (try simp only [Spec.Cohere.textItemR_eq, Spec.Json.objOfR_eq]); (try rfl); done)

def userMessageR (run : List Json) : List Json :=
  if run.isEmpty then [] else [objOfR [("role", .str "user"), ("content", arrOfR run.reverse)]]

theorem userMessageR_eq : @_root_.Spec.Cohere.userMessageR = @_root_.Spec.Cohere.userMessage := by
  first
  | (delta _root_.Spec.Cohere.userMessageR; (try simp only [Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Cohere.userMessageR _root_.Spec.Cohere.userMessage; (try simp only [Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Cohere.userMessageR _root_.Spec.Cohere.userMessageR._f _root_.Spec.Cohere.userMessage _root_.Spec.Cohere.userMessage._f; (try simp only [Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Cohere.userMessageR _root_.Spec.Cohere.userMessageR._unary _root_.Spec.Cohere.userMessage _root_.Spec.Cohere.userMessage._unary; (try simp only [Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)

def assistantMessageR (x : Ctx) (k : Nat) (t : Turn) : Except Reject Json := do
  let items ← (indexedR t.parts).mapM fun (j, y) =>
    match y.common, own y with
    | .text s, _ => pure ([textItemR s], [], [])
    | .reasoning s, some "t" => pure ([objOfR [("type", .str "thinking"), ("thinking", .str s)]], [], [])
    | .reasoning s, some "p" => pure ([], [s], [])
    | .toolCall id n a, _ => pure ([], [], [Chat.callJsonR id n a])
    | .reasoning _, _ | .artifact, _ => pure ([], [], [])
    | _, _ => unsupported "an attachment or tool result in an assistant turn" (some (.part k j))
  let content := items.flatMap (·.1)
  let plan := String.join (items.flatMap (·.2.1))
  let calls := items.flatMap (·.2.2)
  pure (objOfR ([("role", .str "assistant")]
    ++ (if content.isEmpty then [] else [("content", arrOfR content)])
    ++ (if plan = "" then [] else [("tool_plan", .str plan)])
    ++ (if calls.isEmpty then [] else [("tool_calls", arrOfR calls)])))

theorem assistantMessageR_eq : @_root_.Spec.Cohere.assistantMessageR = @_root_.Spec.Cohere.assistantMessage := by
  first
  | (delta _root_.Spec.Cohere.assistantMessageR; (try simp only [Spec.Chat.callJsonR_eq, Spec.Cohere.textItemR_eq, Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq, Spec.indexedR_eq]); (try rfl); done)
  | (delta _root_.Spec.Cohere.assistantMessageR _root_.Spec.Cohere.assistantMessage; (try simp only [Spec.Chat.callJsonR_eq, Spec.Cohere.textItemR_eq, Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq, Spec.indexedR_eq]); (try rfl); done)
  | (delta _root_.Spec.Cohere.assistantMessageR _root_.Spec.Cohere.assistantMessageR._f _root_.Spec.Cohere.assistantMessage _root_.Spec.Cohere.assistantMessage._f; (try simp only [Spec.Chat.callJsonR_eq, Spec.Cohere.textItemR_eq, Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq, Spec.indexedR_eq]); (try rfl); done)
  | (delta _root_.Spec.Cohere.assistantMessageR _root_.Spec.Cohere.assistantMessageR._unary _root_.Spec.Cohere.assistantMessage _root_.Spec.Cohere.assistantMessage._unary; (try simp only [Spec.Chat.callJsonR_eq, Spec.Cohere.textItemR_eq, Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq, Spec.indexedR_eq]); (try rfl); done)

def extraR (s : Settings) : List (String × Json) :=
  (match s.seed with | some n => [("seed", Json.num n 0)] | none => [])
  ++ (match s.presencePenalty with | some d => [("presence_penalty", dec d)] | none => [])
  ++ (match s.frequencyPenalty with | some d => [("frequency_penalty", dec d)] | none => [])
  ++ (match jsonFormat s with
      | some _ => [("response_format", objOfR ([("type", .str "json_object")]
          ++ ((formatSchema s).map fun j => ("json_schema", j)).toList))]
      | none => [])

theorem extraR_eq : @_root_.Spec.Cohere.extraR = @_root_.Spec.Cohere.extra := by
  first
  | (delta _root_.Spec.Cohere.extraR; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Cohere.extraR _root_.Spec.Cohere.extra; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Cohere.extraR _root_.Spec.Cohere.extraR._f _root_.Spec.Cohere.extra _root_.Spec.Cohere.extra._f; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Cohere.extraR _root_.Spec.Cohere.extraR._unary _root_.Spec.Cohere.extra _root_.Spec.Cohere.extra._unary; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)

def classifyR : NativeError → ErrorClass := classifyWithR openaiTable

theorem classifyR_eq : @_root_.Spec.Cohere.classifyR = @_root_.Spec.Cohere.classify := by
  first
  | (delta _root_.Spec.Cohere.classifyR; (try simp only [Spec.classifyWithR_eq]); (try rfl); done)
  | (delta _root_.Spec.Cohere.classifyR _root_.Spec.Cohere.classify; (try simp only [Spec.classifyWithR_eq]); (try rfl); done)
  | (delta _root_.Spec.Cohere.classifyR _root_.Spec.Cohere.classifyR._f _root_.Spec.Cohere.classify _root_.Spec.Cohere.classify._f; (try simp only [Spec.classifyWithR_eq]); (try rfl); done)
  | (delta _root_.Spec.Cohere.classifyR _root_.Spec.Cohere.classifyR._unary _root_.Spec.Cohere.classify _root_.Spec.Cohere.classify._unary; (try simp only [Spec.classifyWithR_eq]); (try rfl); done)

def decodeR (m : Module) (r : Json) : Except Fail Reply :=
  match r.getStr "finish_reason", r.field? "message" with
  | some "ERROR_TOXIC", _ => .ok (.refused .policy (some "ERROR_TOXIC"))
  | some fr, some msg =>
    let tag := sealTag m
    let content := ((msg.getArrR "content").getD []).filterMap fun i =>
      match i.getStr "type" with
      | some "thinking" => (i.getStr "thinking").map fun s => ⟨.reasoning s, some ⟨tag, "t"⟩, false⟩
      | some "text" => (i.getStr "text").map fun s => ⟨.text s, none, false⟩
      | _ => none
    let plan := ((msg.getStr "tool_plan").map fun s => [⟨.reasoning s, some ⟨tag, "p"⟩, false⟩]).getD []
    match ((msg.getArrR "tool_calls").getD []).mapM Chat.toolCallR with
    | none => .error (.malformed "a tool call without id, name or arguments")
    | some calls =>
      let ps : List Part := content ++ plan ++ calls
      .ok (.turn ⟨.assistant, ps⟩ (stopReason (!calls.isEmpty) fr) (usage r))
  | _, _ => if (r.getStr "message").isSome then .error (Fail.inBand classifyR r)
            else .error (.malformed "a response without message and finish_reason")

theorem decodeR_eq : @_root_.Spec.Cohere.decodeR = @_root_.Spec.Cohere.decode := by
  first
  | (delta _root_.Spec.Cohere.decodeR; (try simp only [Spec.Chat.toolCallR_eq, Spec.Cohere.classifyR_eq, Spec.Json.getArrR_eq]); (try rfl); done)
  | (delta _root_.Spec.Cohere.decodeR _root_.Spec.Cohere.decode; (try simp only [Spec.Chat.toolCallR_eq, Spec.Cohere.classifyR_eq, Spec.Json.getArrR_eq]); (try rfl); done)
  | (delta _root_.Spec.Cohere.decodeR _root_.Spec.Cohere.decodeR._f _root_.Spec.Cohere.decode _root_.Spec.Cohere.decode._f; (try simp only [Spec.Chat.toolCallR_eq, Spec.Cohere.classifyR_eq, Spec.Json.getArrR_eq]); (try rfl); done)
  | (delta _root_.Spec.Cohere.decodeR _root_.Spec.Cohere.decodeR._unary _root_.Spec.Cohere.decode _root_.Spec.Cohere.decode._unary; (try simp only [Spec.Chat.toolCallR_eq, Spec.Cohere.classifyR_eq, Spec.Json.getArrR_eq]); (try rfl); done)

def stepR (m : Module) (a : _root_.Spec.Cohere.Acc) (e : Json) : Except Fail _root_.Spec.Cohere.Acc :=
  let c := (e.path ["delta", "message", "content"]).getD (objOfR [])
  let tc := (e.path ["delta", "message", "tool_calls"]).getD (objOfR [])
  match e.getStr "type" with
  | some "content-start" =>
    let kind := if (c.getStr "thinking").isSome then "thinking" else "text"
    .ok { a with content := a.content ++ [objOfR [("type", .str kind), (kind, .str ((c.getStr kind).getD ""))]] }
  | some "content-delta" =>
    match a.content.getLast? with
    | some last =>
      let kind := (last.getStr "type").getD "text"
      .ok { a with content := a.content.dropLast ++ [setMemberR kind (.str ((last.getStr kind).getD "" ++ (c.getStr kind).getD "")) last] }
    | none => .error (.malformed "content-delta before content-start")
  | some "tool-plan-delta" => .ok { a with plan := a.plan ++ ((e.path ["delta", "message", "tool_plan"]).bind str?).getD "" }
  | some "tool-call-start" =>
    .ok { a with calls := a.calls ++ [⟨(tc.getStr "id").getD "", ((tc.path ["function", "name"]).bind str?).getD "",
                                       ((tc.path ["function", "arguments"]).bind str?).getD ""⟩] }
  | some "tool-call-delta" =>
    match a.calls.getLast? with
    | some last => .ok { a with calls := a.calls.dropLast ++
        [{ last with args := last.args ++ ((tc.path ["function", "arguments"]).bind str?).getD "" }] }
    | none => .error (.malformed "tool-call-delta before tool-call-start")
  | some "message-end" =>
    .ok { a with finish := ((e.path ["delta", "finish_reason"]).bind str?).or (some ""),
                 usage := e.path ["delta", "usage"] }
  | _ => .ok a

theorem stepR_eq : @_root_.Spec.Cohere.stepR = @_root_.Spec.Cohere.step := by
  first
  | (delta _root_.Spec.Cohere.stepR; (try simp only [Spec.Json.objOfR_eq, Spec.setMemberR_eq]); (try rfl); done)
  | (delta _root_.Spec.Cohere.stepR _root_.Spec.Cohere.step; (try simp only [Spec.Json.objOfR_eq, Spec.setMemberR_eq]); (try rfl); done)
  | (delta _root_.Spec.Cohere.stepR _root_.Spec.Cohere.stepR._f _root_.Spec.Cohere.step _root_.Spec.Cohere.step._f; (try simp only [Spec.Json.objOfR_eq, Spec.setMemberR_eq]); (try rfl); done)
  | (delta _root_.Spec.Cohere.stepR _root_.Spec.Cohere.stepR._unary _root_.Spec.Cohere.step _root_.Spec.Cohere.step._unary; (try simp only [Spec.Json.objOfR_eq, Spec.setMemberR_eq]); (try rfl); done)

def assembleR (m : Module) (events : List Json) : Except Fail Json := do
  let a ← events.foldlM (stepR m) ⟨[], "", [], none, none⟩
  match a.finish with
  | none => .error .interrupted
  | some fr =>
    pure (objOfR ([("finish_reason", .str fr), ("message", objOfR ([("role", .str "assistant"), ("content", arrOfR a.content)]
      ++ (if a.plan = "" then [] else [("tool_plan", .str a.plan)])
      ++ (if a.calls.isEmpty then [] else [("tool_calls", arrOfR (a.calls.map fun c =>
            objOfR [("id", .str c.id), ("type", .str "function"),
                   ("function", objOfR [("name", .str c.name), ("arguments", .str c.args)])]))])))]
      ++ (match a.usage with | some u => [("usage", u)] | none => [])))

theorem assembleR_eq : @_root_.Spec.Cohere.assembleR = @_root_.Spec.Cohere.assemble := by
  first
  | (delta _root_.Spec.Cohere.assembleR; (try simp only [Spec.Cohere.stepR_eq, Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Cohere.assembleR _root_.Spec.Cohere.assemble; (try simp only [Spec.Cohere.stepR_eq, Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Cohere.assembleR _root_.Spec.Cohere.assembleR._f _root_.Spec.Cohere.assemble _root_.Spec.Cohere.assemble._f; (try simp only [Spec.Cohere.stepR_eq, Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Cohere.assembleR _root_.Spec.Cohere.assembleR._unary _root_.Spec.Cohere.assemble _root_.Spec.Cohere.assemble._unary; (try simp only [Spec.Cohere.stepR_eq, Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)

end Spec.Cohere
