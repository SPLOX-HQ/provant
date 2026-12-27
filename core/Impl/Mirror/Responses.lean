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

/-
Impl.Mirror.Responses: the definitions of Spec.Responses that reach a recursion whose depth grows
with the input, written again on loops. Each `f` is here as `fR`, which calls the R versions (the
loops themselves are in Impl/Prim and Impl/PrimI), and `fR_eq : @fR = @f` proves the two equal.
Maintained by hand: a change of `f` needs the same change here, and the proof fails until it is
made.
-/

namespace Spec.Responses

open Json

def textItemR (kind s : String) : Json := objOfR [("type", .str kind), ("text", .str s)]

theorem textItemR_eq : @_root_.Spec.Responses.textItemR = @_root_.Spec.Responses.textItem := by
  first
  | (delta _root_.Spec.Responses.textItemR; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Responses.textItemR _root_.Spec.Responses.textItem; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Responses.textItemR _root_.Spec.Responses.textItemR._f _root_.Spec.Responses.textItem _root_.Spec.Responses.textItem._f; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Responses.textItemR _root_.Spec.Responses.textItemR._unary _root_.Spec.Responses.textItem _root_.Spec.Responses.textItem._unary; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)

def inputR (k j : Nat) (x : Part) : Except Reject Json :=
  match x.common with
  | .text s => pure (textItemR "input_text" s)
  | .image m => pure (objOfR [("type", .str "input_image"), ("image_url", .str m.uri)])
  | .file (.inline m d) n => pure (objOfR ([("type", .str "input_file")]
      ++ (match n with | some f => [("filename", .str f)] | none => [])
      ++ [("file_data", .str (Media.inline m d).uri)]))
  | .file (.url _ u) _ => pure (objOfR [("type", .str "input_file"), ("file_url", .str u)])
  | _ => invalid "a part a user message cannot hold" (some (.part k j))

theorem inputR_eq : @_root_.Spec.Responses.inputR = @_root_.Spec.Responses.input := by
  first
  | (delta _root_.Spec.Responses.inputR; (try simp only [Spec.Json.objOfR_eq, Spec.Responses.textItemR_eq]); (try rfl); done)
  | (delta _root_.Spec.Responses.inputR _root_.Spec.Responses.input; (try simp only [Spec.Json.objOfR_eq, Spec.Responses.textItemR_eq]); (try rfl); done)
  | (delta _root_.Spec.Responses.inputR _root_.Spec.Responses.inputR._f _root_.Spec.Responses.input _root_.Spec.Responses.input._f; (try simp only [Spec.Json.objOfR_eq, Spec.Responses.textItemR_eq]); (try rfl); done)
  | (delta _root_.Spec.Responses.inputR _root_.Spec.Responses.inputR._unary _root_.Spec.Responses.input _root_.Spec.Responses.input._unary; (try simp only [Spec.Json.objOfR_eq, Spec.Responses.textItemR_eq]); (try rfl); done)

def outputR (items : List ResultItem) : Json :=
  match items.mapM itemTextR with
  | some ts => .str ("\n".intercalate ts)
  | none => arrOfR (items.map fun
      | .text s => textItemR "input_text" s
      | .json v => textItemR "input_text" v.compactR
      | .image m => objOfR [("type", .str "input_image"), ("image_url", .str m.uri)])

theorem outputR_eq : @_root_.Spec.Responses.outputR = @_root_.Spec.Responses.output := by
  first
  | (delta _root_.Spec.Responses.outputR; (try simp only [Spec.Json.arrOfR_eq, Spec.Json.compactR_eq, Spec.Json.objOfR_eq, Spec.Responses.textItemR_eq, Spec.itemTextR_eq]); (try rfl); done)
  | (delta _root_.Spec.Responses.outputR _root_.Spec.Responses.output; (try simp only [Spec.Json.arrOfR_eq, Spec.Json.compactR_eq, Spec.Json.objOfR_eq, Spec.Responses.textItemR_eq, Spec.itemTextR_eq]); (try rfl); done)
  | (delta _root_.Spec.Responses.outputR _root_.Spec.Responses.outputR._f _root_.Spec.Responses.output _root_.Spec.Responses.output._f; (try simp only [Spec.Json.arrOfR_eq, Spec.Json.compactR_eq, Spec.Json.objOfR_eq, Spec.Responses.textItemR_eq, Spec.itemTextR_eq]); (try rfl); done)
  | (delta _root_.Spec.Responses.outputR _root_.Spec.Responses.outputR._unary _root_.Spec.Responses.output _root_.Spec.Responses.output._unary; (try simp only [Spec.Json.arrOfR_eq, Spec.Json.compactR_eq, Spec.Json.objOfR_eq, Spec.Responses.textItemR_eq, Spec.itemTextR_eq]); (try rfl); done)

def messageR (role : String) (content : List Json) : Json :=
  objOfR [("type", .str "message"), ("role", .str role), ("content", arrOfR content)]

theorem messageR_eq : @_root_.Spec.Responses.messageR = @_root_.Spec.Responses.message := by
  first
  | (delta _root_.Spec.Responses.messageR; (try simp only [Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Responses.messageR _root_.Spec.Responses.message; (try simp only [Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Responses.messageR _root_.Spec.Responses.messageR._f _root_.Spec.Responses.message _root_.Spec.Responses.message._f; (try simp only [Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Responses.messageR _root_.Spec.Responses.messageR._unary _root_.Spec.Responses.message _root_.Spec.Responses.message._unary; (try simp only [Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)

def assistantItemR (x : Ctx) (k j : Nat) (y : Part) : Except Reject (Option Json) :=
  match (own y).bind readJsonR, y.common with
  | some item, _ => pure (some item)
  | none, .text s => pure (some (objOfR [("type", .str "message"), ("role", .str "assistant"),
      ("content", arrOfR [objOfR [("type", .str "output_text"), ("text", .str s)]])]))
  | none, .toolCall id n a => pure (some (objOfR [("type", .str "function_call"), ("call_id", .str id),
      ("name", .str n), ("arguments", .str (Json.obj a).compactR)]))
  | none, .reasoning _ | none, .artifact => pure none
  | none, _ => unsupported "an attachment or tool result in an assistant turn" (some (.part k j))

theorem assistantItemR_eq : @_root_.Spec.Responses.assistantItemR = @_root_.Spec.Responses.assistantItem := by
  first
  | (delta _root_.Spec.Responses.assistantItemR; (try simp only [Spec.Json.arrOfR_eq, Spec.Json.compactR_eq, Spec.Json.objOfR_eq, Spec.readJsonR_eq]); (try rfl); done)
  | (delta _root_.Spec.Responses.assistantItemR _root_.Spec.Responses.assistantItem; (try simp only [Spec.Json.arrOfR_eq, Spec.Json.compactR_eq, Spec.Json.objOfR_eq, Spec.readJsonR_eq]); (try rfl); done)
  | (delta _root_.Spec.Responses.assistantItemR _root_.Spec.Responses.assistantItemR._f _root_.Spec.Responses.assistantItem _root_.Spec.Responses.assistantItem._f; (try simp only [Spec.Json.arrOfR_eq, Spec.Json.compactR_eq, Spec.Json.objOfR_eq, Spec.readJsonR_eq]); (try rfl); done)
  | (delta _root_.Spec.Responses.assistantItemR _root_.Spec.Responses.assistantItemR._unary _root_.Spec.Responses.assistantItem _root_.Spec.Responses.assistantItem._unary; (try simp only [Spec.Json.arrOfR_eq, Spec.Json.compactR_eq, Spec.Json.objOfR_eq, Spec.readJsonR_eq]); (try rfl); done)

def toolJsonR (strict : Bool) (t : Tool) : Json :=
  objOfR [("type", .str "function"), ("name", .str t.name), ("description", .str t.description),
         ("parameters", t.inputSchema), ("strict", .bool (t.strict.getD strict))]

theorem toolJsonR_eq : @_root_.Spec.Responses.toolJsonR = @_root_.Spec.Responses.toolJson := by
  first
  | (delta _root_.Spec.Responses.toolJsonR; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Responses.toolJsonR _root_.Spec.Responses.toolJson; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Responses.toolJsonR _root_.Spec.Responses.toolJsonR._f _root_.Spec.Responses.toolJson _root_.Spec.Responses.toolJson._f; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Responses.toolJsonR _root_.Spec.Responses.toolJsonR._unary _root_.Spec.Responses.toolJson _root_.Spec.Responses.toolJson._unary; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)

def choiceJsonR : ToolChoice → Json
  | .auto => .str "auto"
  | .none => .str "none"
  | .required => .str "required"
  | .named n => objOfR [("type", .str "function"), ("name", .str n)]

theorem choiceJsonR_eq : @_root_.Spec.Responses.choiceJsonR = @_root_.Spec.Responses.choiceJson := by
  first
  | (delta _root_.Spec.Responses.choiceJsonR; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Responses.choiceJsonR _root_.Spec.Responses.choiceJson; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Responses.choiceJsonR _root_.Spec.Responses.choiceJsonR._f _root_.Spec.Responses.choiceJson _root_.Spec.Responses.choiceJson._f; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Responses.choiceJsonR _root_.Spec.Responses.choiceJsonR._unary _root_.Spec.Responses.choiceJson _root_.Spec.Responses.choiceJson._unary; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)

def textFormatR (s : Settings) : Option Json :=
  match jsonFormat s with
  | some "json_schema" =>
    some (objOfR ([("type", .str "json_schema")]
      ++ ((s.responseFormat.bind (·.getObj "json_schema")).map Json.Members.toListR).getD []))
  | some _ => some (objOfR [("type", .str "json_object")])
  | none => none

theorem textFormatR_eq : @_root_.Spec.Responses.textFormatR = @_root_.Spec.Responses.textFormat := by
  first
  | (delta _root_.Spec.Responses.textFormatR; (try simp only [Spec.Json.Members.toListR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Responses.textFormatR _root_.Spec.Responses.textFormat; (try simp only [Spec.Json.Members.toListR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Responses.textFormatR _root_.Spec.Responses.textFormatR._f _root_.Spec.Responses.textFormat _root_.Spec.Responses.textFormat._f; (try simp only [Spec.Json.Members.toListR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Responses.textFormatR _root_.Spec.Responses.textFormatR._unary _root_.Spec.Responses.textFormat _root_.Spec.Responses.textFormat._unary; (try simp only [Spec.Json.Members.toListR_eq, Spec.Json.objOfR_eq]); (try rfl); done)

def textsR (sep : String) (j : Option Json) : String :=
  sep.intercalate (((j.bind items?R).getD []).filterMap (·.getStr "text"))

theorem textsR_eq : @_root_.Spec.Responses.textsR = @_root_.Spec.Responses.texts := by
  first
  | (delta _root_.Spec.Responses.textsR; (try simp only [Spec.Json.items?R_eq]); (try rfl); done)
  | (delta _root_.Spec.Responses.textsR _root_.Spec.Responses.texts; (try simp only [Spec.Json.items?R_eq]); (try rfl); done)
  | (delta _root_.Spec.Responses.textsR _root_.Spec.Responses.textsR._f _root_.Spec.Responses.texts _root_.Spec.Responses.texts._f; (try simp only [Spec.Json.items?R_eq]); (try rfl); done)
  | (delta _root_.Spec.Responses.textsR _root_.Spec.Responses.textsR._unary _root_.Spec.Responses.texts _root_.Spec.Responses.texts._unary; (try simp only [Spec.Json.items?R_eq]); (try rfl); done)

def itemR (tag : Tag) (j : Json) : Option Part :=
  let sealed := some ⟨tag, j.compactR⟩
  match j.getStr "type" with
  | some "reasoning" =>
    let content := textsR "" (j.field? "content")
    some ⟨.reasoning (if content = "" then textsR "\n\n" (j.field? "summary") else content), sealed, false⟩
  | some "message" => some ⟨.text (textsR "" (j.field? "content")), sealed, false⟩
  | some "function_call" => do
    pure ⟨.toolCall (← j.getStr "call_id") (← j.getStr "name") (argsObjectR (← j.getStr "arguments")), sealed, false⟩
  | _ => some ⟨.artifact, sealed, false⟩

theorem itemR_eq : @_root_.Spec.Responses.itemR = @_root_.Spec.Responses.item := by
  first
  | (delta _root_.Spec.Responses.itemR; (try simp only [Spec.Json.compactR_eq, Spec.Responses.textsR_eq, Spec.argsObjectR_eq]); (try rfl); done)
  | (delta _root_.Spec.Responses.itemR _root_.Spec.Responses.item; (try simp only [Spec.Json.compactR_eq, Spec.Responses.textsR_eq, Spec.argsObjectR_eq]); (try rfl); done)
  | (delta _root_.Spec.Responses.itemR _root_.Spec.Responses.itemR._f _root_.Spec.Responses.item _root_.Spec.Responses.item._f; (try simp only [Spec.Json.compactR_eq, Spec.Responses.textsR_eq, Spec.argsObjectR_eq]); (try rfl); done)
  | (delta _root_.Spec.Responses.itemR _root_.Spec.Responses.itemR._unary _root_.Spec.Responses.item _root_.Spec.Responses.item._unary; (try simp only [Spec.Json.compactR_eq, Spec.Responses.textsR_eq, Spec.argsObjectR_eq]); (try rfl); done)

def refusalInR (items : List Json) : Bool :=
  items.any fun i => i.getStr "type" == some "message" &&
    ((i.getArrR "content").getD []).any (·.getStr "type" == some "refusal")

theorem refusalInR_eq : @_root_.Spec.Responses.refusalInR = @_root_.Spec.Responses.refusalIn := by
  first
  | (delta _root_.Spec.Responses.refusalInR; (try simp only [Spec.Json.getArrR_eq]); (try rfl); done)
  | (delta _root_.Spec.Responses.refusalInR _root_.Spec.Responses.refusalIn; (try simp only [Spec.Json.getArrR_eq]); (try rfl); done)
  | (delta _root_.Spec.Responses.refusalInR _root_.Spec.Responses.refusalInR._f _root_.Spec.Responses.refusalIn _root_.Spec.Responses.refusalIn._f; (try simp only [Spec.Json.getArrR_eq]); (try rfl); done)
  | (delta _root_.Spec.Responses.refusalInR _root_.Spec.Responses.refusalInR._unary _root_.Spec.Responses.refusalIn _root_.Spec.Responses.refusalIn._unary; (try simp only [Spec.Json.getArrR_eq]); (try rfl); done)

def classifyR : NativeError → ErrorClass := classifyWithR openaiTable

theorem classifyR_eq : @_root_.Spec.Responses.classifyR = @_root_.Spec.Responses.classify := by
  first
  | (delta _root_.Spec.Responses.classifyR; (try simp only [Spec.classifyWithR_eq]); (try rfl); done)
  | (delta _root_.Spec.Responses.classifyR _root_.Spec.Responses.classify; (try simp only [Spec.classifyWithR_eq]); (try rfl); done)
  | (delta _root_.Spec.Responses.classifyR _root_.Spec.Responses.classifyR._f _root_.Spec.Responses.classify _root_.Spec.Responses.classify._f; (try simp only [Spec.classifyWithR_eq]); (try rfl); done)
  | (delta _root_.Spec.Responses.classifyR _root_.Spec.Responses.classifyR._unary _root_.Spec.Responses.classify _root_.Spec.Responses.classify._unary; (try simp only [Spec.classifyWithR_eq]); (try rfl); done)

def decodeR (m : Module) (r : Json) : Except Fail Reply :=
  if r.getStr "status" = some "failed" then
    .error (Fail.inBand classifyR (objOfR [("error", (r.field? "error").getD .null)])) else
  if (r.getObj "error").isSome then .error (Fail.inBand classifyR r) else
  match r.getArrR "output" with
  | none => .error (.malformed "a response without output")
  | some items =>
    let why := (r.path ["incomplete_details", "reason"]).bind str?
    if why = some "content_filter" then .ok (.refused .policy (some "content_filter")) else
    if refusalInR items then .ok (.refused .policy none) else
    match items.mapM (itemR (sealTag m)) with
    | none => .error (.malformed "a function_call without call_id, name or arguments")
    | some ps =>
      let stop := if why = some "max_output_tokens" then StopReason.maxTokens
        else if ps.any (·.common.isToolCall) then .toolUse else .endTurn
      .ok (.turn ⟨.assistant, ps⟩ stop (usage r))

theorem decodeR_eq : @_root_.Spec.Responses.decodeR = @_root_.Spec.Responses.decode := by
  first
  | (delta _root_.Spec.Responses.decodeR; (try simp only [Spec.Json.getArrR_eq, Spec.Json.objOfR_eq, Spec.Responses.classifyR_eq, Spec.Responses.itemR_eq, Spec.Responses.refusalInR_eq]); (try rfl); done)
  | (delta _root_.Spec.Responses.decodeR _root_.Spec.Responses.decode; (try simp only [Spec.Json.getArrR_eq, Spec.Json.objOfR_eq, Spec.Responses.classifyR_eq, Spec.Responses.itemR_eq, Spec.Responses.refusalInR_eq]); (try rfl); done)
  | (delta _root_.Spec.Responses.decodeR _root_.Spec.Responses.decodeR._f _root_.Spec.Responses.decode _root_.Spec.Responses.decode._f; (try simp only [Spec.Json.getArrR_eq, Spec.Json.objOfR_eq, Spec.Responses.classifyR_eq, Spec.Responses.itemR_eq, Spec.Responses.refusalInR_eq]); (try rfl); done)
  | (delta _root_.Spec.Responses.decodeR _root_.Spec.Responses.decodeR._unary _root_.Spec.Responses.decode _root_.Spec.Responses.decode._unary; (try simp only [Spec.Json.getArrR_eq, Spec.Json.objOfR_eq, Spec.Responses.classifyR_eq, Spec.Responses.itemR_eq, Spec.Responses.refusalInR_eq]); (try rfl); done)

def assembleR (m : Module) (events : List Json) : Except Fail Json :=
  match events.findSome? fun e =>
    match e.getStr "type" with
    | some "response.completed" | some "response.incomplete" => some (.ok ((e.field? "response").getD .null))
    | some "response.failed" => some (.ok ((e.field? "response").getD .null))
    | some "error" => some (.error (Fail.inBand classifyR e))
    | _ => none with
  | some r => r
  | none => .error .interrupted

theorem assembleR_eq : @_root_.Spec.Responses.assembleR = @_root_.Spec.Responses.assemble := by
  first
  | (delta _root_.Spec.Responses.assembleR; (try simp only [Spec.Responses.classifyR_eq]); (try rfl); done)
  | (delta _root_.Spec.Responses.assembleR _root_.Spec.Responses.assemble; (try simp only [Spec.Responses.classifyR_eq]); (try rfl); done)
  | (delta _root_.Spec.Responses.assembleR _root_.Spec.Responses.assembleR._f _root_.Spec.Responses.assemble _root_.Spec.Responses.assemble._f; (try simp only [Spec.Responses.classifyR_eq]); (try rfl); done)
  | (delta _root_.Spec.Responses.assembleR _root_.Spec.Responses.assembleR._unary _root_.Spec.Responses.assemble _root_.Spec.Responses.assemble._unary; (try simp only [Spec.Responses.classifyR_eq]); (try rfl); done)

end Spec.Responses
