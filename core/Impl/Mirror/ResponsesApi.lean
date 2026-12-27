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
Impl.Mirror.ResponsesApi: the definitions of Spec.ResponsesApi that reach a recursion whose depth
grows with the input, written again on loops. Each `f` is here as `fR`, which calls the R versions
(the loops themselves are in Impl/Prim and Impl/PrimI), and `fR_eq : @fR = @f` proves the two equal.
Maintained by hand: a change of `f` needs the same change here, and the proof fails until it is
made.
-/

namespace Spec.ResponsesApi

open Json

def textPartR (s : String) : Json := objOfR [("type", .str "text"), ("text", .str s)]

theorem textPartR_eq : @_root_.Spec.ResponsesApi.textPartR = @_root_.Spec.ResponsesApi.textPart := by
  first
  | (delta _root_.Spec.ResponsesApi.textPartR; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.ResponsesApi.textPartR _root_.Spec.ResponsesApi.textPart; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.ResponsesApi.textPartR _root_.Spec.ResponsesApi.textPartR._f _root_.Spec.ResponsesApi.textPart _root_.Spec.ResponsesApi.textPart._f; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.ResponsesApi.textPartR _root_.Spec.ResponsesApi.textPartR._unary _root_.Spec.ResponsesApi.textPart _root_.Spec.ResponsesApi.textPart._unary; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)

def partR (path : String) (j : Json) : E Json :=
  match Client.get j "type" with
  | some (.str "input_text") | some (.str "output_text") =>
    match j.getStr "text" with
    | some s => pure (textPartR s)
    | none => _root_.Spec.ResponsesApi.invalid "a text part without text" path
  | some (.str "input_image") =>
    match Client.get j "image_url" with
    | some (.str u) => pure (objOfR [("type", .str "image_url"), ("image_url", objOfR [("url", .str u)])])
    | some _ => _root_.Spec.ResponsesApi.invalid "an invalid image_url" path
    | none => cannot "an image by file id" path
  | some (.str "input_file") =>
    match Client.get j "file_data" with
    | some (.str d) =>
      pure (objOfR [("type", .str "file"), ("file", objOfR ([("file_data", .str d)]
        ++ ((j.getStr "filename").map fun n => ("filename", .str n)).toList))])
    | some _ => _root_.Spec.ResponsesApi.invalid "an invalid file_data" path
    | none => cannot "a file by id or URL" path
  | some (.str t) => cannot ("a content part of type " ++ t) path
  | _ => _root_.Spec.ResponsesApi.invalid "a content part without type" path

theorem partR_eq : @_root_.Spec.ResponsesApi.partR = @_root_.Spec.ResponsesApi.part := by
  first
  | (delta _root_.Spec.ResponsesApi.partR; (try simp only [Spec.Json.objOfR_eq, Spec.ResponsesApi.textPartR_eq]); (try rfl); done)
  | (delta _root_.Spec.ResponsesApi.partR _root_.Spec.ResponsesApi.part; (try simp only [Spec.Json.objOfR_eq, Spec.ResponsesApi.textPartR_eq]); (try rfl); done)
  | (delta _root_.Spec.ResponsesApi.partR _root_.Spec.ResponsesApi.partR._f _root_.Spec.ResponsesApi.part _root_.Spec.ResponsesApi.part._f; (try simp only [Spec.Json.objOfR_eq, Spec.ResponsesApi.textPartR_eq]); (try rfl); done)
  | (delta _root_.Spec.ResponsesApi.partR _root_.Spec.ResponsesApi.partR._unary _root_.Spec.ResponsesApi.part _root_.Spec.ResponsesApi.part._unary; (try simp only [Spec.Json.objOfR_eq, Spec.ResponsesApi.textPartR_eq]); (try rfl); done)

def contentR (path : String) : Option Json → E Json
  | some (.str s) => pure (.str s)
  | some (.arr is) => do
    let ps ← (indexedR is.toListR).mapM fun (n, x) => partR (at' path n) x
    pure (arrOfR ps)
  | some _ => _root_.Spec.ResponsesApi.invalid "a content that is neither a string nor an array" path
  | none => _root_.Spec.ResponsesApi.invalid "a message without content" path

theorem contentR_eq : @_root_.Spec.ResponsesApi.contentR = @_root_.Spec.ResponsesApi.content := by
  first
  | (delta _root_.Spec.ResponsesApi.contentR; (try simp only [Spec.Json.Items.toListR_eq, Spec.Json.arrOfR_eq, Spec.ResponsesApi.partR_eq, Spec.indexedR_eq]); (try rfl); done)
  | (delta _root_.Spec.ResponsesApi.contentR _root_.Spec.ResponsesApi.content; (try simp only [Spec.Json.Items.toListR_eq, Spec.Json.arrOfR_eq, Spec.ResponsesApi.partR_eq, Spec.indexedR_eq]); (try rfl); done)
  | (delta _root_.Spec.ResponsesApi.contentR _root_.Spec.ResponsesApi.contentR._f _root_.Spec.ResponsesApi.content _root_.Spec.ResponsesApi.content._f; (try simp only [Spec.Json.Items.toListR_eq, Spec.Json.arrOfR_eq, Spec.ResponsesApi.partR_eq, Spec.indexedR_eq]); (try rfl); done)
  | (delta _root_.Spec.ResponsesApi.contentR _root_.Spec.ResponsesApi.contentR._unary _root_.Spec.ResponsesApi.content _root_.Spec.ResponsesApi.content._unary; (try simp only [Spec.Json.Items.toListR_eq, Spec.Json.arrOfR_eq, Spec.ResponsesApi.partR_eq, Spec.indexedR_eq]); (try rfl); done)

def openBlockR (s : String) : Option Json :=
  match charsR s with
  | 'p' :: 'r' :: 'o' :: 'v' :: 'a' :: 'n' :: 't' :: ':' :: rest =>
    match Stream.Lenient.readJsonR (strOf rest) with
    | some (.obj ms) => some (.obj ms)
    | _ => none
  | _ => none

theorem openBlockR_eq : @_root_.Spec.ResponsesApi.openBlockR = @_root_.Spec.ResponsesApi.openBlock := by
  first
  | (delta _root_.Spec.ResponsesApi.openBlockR; (try simp only [Spec.charsR_eq, Spec.Stream.Lenient.readJsonR_eq]); (try rfl); done)
  | (delta _root_.Spec.ResponsesApi.openBlockR _root_.Spec.ResponsesApi.openBlock; (try simp only [Spec.charsR_eq, Spec.Stream.Lenient.readJsonR_eq]); (try rfl); done)
  | (delta _root_.Spec.ResponsesApi.openBlockR _root_.Spec.ResponsesApi.openBlockR._f _root_.Spec.ResponsesApi.openBlock _root_.Spec.ResponsesApi.openBlock._f; (try simp only [Spec.charsR_eq, Spec.Stream.Lenient.readJsonR_eq]); (try rfl); done)
  | (delta _root_.Spec.ResponsesApi.openBlockR _root_.Spec.ResponsesApi.openBlockR._unary _root_.Spec.ResponsesApi.openBlock _root_.Spec.ResponsesApi.openBlock._unary; (try simp only [Spec.charsR_eq, Spec.Stream.Lenient.readJsonR_eq]); (try rfl); done)

def itemR (k : Nat) (j : Json) : E Item :=
  let path := at' "input" k
  let req := fun (f : String) =>
    match j.getStr f with
    | some s => pure s
    | none => (_root_.Spec.ResponsesApi.invalid ("an item without " ++ f) (path ++ "." ++ f) : E String)
  match j with
  | .obj _ =>
    match Client.get j "type" with
    | none | some (.str "message") =>
      match j.getStr "role" with
      | some r =>
        if roles.contains r then do
          let c ← contentR (path ++ ".content") (Client.get j "content")
          pure (.msg r c (Client.get j "provant"))
        else _root_.Spec.ResponsesApi.invalid "a message of unknown role" (path ++ ".role")
      | none => _root_.Spec.ResponsesApi.invalid "a message without role" (path ++ ".role")
    | some (.str "function_call") => do
      let id ← req "call_id"
      let n ← req "name"
      let a ← req "arguments"
      pure (.call id n a (Client.get j "provant"))
    | some (.str "function_call_output") => do
      let id ← req "call_id"
      let c ← contentR (path ++ ".output") (Client.get j "output")
      pure (.output id c)
    | some (.str "reasoning") =>
      pure (.reasoning ((j.getStr "encrypted_content").bind openBlockR) (reasoningText j))
    | some (.str t) => cannot ("an input item of type " ++ t) path
    | some _ => _root_.Spec.ResponsesApi.invalid "an item type that is not a string" (path ++ ".type")
  | _ => _root_.Spec.ResponsesApi.invalid "an input item that is not an object" path

theorem itemR_eq : @_root_.Spec.ResponsesApi.itemR = @_root_.Spec.ResponsesApi.item := by
  first
  | (delta _root_.Spec.ResponsesApi.itemR; (try simp only [Spec.ResponsesApi.contentR_eq, Spec.ResponsesApi.openBlockR_eq]); (try rfl); done)
  | (delta _root_.Spec.ResponsesApi.itemR _root_.Spec.ResponsesApi.item; (try simp only [Spec.ResponsesApi.contentR_eq, Spec.ResponsesApi.openBlockR_eq]); (try rfl); done)
  | (delta _root_.Spec.ResponsesApi.itemR _root_.Spec.ResponsesApi.itemR._f _root_.Spec.ResponsesApi.item _root_.Spec.ResponsesApi.item._f; (try simp only [Spec.ResponsesApi.contentR_eq, Spec.ResponsesApi.openBlockR_eq]); (try rfl); done)
  | (delta _root_.Spec.ResponsesApi.itemR _root_.Spec.ResponsesApi.itemR._unary _root_.Spec.ResponsesApi.item _root_.Spec.ResponsesApi.item._unary; (try simp only [Spec.ResponsesApi.contentR_eq, Spec.ResponsesApi.openBlockR_eq]); (try rfl); done)

def partsOfR : Json → List Json
  | .str s => [textPartR s]
  | .arr is => is.toListR
  | _ => []

theorem partsOfR_eq : @_root_.Spec.ResponsesApi.partsOfR = @_root_.Spec.ResponsesApi.partsOf := by
  first
  | (delta _root_.Spec.ResponsesApi.partsOfR; (try simp only [Spec.Json.Items.toListR_eq, Spec.ResponsesApi.textPartR_eq]); (try rfl); done)
  | (delta _root_.Spec.ResponsesApi.partsOfR _root_.Spec.ResponsesApi.partsOf; (try simp only [Spec.Json.Items.toListR_eq, Spec.ResponsesApi.textPartR_eq]); (try rfl); done)
  | (delta _root_.Spec.ResponsesApi.partsOfR _root_.Spec.ResponsesApi.partsOfR._f _root_.Spec.ResponsesApi.partsOf _root_.Spec.ResponsesApi.partsOf._f; (try simp only [Spec.Json.Items.toListR_eq, Spec.ResponsesApi.textPartR_eq]); (try rfl); done)
  | (delta _root_.Spec.ResponsesApi.partsOfR _root_.Spec.ResponsesApi.partsOfR._unary _root_.Spec.ResponsesApi.partsOf _root_.Spec.ResponsesApi.partsOf._unary; (try simp only [Spec.Json.Items.toListR_eq, Spec.ResponsesApi.textPartR_eq]); (try rfl); done)

def messageR (g : List Item) : Json :=
  match g with
  | [.msg r c _] =>
    if r = "assistant" then assistant g else objOfR [("role", .str r), ("content", c)]
  | [.output id c] => objOfR [("role", .str "tool"), ("tool_call_id", .str id), ("content", c)]
  | _ => assistant g
where
  assistant (g : List Item) : Json :=
    let ps := g.flatMap fun it => match it with | .msg _ c _ => partsOfR c | _ => []
    let calls := g.filterMap fun it => match it with
      | .call id n a _ => some (objOfR [("id", .str id), ("type", .str "function"),
          ("function", objOfR [("name", .str n), ("arguments", .str a)])])
      | _ => none
    let provant := g.findSome? fun it => match it with
      | .msg _ _ s | .call _ _ _ s => s
      | .reasoning b _ => b
      | _ => none
    let rs := g.filterMap fun it => match it with
      | .reasoning _ t => if t = "" then none else some t
      | _ => none
    let content : Json :=
      if !g.any (fun it => match it with | .msg .. => true | _ => false) then .null
      else match ps.mapM textOf with
        | some ts => .str (String.join ts)
        | none => arrOfR ps
    objOfR ([("role", .str "assistant"), ("content", content)]
      ++ (if calls.isEmpty then [] else [("tool_calls", arrOfR calls)])
      ++ (match provant with
        | some s => [("provant", s)]
        | none => if rs.isEmpty then [] else [("reasoning_content", .str ("\n\n".intercalate rs))]))

theorem messageR.assistant_eq : @_root_.Spec.ResponsesApi.messageR.assistant = @_root_.Spec.ResponsesApi.message.assistant := by
  first
  | (delta _root_.Spec.ResponsesApi.messageR.assistant; (try simp only [Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq, Spec.ResponsesApi.partsOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.ResponsesApi.messageR.assistant _root_.Spec.ResponsesApi.message.assistant; (try simp only [Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq, Spec.ResponsesApi.partsOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.ResponsesApi.messageR.assistant _root_.Spec.ResponsesApi.messageR.assistant._f _root_.Spec.ResponsesApi.message.assistant _root_.Spec.ResponsesApi.message.assistant._f; (try simp only [Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq, Spec.ResponsesApi.partsOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.ResponsesApi.messageR.assistant _root_.Spec.ResponsesApi.messageR.assistant._unary _root_.Spec.ResponsesApi.message.assistant _root_.Spec.ResponsesApi.message.assistant._unary; (try simp only [Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq, Spec.ResponsesApi.partsOfR_eq]); (try rfl); done)

theorem messageR_eq : @_root_.Spec.ResponsesApi.messageR = @_root_.Spec.ResponsesApi.message := by
  first
  | (delta _root_.Spec.ResponsesApi.messageR; (try simp only [Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq, Spec.ResponsesApi.messageR.assistant_eq, Spec.ResponsesApi.partsOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.ResponsesApi.messageR _root_.Spec.ResponsesApi.message; (try simp only [Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq, Spec.ResponsesApi.messageR.assistant_eq, Spec.ResponsesApi.partsOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.ResponsesApi.messageR _root_.Spec.ResponsesApi.messageR._f _root_.Spec.ResponsesApi.message _root_.Spec.ResponsesApi.message._f; (try simp only [Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq, Spec.ResponsesApi.messageR.assistant_eq, Spec.ResponsesApi.partsOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.ResponsesApi.messageR _root_.Spec.ResponsesApi.messageR._unary _root_.Spec.ResponsesApi.message _root_.Spec.ResponsesApi.message._unary; (try simp only [Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq, Spec.ResponsesApi.messageR.assistant_eq, Spec.ResponsesApi.partsOfR_eq]); (try rfl); done)

def inputMessagesR (j : Json) : E (List Json) :=
  match Client.get j "input" with
  | some (.str s) => pure [objOfR [("role", .str "user"), ("content", .str s)]]
  | some (.arr is) => do
    let items ← (indexedR is.toListR).mapM fun (k, x) => itemR k x
    pure ((groups items).map messageR)
  | some _ => _root_.Spec.ResponsesApi.invalid "an input that is neither a string nor an array" "input"
  | none => _root_.Spec.ResponsesApi.invalid "a request without input" "input"

theorem inputMessagesR_eq : @_root_.Spec.ResponsesApi.inputMessagesR = @_root_.Spec.ResponsesApi.inputMessages := by
  first
  | (delta _root_.Spec.ResponsesApi.inputMessagesR; (try simp only [Spec.Json.Items.toListR_eq, Spec.Json.objOfR_eq, Spec.ResponsesApi.itemR_eq, Spec.ResponsesApi.messageR_eq, Spec.indexedR_eq]); (try rfl); done)
  | (delta _root_.Spec.ResponsesApi.inputMessagesR _root_.Spec.ResponsesApi.inputMessages; (try simp only [Spec.Json.Items.toListR_eq, Spec.Json.objOfR_eq, Spec.ResponsesApi.itemR_eq, Spec.ResponsesApi.messageR_eq, Spec.indexedR_eq]); (try rfl); done)
  | (delta _root_.Spec.ResponsesApi.inputMessagesR _root_.Spec.ResponsesApi.inputMessagesR._f _root_.Spec.ResponsesApi.inputMessages _root_.Spec.ResponsesApi.inputMessages._f; (try simp only [Spec.Json.Items.toListR_eq, Spec.Json.objOfR_eq, Spec.ResponsesApi.itemR_eq, Spec.ResponsesApi.messageR_eq, Spec.indexedR_eq]); (try rfl); done)
  | (delta _root_.Spec.ResponsesApi.inputMessagesR _root_.Spec.ResponsesApi.inputMessagesR._unary _root_.Spec.ResponsesApi.inputMessages _root_.Spec.ResponsesApi.inputMessages._unary; (try simp only [Spec.Json.Items.toListR_eq, Spec.Json.objOfR_eq, Spec.ResponsesApi.itemR_eq, Spec.ResponsesApi.messageR_eq, Spec.indexedR_eq]); (try rfl); done)

def toolR (k : Nat) (j : Json) : E Json :=
  let path := at' "tools" k
  match Client.get j "type" with
  | some (.str "function") =>
    match j.getStr "name" with
    | some n =>
      match Client.toolStrict path j with
      | .error (rule, param) => _root_.Spec.ResponsesApi.invalid rule param
      | .ok strict =>
        pure (objOfR [("type", .str "function"), ("function", objOfR ([("name", .str n)]
          ++ (["description", "parameters"].filterMap fun f => (Client.get j f).map fun v => (f, v))
          ++ strictMember strict))])
    | none => _root_.Spec.ResponsesApi.invalid "a function tool without name" (path ++ ".name")
  | some (.str t) => cannot ("a built-in tool " ++ t) path
  | _ => _root_.Spec.ResponsesApi.invalid "a tool without type" path

theorem toolR_eq : @_root_.Spec.ResponsesApi.toolR = @_root_.Spec.ResponsesApi.tool := by
  first
  | (delta _root_.Spec.ResponsesApi.toolR; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.ResponsesApi.toolR _root_.Spec.ResponsesApi.tool; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.ResponsesApi.toolR _root_.Spec.ResponsesApi.toolR._f _root_.Spec.ResponsesApi.tool _root_.Spec.ResponsesApi.tool._f; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.ResponsesApi.toolR _root_.Spec.ResponsesApi.toolR._unary _root_.Spec.ResponsesApi.tool _root_.Spec.ResponsesApi.tool._unary; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)

def toolChoiceR (v : Json) : E Json :=
  match v with
  | .str "auto" | .str "none" | .str "required" => pure v
  | .obj _ =>
    match v.getStr "type", v.getStr "name" with
    | some "function", some n => pure (objOfR [("type", .str "function"), ("function", objOfR [("name", .str n)])])
    | some "function", none => _root_.Spec.ResponsesApi.invalid "a function choice without name" "tool_choice.name"
    | some _, _ => cannot "a tool choice chat cannot carry" "tool_choice"
    | none, _ => _root_.Spec.ResponsesApi.invalid "a tool choice without type" "tool_choice"
  | _ => _root_.Spec.ResponsesApi.invalid "an invalid tool_choice" "tool_choice"

theorem toolChoiceR_eq : @_root_.Spec.ResponsesApi.toolChoiceR = @_root_.Spec.ResponsesApi.toolChoice := by
  first
  | (delta _root_.Spec.ResponsesApi.toolChoiceR; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.ResponsesApi.toolChoiceR _root_.Spec.ResponsesApi.toolChoice; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.ResponsesApi.toolChoiceR _root_.Spec.ResponsesApi.toolChoiceR._f _root_.Spec.ResponsesApi.toolChoice _root_.Spec.ResponsesApi.toolChoice._f; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.ResponsesApi.toolChoiceR _root_.Spec.ResponsesApi.toolChoiceR._unary _root_.Spec.ResponsesApi.toolChoice _root_.Spec.ResponsesApi.toolChoice._unary; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)

def presentR (ms : Json.Members) : List (String × Json) := ms.toListR.filter (·.2 != .null)

theorem presentR_eq : @_root_.Spec.ResponsesApi.presentR = @_root_.Spec.ResponsesApi.present := by
  first
  | (delta _root_.Spec.ResponsesApi.presentR; (try simp only [Spec.Json.Members.toListR_eq]); (try rfl); done)
  | (delta _root_.Spec.ResponsesApi.presentR _root_.Spec.ResponsesApi.present; (try simp only [Spec.Json.Members.toListR_eq]); (try rfl); done)
  | (delta _root_.Spec.ResponsesApi.presentR _root_.Spec.ResponsesApi.presentR._f _root_.Spec.ResponsesApi.present _root_.Spec.ResponsesApi.present._f; (try simp only [Spec.Json.Members.toListR_eq]); (try rfl); done)
  | (delta _root_.Spec.ResponsesApi.presentR _root_.Spec.ResponsesApi.presentR._unary _root_.Spec.ResponsesApi.present _root_.Spec.ResponsesApi.present._unary; (try simp only [Spec.Json.Members.toListR_eq]); (try rfl); done)

def reasoningR (v : Json) : E (List (String × Json)) :=
  match v with
  | .obj ms => do
    let outs ← (presentR ms).mapM fun (k, x) =>
      if k = "effort" then pure [("reasoning_effort", x)]
      else if k == "summary" || k == "generate_summary" then pure []
      else (cannot "a reasoning option chat cannot carry" ("reasoning." ++ k) : E (List (String × Json)))
    pure outs.flatten
  | _ => _root_.Spec.ResponsesApi.invalid "a reasoning that is not an object" "reasoning"

theorem reasoningR_eq : @_root_.Spec.ResponsesApi.reasoningR = @_root_.Spec.ResponsesApi.reasoning := by
  first
  | (delta _root_.Spec.ResponsesApi.reasoningR; (try simp only [Spec.ResponsesApi.presentR_eq]); (try rfl); done)
  | (delta _root_.Spec.ResponsesApi.reasoningR _root_.Spec.ResponsesApi.reasoning; (try simp only [Spec.ResponsesApi.presentR_eq]); (try rfl); done)
  | (delta _root_.Spec.ResponsesApi.reasoningR _root_.Spec.ResponsesApi.reasoningR._f _root_.Spec.ResponsesApi.reasoning _root_.Spec.ResponsesApi.reasoning._f; (try simp only [Spec.ResponsesApi.presentR_eq]); (try rfl); done)
  | (delta _root_.Spec.ResponsesApi.reasoningR _root_.Spec.ResponsesApi.reasoningR._unary _root_.Spec.ResponsesApi.reasoning _root_.Spec.ResponsesApi.reasoning._unary; (try simp only [Spec.ResponsesApi.presentR_eq]); (try rfl); done)

def textR (v : Json) : E (List (String × Json)) :=
  match v with
  | .obj ms => do
    let outs ← (presentR ms).mapM fun (k, x) =>
      if k = "format" then
        match x.getStr "type" with
        | some "text" => pure []
        | some "json_object" => pure [("response_format", objOfR [("type", .str "json_object")])]
        | some "json_schema" =>
          pure [("response_format", objOfR [("type", .str "json_schema"),
            ("json_schema", objOfR (((x.members?.map Json.Members.toListR).getD []).filter (·.1 != "type")))])]
        | _ => (cannot "an output format chat cannot carry" "text.format" : E (List (String × Json)))
      else cannot "a text option chat cannot carry" ("text." ++ k)
    pure outs.flatten
  | _ => _root_.Spec.ResponsesApi.invalid "a text that is not an object" "text"

theorem textR_eq : @_root_.Spec.ResponsesApi.textR = @_root_.Spec.ResponsesApi.text := by
  first
  | (delta _root_.Spec.ResponsesApi.textR; (try simp only [Spec.Json.Members.toListR_eq, Spec.Json.objOfR_eq, Spec.ResponsesApi.presentR_eq]); (try rfl); done)
  | (delta _root_.Spec.ResponsesApi.textR _root_.Spec.ResponsesApi.text; (try simp only [Spec.Json.Members.toListR_eq, Spec.Json.objOfR_eq, Spec.ResponsesApi.presentR_eq]); (try rfl); done)
  | (delta _root_.Spec.ResponsesApi.textR _root_.Spec.ResponsesApi.textR._f _root_.Spec.ResponsesApi.text _root_.Spec.ResponsesApi.text._f; (try simp only [Spec.Json.Members.toListR_eq, Spec.Json.objOfR_eq, Spec.ResponsesApi.presentR_eq]); (try rfl); done)
  | (delta _root_.Spec.ResponsesApi.textR _root_.Spec.ResponsesApi.textR._unary _root_.Spec.ResponsesApi.text _root_.Spec.ResponsesApi.text._unary; (try simp only [Spec.Json.Members.toListR_eq, Spec.Json.objOfR_eq, Spec.ResponsesApi.presentR_eq]); (try rfl); done)

def toolsMR (v : Json) : E (List (String × Json)) :=
  match v with
  | .arr is => ((indexedR is.toListR).mapM fun (n, x) => toolR n x).map fun ts => [("tools", arrOfR ts)]
  | _ => _root_.Spec.ResponsesApi.invalid "tools that are not an array" "tools"

theorem toolsMR_eq : @_root_.Spec.ResponsesApi.toolsMR = @_root_.Spec.ResponsesApi.toolsM := by
  first
  | (delta _root_.Spec.ResponsesApi.toolsMR; (try simp only [Spec.Json.Items.toListR_eq, Spec.Json.arrOfR_eq, Spec.ResponsesApi.toolR_eq, Spec.indexedR_eq]); (try rfl); done)
  | (delta _root_.Spec.ResponsesApi.toolsMR _root_.Spec.ResponsesApi.toolsM; (try simp only [Spec.Json.Items.toListR_eq, Spec.Json.arrOfR_eq, Spec.ResponsesApi.toolR_eq, Spec.indexedR_eq]); (try rfl); done)
  | (delta _root_.Spec.ResponsesApi.toolsMR _root_.Spec.ResponsesApi.toolsMR._f _root_.Spec.ResponsesApi.toolsM _root_.Spec.ResponsesApi.toolsM._f; (try simp only [Spec.Json.Items.toListR_eq, Spec.Json.arrOfR_eq, Spec.ResponsesApi.toolR_eq, Spec.indexedR_eq]); (try rfl); done)
  | (delta _root_.Spec.ResponsesApi.toolsMR _root_.Spec.ResponsesApi.toolsMR._unary _root_.Spec.ResponsesApi.toolsM _root_.Spec.ResponsesApi.toolsM._unary; (try simp only [Spec.Json.Items.toListR_eq, Spec.Json.arrOfR_eq, Spec.ResponsesApi.toolR_eq, Spec.indexedR_eq]); (try rfl); done)

def memberR (j : Json) (k : String) (v : Json) : E (List (String × Json)) :=
  if k = "model" then pure []
  else if k = "instructions" then instructionsM v
  else if k = "input" then (inputMessagesR j).map fun _ => []
  else if k = "max_output_tokens" then pure [("max_tokens", v)]
  else if _root_.Spec.ResponsesApi.same.contains k then pure [(k, v)]
  else if k = "tools" then toolsMR v
  else if k = "tool_choice" then (toolChoiceR v).map fun c => [("tool_choice", c)]
  else if k = "reasoning" then reasoningR v
  else if k = "text" then _root_.Spec.ResponsesApi.textR v
  else if k = "store" then storeM v
  else if k = "include" then includeM v
  else if _root_.Spec.ResponsesApi.ignored.contains k then pure []
  else cannot ("a member chat cannot carry: " ++ k) k

theorem memberR_eq : @_root_.Spec.ResponsesApi.memberR = @_root_.Spec.ResponsesApi.member := by
  first
  | (delta _root_.Spec.ResponsesApi.memberR; (try simp only [Spec.ResponsesApi.inputMessagesR_eq, Spec.ResponsesApi.reasoningR_eq, Spec.ResponsesApi.textR_eq, Spec.ResponsesApi.toolChoiceR_eq, Spec.ResponsesApi.toolsMR_eq]); (try rfl); done)
  | (delta _root_.Spec.ResponsesApi.memberR _root_.Spec.ResponsesApi.member; (try simp only [Spec.ResponsesApi.inputMessagesR_eq, Spec.ResponsesApi.reasoningR_eq, Spec.ResponsesApi.textR_eq, Spec.ResponsesApi.toolChoiceR_eq, Spec.ResponsesApi.toolsMR_eq]); (try rfl); done)
  | (delta _root_.Spec.ResponsesApi.memberR _root_.Spec.ResponsesApi.memberR._f _root_.Spec.ResponsesApi.member _root_.Spec.ResponsesApi.member._f; (try simp only [Spec.ResponsesApi.inputMessagesR_eq, Spec.ResponsesApi.reasoningR_eq, Spec.ResponsesApi.textR_eq, Spec.ResponsesApi.toolChoiceR_eq, Spec.ResponsesApi.toolsMR_eq]); (try rfl); done)
  | (delta _root_.Spec.ResponsesApi.memberR _root_.Spec.ResponsesApi.memberR._unary _root_.Spec.ResponsesApi.member _root_.Spec.ResponsesApi.member._unary; (try simp only [Spec.ResponsesApi.inputMessagesR_eq, Spec.ResponsesApi.reasoningR_eq, Spec.ResponsesApi.textR_eq, Spec.ResponsesApi.toolChoiceR_eq, Spec.ResponsesApi.toolsMR_eq]); (try rfl); done)

def readR (j : Json) : E Json := do
  let ms ← match j with
    | .obj ms => pure ms
    | _ => _root_.Spec.ResponsesApi.invalid "a request that is not a JSON object" ""
  let outs ← (presentR ms).mapM fun (k, v) => memberR j k v
  let msgs ← inputMessagesR j
  let sys := match Client.get j "instructions" with
    | some (.str s) => [objOfR [("role", .str "system"), ("content", .str s)]]
    | _ => []
  pure (objOfR (((Client.get j "model").map fun m => ("model", m)).toList
    ++ [("messages", arrOfR (sys ++ msgs))] ++ outs.flatten))

theorem readR_eq : @_root_.Spec.ResponsesApi.readR = @_root_.Spec.ResponsesApi.read := by
  first
  | (delta _root_.Spec.ResponsesApi.readR; (try simp only [Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq, Spec.ResponsesApi.inputMessagesR_eq, Spec.ResponsesApi.memberR_eq, Spec.ResponsesApi.presentR_eq]); (try rfl); done)
  | (delta _root_.Spec.ResponsesApi.readR _root_.Spec.ResponsesApi.read; (try simp only [Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq, Spec.ResponsesApi.inputMessagesR_eq, Spec.ResponsesApi.memberR_eq, Spec.ResponsesApi.presentR_eq]); (try rfl); done)
  | (delta _root_.Spec.ResponsesApi.readR _root_.Spec.ResponsesApi.readR._f _root_.Spec.ResponsesApi.read _root_.Spec.ResponsesApi.read._f; (try simp only [Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq, Spec.ResponsesApi.inputMessagesR_eq, Spec.ResponsesApi.memberR_eq, Spec.ResponsesApi.presentR_eq]); (try rfl); done)
  | (delta _root_.Spec.ResponsesApi.readR _root_.Spec.ResponsesApi.readR._unary _root_.Spec.ResponsesApi.read _root_.Spec.ResponsesApi.read._unary; (try simp only [Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq, Spec.ResponsesApi.inputMessagesR_eq, Spec.ResponsesApi.memberR_eq, Spec.ResponsesApi.presentR_eq]); (try rfl); done)

def outputTextR (s : String) : Json := objOfR [("type", .str "output_text"), ("text", .str s), ("annotations", arrOfR [])]

theorem outputTextR_eq : @_root_.Spec.ResponsesApi.outputTextR = @_root_.Spec.ResponsesApi.outputText := by
  first
  | (delta _root_.Spec.ResponsesApi.outputTextR; (try simp only [Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.ResponsesApi.outputTextR _root_.Spec.ResponsesApi.outputText; (try simp only [Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.ResponsesApi.outputTextR _root_.Spec.ResponsesApi.outputTextR._f _root_.Spec.ResponsesApi.outputText _root_.Spec.ResponsesApi.outputText._f; (try simp only [Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.ResponsesApi.outputTextR _root_.Spec.ResponsesApi.outputTextR._unary _root_.Spec.ResponsesApi.outputText _root_.Spec.ResponsesApi.outputText._unary; (try simp only [Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)

def msgItemR (rid : String) (k : Nat) (status : String) (content : List Json) : Json :=
  objOfR [("id", .str (itemId rid k)), ("type", .str "message"), ("status", .str status),
    ("role", .str "assistant"), ("content", arrOfR content)]

theorem msgItemR_eq : @_root_.Spec.ResponsesApi.msgItemR = @_root_.Spec.ResponsesApi.msgItem := by
  first
  | (delta _root_.Spec.ResponsesApi.msgItemR; (try simp only [Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.ResponsesApi.msgItemR _root_.Spec.ResponsesApi.msgItem; (try simp only [Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.ResponsesApi.msgItemR _root_.Spec.ResponsesApi.msgItemR._f _root_.Spec.ResponsesApi.msgItem _root_.Spec.ResponsesApi.msgItem._f; (try simp only [Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.ResponsesApi.msgItemR _root_.Spec.ResponsesApi.msgItemR._unary _root_.Spec.ResponsesApi.msgItem _root_.Spec.ResponsesApi.msgItem._unary; (try simp only [Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)

def callItemR (rid : String) (k : Nat) (status id name args : String) : Json :=
  objOfR [("id", .str (itemId rid k)), ("type", .str "function_call"), ("status", .str status),
    ("call_id", .str id), ("name", .str name), ("arguments", .str args)]

theorem callItemR_eq : @_root_.Spec.ResponsesApi.callItemR = @_root_.Spec.ResponsesApi.callItem := by
  first
  | (delta _root_.Spec.ResponsesApi.callItemR; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.ResponsesApi.callItemR _root_.Spec.ResponsesApi.callItem; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.ResponsesApi.callItemR _root_.Spec.ResponsesApi.callItemR._f _root_.Spec.ResponsesApi.callItem _root_.Spec.ResponsesApi.callItem._f; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.ResponsesApi.callItemR _root_.Spec.ResponsesApi.callItemR._unary _root_.Spec.ResponsesApi.callItem _root_.Spec.ResponsesApi.callItem._unary; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)

def blockTextR (b : Json) : String :=
  "\n\n".intercalate (((b.getArrR "parts").getD []).filterMap fun x =>
    if x.getStr "type" = some "reasoning" then x.getStr "text" else none)

theorem blockTextR_eq : @_root_.Spec.ResponsesApi.blockTextR = @_root_.Spec.ResponsesApi.blockText := by
  first
  | (delta _root_.Spec.ResponsesApi.blockTextR; (try simp only [Spec.Json.getArrR_eq]); (try rfl); done)
  | (delta _root_.Spec.ResponsesApi.blockTextR _root_.Spec.ResponsesApi.blockText; (try simp only [Spec.Json.getArrR_eq]); (try rfl); done)
  | (delta _root_.Spec.ResponsesApi.blockTextR _root_.Spec.ResponsesApi.blockTextR._f _root_.Spec.ResponsesApi.blockText _root_.Spec.ResponsesApi.blockText._f; (try simp only [Spec.Json.getArrR_eq]); (try rfl); done)
  | (delta _root_.Spec.ResponsesApi.blockTextR _root_.Spec.ResponsesApi.blockTextR._unary _root_.Spec.ResponsesApi.blockText _root_.Spec.ResponsesApi.blockText._unary; (try simp only [Spec.Json.getArrR_eq]); (try rfl); done)

def summaryOfR (t : String) : List Json :=
  if t = "" then [] else [objOfR [("type", .str "summary_text"), ("text", .str t)]]

theorem summaryOfR_eq : @_root_.Spec.ResponsesApi.summaryOfR = @_root_.Spec.ResponsesApi.summaryOf := by
  first
  | (delta _root_.Spec.ResponsesApi.summaryOfR; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.ResponsesApi.summaryOfR _root_.Spec.ResponsesApi.summaryOf; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.ResponsesApi.summaryOfR _root_.Spec.ResponsesApi.summaryOfR._f _root_.Spec.ResponsesApi.summaryOf _root_.Spec.ResponsesApi.summaryOf._f; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.ResponsesApi.summaryOfR _root_.Spec.ResponsesApi.summaryOfR._unary _root_.Spec.ResponsesApi.summaryOf _root_.Spec.ResponsesApi.summaryOf._unary; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)

def sealBlockR (b : Json) : String := "provant:" ++ b.compactR

theorem sealBlockR_eq : @_root_.Spec.ResponsesApi.sealBlockR = @_root_.Spec.ResponsesApi.sealBlock := by
  first
  | (delta _root_.Spec.ResponsesApi.sealBlockR; (try simp only [Spec.Json.compactR_eq]); (try rfl); done)
  | (delta _root_.Spec.ResponsesApi.sealBlockR _root_.Spec.ResponsesApi.sealBlock; (try simp only [Spec.Json.compactR_eq]); (try rfl); done)
  | (delta _root_.Spec.ResponsesApi.sealBlockR _root_.Spec.ResponsesApi.sealBlockR._f _root_.Spec.ResponsesApi.sealBlock _root_.Spec.ResponsesApi.sealBlock._f; (try simp only [Spec.Json.compactR_eq]); (try rfl); done)
  | (delta _root_.Spec.ResponsesApi.sealBlockR _root_.Spec.ResponsesApi.sealBlockR._unary _root_.Spec.ResponsesApi.sealBlock _root_.Spec.ResponsesApi.sealBlock._unary; (try simp only [Spec.Json.compactR_eq]); (try rfl); done)

def reasoningItemR (rid : String) (k : Nat) (b : Json) : Json :=
  objOfR [("id", .str (itemId rid k)), ("type", .str "reasoning"),
    ("summary", arrOfR (summaryOfR (blockTextR b))), ("encrypted_content", .str (sealBlockR b))]

theorem reasoningItemR_eq : @_root_.Spec.ResponsesApi.reasoningItemR = @_root_.Spec.ResponsesApi.reasoningItem := by
  first
  | (delta _root_.Spec.ResponsesApi.reasoningItemR; (try simp only [Spec.Json.objOfR_eq, Spec.Json.arrOfR_eq, Spec.ResponsesApi.summaryOfR_eq, Spec.ResponsesApi.blockTextR_eq, Spec.ResponsesApi.sealBlockR_eq]); (try rfl); done)
  | (delta _root_.Spec.ResponsesApi.reasoningItemR _root_.Spec.ResponsesApi.reasoningItem; (try simp only [Spec.Json.objOfR_eq, Spec.Json.arrOfR_eq, Spec.ResponsesApi.summaryOfR_eq, Spec.ResponsesApi.blockTextR_eq, Spec.ResponsesApi.sealBlockR_eq]); (try rfl); done)
  | (delta _root_.Spec.ResponsesApi.reasoningItemR _root_.Spec.ResponsesApi.reasoningItemR._f _root_.Spec.ResponsesApi.reasoningItem _root_.Spec.ResponsesApi.reasoningItem._f; (try simp only [Spec.Json.objOfR_eq, Spec.Json.arrOfR_eq, Spec.ResponsesApi.summaryOfR_eq, Spec.ResponsesApi.blockTextR_eq, Spec.ResponsesApi.sealBlockR_eq]); (try rfl); done)
  | (delta _root_.Spec.ResponsesApi.reasoningItemR _root_.Spec.ResponsesApi.reasoningItemR._unary _root_.Spec.ResponsesApi.reasoningItem _root_.Spec.ResponsesApi.reasoningItem._unary; (try simp only [Spec.Json.objOfR_eq, Spec.Json.arrOfR_eq, Spec.ResponsesApi.summaryOfR_eq, Spec.ResponsesApi.blockTextR_eq, Spec.ResponsesApi.sealBlockR_eq]); (try rfl); done)

def usageJsonR (i c o r t : Nat) : Json :=
  objOfR [("input_tokens", nat i), ("input_tokens_details", objOfR [("cached_tokens", nat c)]),
    ("output_tokens", nat o), ("output_tokens_details", objOfR [("reasoning_tokens", nat r)]),
    ("total_tokens", nat t)]

theorem usageJsonR_eq : @_root_.Spec.ResponsesApi.usageJsonR = @_root_.Spec.ResponsesApi.usageJson := by
  first
  | (delta _root_.Spec.ResponsesApi.usageJsonR; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.ResponsesApi.usageJsonR _root_.Spec.ResponsesApi.usageJson; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.ResponsesApi.usageJsonR _root_.Spec.ResponsesApi.usageJsonR._f _root_.Spec.ResponsesApi.usageJson _root_.Spec.ResponsesApi.usageJson._f; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.ResponsesApi.usageJsonR _root_.Spec.ResponsesApi.usageJsonR._unary _root_.Spec.ResponsesApi.usageJson _root_.Spec.ResponsesApi.usageJson._unary; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)

def statusOfR (fr : Option String) : List (String × Json) :=
  match fr with
  | some "length" => [("status", .str "incomplete"), ("incomplete_details", objOfR [("reason", .str "max_output_tokens")])]
  | some "content_filter" => [("status", .str "incomplete"), ("incomplete_details", objOfR [("reason", .str "content_filter")])]
  | _ => [("status", .str "completed")]

theorem statusOfR_eq : @_root_.Spec.ResponsesApi.statusOfR = @_root_.Spec.ResponsesApi.statusOf := by
  first
  | (delta _root_.Spec.ResponsesApi.statusOfR; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.ResponsesApi.statusOfR _root_.Spec.ResponsesApi.statusOf; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.ResponsesApi.statusOfR _root_.Spec.ResponsesApi.statusOfR._f _root_.Spec.ResponsesApi.statusOf _root_.Spec.ResponsesApi.statusOf._f; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.ResponsesApi.statusOfR _root_.Spec.ResponsesApi.statusOfR._unary _root_.Spec.ResponsesApi.statusOf _root_.Spec.ResponsesApi.statusOf._unary; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)

def responseR (rid : String) (created : Nat) (status : List (String × Json)) (model : String)
    (output : List Json) (usage : List (String × Json)) : Json :=
  objOfR ([("id", .str rid), ("object", .str "response"), ("created_at", nat created)] ++ status
    ++ [("model", .str model), ("output", arrOfR output)] ++ usage)

theorem responseR_eq : @_root_.Spec.ResponsesApi.responseR = @_root_.Spec.ResponsesApi.response := by
  first
  | (delta _root_.Spec.ResponsesApi.responseR; (try simp only [Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.ResponsesApi.responseR _root_.Spec.ResponsesApi.response; (try simp only [Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.ResponsesApi.responseR _root_.Spec.ResponsesApi.responseR._f _root_.Spec.ResponsesApi.response _root_.Spec.ResponsesApi.response._f; (try simp only [Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.ResponsesApi.responseR _root_.Spec.ResponsesApi.responseR._unary _root_.Spec.ResponsesApi.response _root_.Spec.ResponsesApi.response._unary; (try simp only [Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)

def replyR (r : HttpReply) : HttpReply :=
  let b := r.body
  let choice := (b.getArrR "choices").bind List.head?
  let msg := choice.bind (·.field? "message")
  if r.status ≠ 200 then r else
  match b.getStr "id", b.getNat "created", b.getStr "model", msg with
  | some rid, some created, some model, some m =>
    let text := (m.getStr "content").getD ""
    let calls := ((m.getArrR "tool_calls").getD []).map fun c =>
      ((c.getStr "id").getD "", ((c.field? "function").bind (·.getStr "name")).getD "",
       ((c.field? "function").bind (·.getStr "arguments")).getD "")
    let first := if text ≠ "" ∨ calls.isEmpty then [text] else []
    let rs := ((Client.get m "provant").map fun x => reasoningItemR rid 0 x).toList
    let items := rs ++ (first.map fun t => msgItemR rid rs.length "completed" [outputTextR t])
      ++ (indexedR calls (rs.length + first.length)).map fun (k, id, n, a) => callItemR rid k "completed" id n a
    let u := (b.field? "usage").getD (objOfR [])
    ⟨200, r.headers, responseR rid created (statusOfR (choice.bind (·.getStr "finish_reason"))) model
      items
      [("usage", usageJsonR (count u ["prompt_tokens"]) (count u ["prompt_tokens_details", "cached_tokens"])
        (count u ["completion_tokens"]) (count u ["completion_tokens_details", "reasoning_tokens"])
        (count u ["total_tokens"]))]⟩
  | _, _, _, _ => r

theorem replyR_eq : @_root_.Spec.ResponsesApi.replyR = @_root_.Spec.ResponsesApi.reply := by
  first
  | (delta _root_.Spec.ResponsesApi.replyR; (try simp only [Spec.Json.getArrR_eq, Spec.Json.objOfR_eq, Spec.ResponsesApi.callItemR_eq, Spec.ResponsesApi.msgItemR_eq, Spec.ResponsesApi.outputTextR_eq, Spec.ResponsesApi.responseR_eq, Spec.ResponsesApi.statusOfR_eq, Spec.ResponsesApi.usageJsonR_eq, Spec.ResponsesApi.reasoningItemR_eq, Spec.indexedR_eq]); (try rfl); done)
  | (delta _root_.Spec.ResponsesApi.replyR _root_.Spec.ResponsesApi.reply; (try simp only [Spec.Json.getArrR_eq, Spec.Json.objOfR_eq, Spec.ResponsesApi.callItemR_eq, Spec.ResponsesApi.msgItemR_eq, Spec.ResponsesApi.outputTextR_eq, Spec.ResponsesApi.responseR_eq, Spec.ResponsesApi.statusOfR_eq, Spec.ResponsesApi.usageJsonR_eq, Spec.ResponsesApi.reasoningItemR_eq, Spec.indexedR_eq]); (try rfl); done)
  | (delta _root_.Spec.ResponsesApi.replyR _root_.Spec.ResponsesApi.replyR._f _root_.Spec.ResponsesApi.reply _root_.Spec.ResponsesApi.reply._f; (try simp only [Spec.Json.getArrR_eq, Spec.Json.objOfR_eq, Spec.ResponsesApi.callItemR_eq, Spec.ResponsesApi.msgItemR_eq, Spec.ResponsesApi.outputTextR_eq, Spec.ResponsesApi.responseR_eq, Spec.ResponsesApi.statusOfR_eq, Spec.ResponsesApi.usageJsonR_eq, Spec.ResponsesApi.reasoningItemR_eq, Spec.indexedR_eq]); (try rfl); done)
  | (delta _root_.Spec.ResponsesApi.replyR _root_.Spec.ResponsesApi.replyR._unary _root_.Spec.ResponsesApi.reply _root_.Spec.ResponsesApi.reply._unary; (try simp only [Spec.Json.getArrR_eq, Spec.Json.objOfR_eq, Spec.ResponsesApi.callItemR_eq, Spec.ResponsesApi.msgItemR_eq, Spec.ResponsesApi.outputTextR_eq, Spec.ResponsesApi.responseR_eq, Spec.ResponsesApi.statusOfR_eq, Spec.ResponsesApi.usageJsonR_eq, Spec.ResponsesApi.reasoningItemR_eq, Spec.indexedR_eq]); (try rfl); done)

end Spec.ResponsesApi
