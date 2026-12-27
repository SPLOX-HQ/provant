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
Impl.Mirror.Gemini: the definitions of Spec.Gemini that reach a recursion whose depth grows with the
input, written again on loops. Each `f` is here as `fR`, which calls the R versions (the loops
themselves are in Impl/Prim and Impl/PrimI), and `fR_eq : @fR = @f` proves the two equal. Maintained
by hand: a change of `f` needs the same change here, and the proof fails until it is made.
-/

namespace Spec.Gemini

open Json

def dataMemberR : Data → String × Json
  | .text s => ("text", .str s)
  | .inline m d => ("inlineData", objOfR [("mimeType", .str m), ("data", .str d)])
  | .file m u => ("fileData", objOfR [("mimeType", .str m), ("fileUri", .str u)])
  | .call n a id => ("functionCall", objOfR ([("name", .str n), ("args", .obj a)] ++ idMember id))
  | .response n r id => ("functionResponse", objOfR ([("name", .str n), ("response", .obj r)] ++ idMember id))

theorem dataMemberR_eq : @_root_.Spec.Gemini.dataMemberR = @_root_.Spec.Gemini.dataMember := by
  first
  | (delta _root_.Spec.Gemini.dataMemberR; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Gemini.dataMemberR _root_.Spec.Gemini.dataMember; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Gemini.dataMemberR _root_.Spec.Gemini.dataMemberR._f _root_.Spec.Gemini.dataMember _root_.Spec.Gemini.dataMember._f; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Gemini.dataMemberR _root_.Spec.Gemini.dataMemberR._unary _root_.Spec.Gemini.dataMember _root_.Spec.Gemini.dataMember._unary; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)

def GPart.jsonR (x : GPart) : Json :=
  objOfR ([dataMemberR x.data]
    ++ (if x.thought then [("thought", .bool true)] else [])
    ++ (match x.signature with | some g => [("thoughtSignature", .str g)] | none => []))

theorem GPart.jsonR_eq : @_root_.Spec.Gemini.GPart.jsonR = @_root_.Spec.Gemini.GPart.json := by
  first
  | (delta _root_.Spec.Gemini.GPart.jsonR; (try simp only [Spec.Gemini.dataMemberR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Gemini.GPart.jsonR _root_.Spec.Gemini.GPart.json; (try simp only [Spec.Gemini.dataMemberR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Gemini.GPart.jsonR _root_.Spec.Gemini.GPart.jsonR._f _root_.Spec.Gemini.GPart.json _root_.Spec.Gemini.GPart.json._f; (try simp only [Spec.Gemini.dataMemberR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Gemini.GPart.jsonR _root_.Spec.Gemini.GPart.jsonR._unary _root_.Spec.Gemini.GPart.json _root_.Spec.Gemini.GPart.json._unary; (try simp only [Spec.Gemini.dataMemberR_eq, Spec.Json.objOfR_eq]); (try rfl); done)

def contentJsonR (m : Content) : Json :=
  objOfR [("role", .str (if m.role == .assistant then "model" else "user")),
         ("parts", arrOfR (m.parts.map GPart.jsonR))]

theorem contentJsonR_eq : @_root_.Spec.Gemini.contentJsonR = @_root_.Spec.Gemini.contentJson := by
  first
  | (delta _root_.Spec.Gemini.contentJsonR; (try simp only [Spec.Gemini.GPart.jsonR_eq, Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Gemini.contentJsonR _root_.Spec.Gemini.contentJson; (try simp only [Spec.Gemini.GPart.jsonR_eq, Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Gemini.contentJsonR _root_.Spec.Gemini.contentJsonR._f _root_.Spec.Gemini.contentJson _root_.Spec.Gemini.contentJson._f; (try simp only [Spec.Gemini.GPart.jsonR_eq, Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Gemini.contentJsonR _root_.Spec.Gemini.contentJsonR._unary _root_.Spec.Gemini.contentJson _root_.Spec.Gemini.contentJson._unary; (try simp only [Spec.Gemini.GPart.jsonR_eq, Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)

def toolJsonR (t : Tool) : Json :=
  objOfR [("description", .str t.description), ("name", .str t.name),
         ("parameters_json_schema", t.inputSchema)]

theorem toolJsonR_eq : @_root_.Spec.Gemini.toolJsonR = @_root_.Spec.Gemini.toolJson := by
  first
  | (delta _root_.Spec.Gemini.toolJsonR; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Gemini.toolJsonR _root_.Spec.Gemini.toolJson; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Gemini.toolJsonR _root_.Spec.Gemini.toolJsonR._f _root_.Spec.Gemini.toolJson _root_.Spec.Gemini.toolJson._f; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Gemini.toolJsonR _root_.Spec.Gemini.toolJsonR._unary _root_.Spec.Gemini.toolJson _root_.Spec.Gemini.toolJson._unary; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)

def choiceJsonR (strict : Bool) : ToolChoice → Json
  | .auto => objOfR [("mode", .str (if strict then "VALIDATED" else "AUTO"))]
  | .none => objOfR [("mode", .str "NONE")]
  | .required => objOfR [("mode", .str "ANY")]
  | .named n => objOfR [("mode", .str "ANY"), ("allowedFunctionNames", arrOfR [.str n])]

theorem choiceJsonR_eq : @_root_.Spec.Gemini.choiceJsonR = @_root_.Spec.Gemini.choiceJson := by
  first
  | (delta _root_.Spec.Gemini.choiceJsonR; (try simp only [Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Gemini.choiceJsonR _root_.Spec.Gemini.choiceJson; (try simp only [Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Gemini.choiceJsonR _root_.Spec.Gemini.choiceJsonR._f _root_.Spec.Gemini.choiceJson _root_.Spec.Gemini.choiceJson._f; (try simp only [Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Gemini.choiceJsonR _root_.Spec.Gemini.choiceJsonR._unary _root_.Spec.Gemini.choiceJson _root_.Spec.Gemini.choiceJson._unary; (try simp only [Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)

def Request.jsonR (r : Request) : Json :=
  let s := r.settings
  let opt := fun (k : String) (v : Option Json) => (v.map fun j => (k, j)).toList
  objOfR ((if r.system.isEmpty then [] else
            [("systemInstruction", objOfR [("parts", arrOfR (r.system.map fun s => objOfR [("text", .str s)])),
                                           ("role", .str "user")])])
    ++ (if r.tools.isEmpty then [] else
          [("tools", arrOfR [objOfR [("functionDeclarations", arrOfR (r.tools.map toolJsonR))]])])
    ++ [("contents", arrOfR (r.contents.map contentJsonR))]
    ++ (if r.tools.isEmpty then [] else
          [("toolConfig", objOfR [("functionCallingConfig", choiceJsonR r.strict r.toolChoice)])])
    ++ [("generationConfig", objOfR (
          opt "candidateCount" (s.n.map nat)
          ++ opt "frequencyPenalty" (s.frequencyPenalty.map dec)
          ++ (match r.maxTokens with | some n => [("maxOutputTokens", nat n)] | none => [])
          ++ opt "presencePenalty" (s.presencePenalty.map dec)
          ++ opt "responseJsonSchema" (if jsonFormat s = some "json_schema" then formatSchema s else none)
          ++ opt "responseMimeType" ((jsonFormat s).map fun _ => .str "application/json")
          ++ (if r.textOnly then [("responseModalities", arrOfR [.str "TEXT"])] else [])
          ++ opt "seed" (s.seed.map fun n => Json.num n 0)
          ++ (if s.stopSequences.isEmpty then [] else [("stopSequences", arrOfR (s.stopSequences.map Json.str))])
          ++ opt "temperature" (s.temperature.map dec)
          ++ (if r.level = "" then [] else
                [("thinkingConfig", objOfR ((if r.thoughts then [("include_thoughts", .bool true)] else [])
                                        ++ [("thinking_level", .str r.level)]))])
          ++ opt "topP" (s.topP.map dec)))])

theorem Request.jsonR_eq : @_root_.Spec.Gemini.Request.jsonR = @_root_.Spec.Gemini.Request.json := by
  first
  | (delta _root_.Spec.Gemini.Request.jsonR; (try simp only [Spec.Gemini.choiceJsonR_eq, Spec.Gemini.contentJsonR_eq, Spec.Gemini.toolJsonR_eq, Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Gemini.Request.jsonR _root_.Spec.Gemini.Request.json; (try simp only [Spec.Gemini.choiceJsonR_eq, Spec.Gemini.contentJsonR_eq, Spec.Gemini.toolJsonR_eq, Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Gemini.Request.jsonR _root_.Spec.Gemini.Request.jsonR._f _root_.Spec.Gemini.Request.json _root_.Spec.Gemini.Request.json._f; (try simp only [Spec.Gemini.choiceJsonR_eq, Spec.Gemini.contentJsonR_eq, Spec.Gemini.toolJsonR_eq, Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Gemini.Request.jsonR _root_.Spec.Gemini.Request.jsonR._unary _root_.Spec.Gemini.Request.json _root_.Spec.Gemini.Request.json._unary; (try simp only [Spec.Gemini.choiceJsonR_eq, Spec.Gemini.contentJsonR_eq, Spec.Gemini.toolJsonR_eq, Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)

def itemTextR : ResultItem → Option String
  | .text s => some s
  | .json v => some v.compactR
  | .image _ => none

theorem itemTextR_eq : @_root_.Spec.Gemini.itemTextR = @_root_.Spec.Gemini.itemText := by
  first
  | (delta _root_.Spec.Gemini.itemTextR; (try simp only [Spec.Json.compactR_eq]); (try rfl); done)
  | (delta _root_.Spec.Gemini.itemTextR _root_.Spec.Gemini.itemText; (try simp only [Spec.Json.compactR_eq]); (try rfl); done)
  | (delta _root_.Spec.Gemini.itemTextR _root_.Spec.Gemini.itemTextR._f _root_.Spec.Gemini.itemText _root_.Spec.Gemini.itemText._f; (try simp only [Spec.Json.compactR_eq]); (try rfl); done)
  | (delta _root_.Spec.Gemini.itemTextR _root_.Spec.Gemini.itemTextR._unary _root_.Spec.Gemini.itemText _root_.Spec.Gemini.itemText._unary; (try simp only [Spec.Json.compactR_eq]); (try rfl); done)

def responseOfR (err : Bool) (items : List ResultItem) : Option Json.Members :=
  let wrap := fun (v : Json) => Json.Members.ofListR [(if err then "error" else "return_value", v)]
  match items with
  | [.json (.obj ms)] => some (if err then wrap (.obj ms) else ms)
  | [.json v] => some (wrap v)
  | [.text s] => some (wrap (.str s))
  | _ => (items.mapM _root_.Spec.Gemini.itemTextR).map fun ts => wrap (.str ("\n".intercalate ts))

theorem responseOfR_eq : @_root_.Spec.Gemini.responseOfR = @_root_.Spec.Gemini.responseOf := by
  first
  | (delta _root_.Spec.Gemini.responseOfR; (try simp only [Spec.Gemini.itemTextR_eq, Spec.Json.Members.ofListR_eq]); (try rfl); done)
  | (delta _root_.Spec.Gemini.responseOfR _root_.Spec.Gemini.responseOf; (try simp only [Spec.Gemini.itemTextR_eq, Spec.Json.Members.ofListR_eq]); (try rfl); done)
  | (delta _root_.Spec.Gemini.responseOfR _root_.Spec.Gemini.responseOfR._f _root_.Spec.Gemini.responseOf _root_.Spec.Gemini.responseOf._f; (try simp only [Spec.Gemini.itemTextR_eq, Spec.Json.Members.ofListR_eq]); (try rfl); done)
  | (delta _root_.Spec.Gemini.responseOfR _root_.Spec.Gemini.responseOfR._unary _root_.Spec.Gemini.responseOf _root_.Spec.Gemini.responseOf._unary; (try simp only [Spec.Gemini.itemTextR_eq, Spec.Json.Members.ofListR_eq]); (try rfl); done)

def partR (x : Ctx) (k j : Nat) (first : Bool) (y : Part) : Except Reject (List GPart) :=
  let own := own y
  match y.common, own with
  | .text s, _ => pure [⟨.text s, false, own.bind nonempty⟩]
  | .image i, _ => pure [⟨media i, false, own.bind nonempty⟩]
  | .file f _, _ => pure [⟨media f, false, own.bind nonempty⟩]
  | .reasoning s, some g => pure [⟨.text s, true, nonempty g⟩]
  | .reasoning _, none => pure []
  | .artifact, some g => pure [⟨.text "", false, nonempty g⟩]
  | .artifact, none => pure []
  | .toolCall id n a, some g =>
    pure [⟨.call n a (if hadId g then some id else none), false,
      (callSignature g).or (if first then some dummySignature else none)⟩]
  | .toolCall _ n a, none =>
    pure [⟨.call n a none, false, if first then some dummySignature else none⟩]
  | .toolResult id items err, _ =>
    match callOf x k id with
    | none => invalid "a tool result that answers no earlier tool call" (some (.part k j))
    | some (name, nid) =>
      match responseOfR err items with
      | some r => pure [⟨.response name r nid, false, none⟩]
      | none => unsupported "an image in a tool result" (some (.part k j))

theorem partR_eq : @_root_.Spec.Gemini.partR = @_root_.Spec.Gemini.part := by
  first
  | (delta _root_.Spec.Gemini.partR; (try simp only [Spec.Gemini.responseOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Gemini.partR _root_.Spec.Gemini.part; (try simp only [Spec.Gemini.responseOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Gemini.partR _root_.Spec.Gemini.partR._f _root_.Spec.Gemini.part _root_.Spec.Gemini.part._f; (try simp only [Spec.Gemini.responseOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Gemini.partR _root_.Spec.Gemini.partR._unary _root_.Spec.Gemini.part _root_.Spec.Gemini.part._unary; (try simp only [Spec.Gemini.responseOfR_eq]); (try rfl); done)

def classifyR : NativeError → ErrorClass := classifyWithR googleTable

theorem classifyR_eq : @_root_.Spec.Gemini.classifyR = @_root_.Spec.Gemini.classify := by
  first
  | (delta _root_.Spec.Gemini.classifyR; (try simp only [Spec.classifyWithR_eq]); (try rfl); done)
  | (delta _root_.Spec.Gemini.classifyR _root_.Spec.Gemini.classify; (try simp only [Spec.classifyWithR_eq]); (try rfl); done)
  | (delta _root_.Spec.Gemini.classifyR _root_.Spec.Gemini.classifyR._f _root_.Spec.Gemini.classify _root_.Spec.Gemini.classify._f; (try simp only [Spec.classifyWithR_eq]); (try rfl); done)
  | (delta _root_.Spec.Gemini.classifyR _root_.Spec.Gemini.classifyR._unary _root_.Spec.Gemini.classify _root_.Spec.Gemini.classify._unary; (try simp only [Spec.classifyWithR_eq]); (try rfl); done)

def candidatePartsR (cand : Json) : Option (List GPart) :=
  match cand.field? "content" with
  | none => some []
  | some ct =>
    match ct.field? "parts" with
    | none => some []
    | some ps => ps.items?R >>= (·.mapM responsePart)

theorem candidatePartsR_eq : @_root_.Spec.Gemini.candidatePartsR = @_root_.Spec.Gemini.candidateParts := by
  first
  | (delta _root_.Spec.Gemini.candidatePartsR; (try simp only [Spec.Json.items?R_eq]); (try rfl); done)
  | (delta _root_.Spec.Gemini.candidatePartsR _root_.Spec.Gemini.candidateParts; (try simp only [Spec.Json.items?R_eq]); (try rfl); done)
  | (delta _root_.Spec.Gemini.candidatePartsR _root_.Spec.Gemini.candidatePartsR._f _root_.Spec.Gemini.candidateParts _root_.Spec.Gemini.candidateParts._f; (try simp only [Spec.Json.items?R_eq]); (try rfl); done)
  | (delta _root_.Spec.Gemini.candidatePartsR _root_.Spec.Gemini.candidatePartsR._unary _root_.Spec.Gemini.candidateParts _root_.Spec.Gemini.candidateParts._unary; (try simp only [Spec.Json.items?R_eq]); (try rfl); done)

def decodeR (m : Module) (r : Json) : Except Fail Reply :=
  if (r.field? "error").isSome then .error (Fail.inBand classifyR r) else
  match blockReason r with
  | some b => .ok (.refused (blockClass b) (some b))
  | none =>
  match (r.field? "candidates").bind items?R with
  | some (cand :: _) =>
    match cand.getStr "finishReason" with
    | none => .error (.malformed "a candidate without finishReason")
    | some fr =>
      match refusal fr with
      | some why => .ok (.refused why (some fr))
      | none =>
        match (candidatePartsR cand).map (·.filter (!·.carriesNothing)) with
        | some ps =>
          .ok (.turn ⟨.assistant, ps.map (neutral (sealTag m))⟩ (stopReason (ps.any GPart.isCall) fr) (usage r))
        | none => .error (.malformed "a candidate's parts")
  | _ => .error (.malformed "a response with no candidate")

theorem decodeR_eq : @_root_.Spec.Gemini.decodeR = @_root_.Spec.Gemini.decode := by
  first
  | (delta _root_.Spec.Gemini.decodeR; (try simp only [Spec.Gemini.candidatePartsR_eq, Spec.Gemini.classifyR_eq, Spec.Json.items?R_eq]); (try rfl); done)
  | (delta _root_.Spec.Gemini.decodeR _root_.Spec.Gemini.decode; (try simp only [Spec.Gemini.candidatePartsR_eq, Spec.Gemini.classifyR_eq, Spec.Json.items?R_eq]); (try rfl); done)
  | (delta _root_.Spec.Gemini.decodeR _root_.Spec.Gemini.decodeR._f _root_.Spec.Gemini.decode _root_.Spec.Gemini.decode._f; (try simp only [Spec.Gemini.candidatePartsR_eq, Spec.Gemini.classifyR_eq, Spec.Json.items?R_eq]); (try rfl); done)
  | (delta _root_.Spec.Gemini.decodeR _root_.Spec.Gemini.decodeR._unary _root_.Spec.Gemini.decode _root_.Spec.Gemini.decode._unary; (try simp only [Spec.Gemini.candidatePartsR_eq, Spec.Gemini.classifyR_eq, Spec.Json.items?R_eq]); (try rfl); done)

def stepR (m : Module) (a : _root_.Spec.Gemini.Acc) (e : Json) : Except Fail _root_.Spec.Gemini.Acc :=
  if (e.field? "error").isSome then .error (Fail.inBand classifyR e) else
  let block := a.block.or (blockReason e)
  let usage := (e.field? "usageMetadata").or a.usage
  match (e.field? "candidates").bind items?R with
  | some (cand :: _) =>
    match candidatePartsR cand with
    | some ps => .ok { parts := join a.parts ps, candidate := true,
                       finish := (cand.getStr "finishReason").or a.finish, block, usage }
    | none => .error (.malformed "a candidate's parts")
  | _ => .ok { a with block, usage }

theorem stepR_eq : @_root_.Spec.Gemini.stepR = @_root_.Spec.Gemini.step := by
  first
  | (delta _root_.Spec.Gemini.stepR; (try simp only [Spec.Gemini.candidatePartsR_eq, Spec.Gemini.classifyR_eq, Spec.Json.items?R_eq]); (try rfl); done)
  | (delta _root_.Spec.Gemini.stepR _root_.Spec.Gemini.step; (try simp only [Spec.Gemini.candidatePartsR_eq, Spec.Gemini.classifyR_eq, Spec.Json.items?R_eq]); (try rfl); done)
  | (delta _root_.Spec.Gemini.stepR _root_.Spec.Gemini.stepR._f _root_.Spec.Gemini.step _root_.Spec.Gemini.step._f; (try simp only [Spec.Gemini.candidatePartsR_eq, Spec.Gemini.classifyR_eq, Spec.Json.items?R_eq]); (try rfl); done)
  | (delta _root_.Spec.Gemini.stepR _root_.Spec.Gemini.stepR._unary _root_.Spec.Gemini.step _root_.Spec.Gemini.step._unary; (try simp only [Spec.Gemini.candidatePartsR_eq, Spec.Gemini.classifyR_eq, Spec.Json.items?R_eq]); (try rfl); done)

def assembleR (m : Module) (events : List Json) : Except Fail Json := do
  let a ← events.foldlM (stepR m) ⟨[], false, none, none, none⟩
  match a.block with
  | some b => pure (objOfR [("promptFeedback", objOfR [("blockReason", .str b)])])
  | none =>
  if a.candidate then
    match a.finish with
    | some fr => pure (objOfR ([("candidates", arrOfR [objOfR [
        ("content", objOfR [("role", .str "model"), ("parts", arrOfR (a.parts.map GPart.jsonR))]),
        ("finishReason", .str fr)]])]
        ++ (match a.usage with | some u => [("usageMetadata", u)] | none => [])))
    | none => .error .interrupted
  else .error .interrupted

theorem assembleR_eq : @_root_.Spec.Gemini.assembleR = @_root_.Spec.Gemini.assemble := by
  first
  | (delta _root_.Spec.Gemini.assembleR; (try simp only [Spec.Gemini.GPart.jsonR_eq, Spec.Gemini.stepR_eq, Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Gemini.assembleR _root_.Spec.Gemini.assemble; (try simp only [Spec.Gemini.GPart.jsonR_eq, Spec.Gemini.stepR_eq, Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Gemini.assembleR _root_.Spec.Gemini.assembleR._f _root_.Spec.Gemini.assemble _root_.Spec.Gemini.assemble._f; (try simp only [Spec.Gemini.GPart.jsonR_eq, Spec.Gemini.stepR_eq, Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Gemini.assembleR _root_.Spec.Gemini.assembleR._unary _root_.Spec.Gemini.assemble _root_.Spec.Gemini.assemble._unary; (try simp only [Spec.Gemini.GPart.jsonR_eq, Spec.Gemini.stepR_eq, Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)

end Spec.Gemini
