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
import Impl.Mirror.StreamCore
import Impl.Prim.StreamCore
import Impl.Mirror.StreamCoreB

/-
Impl.Mirror.StreamEvents: the definitions of Spec.StreamEvents that reach a recursion whose depth
grows with the input, written again on loops. Each `f` is here as `fR`, which calls the R versions
(the loops themselves are in Impl/Prim and Impl/PrimI), and `fR_eq : @fR = @f` proves the two equal.
Maintained by hand: a change of `f` needs the same change here, and the proof fails until it is
made.
-/

namespace Spec.Stream

open Json

def lastValueR (u : Json) (k : String) : Option Json :=
  ((u.members?.map Json.Members.toListR).getD []).reverse.lookup k

theorem lastValueR_eq : @_root_.Spec.Stream.lastValueR = @_root_.Spec.Stream.lastValue := by
  first
  | (delta _root_.Spec.Stream.lastValueR; (try simp only [Spec.Json.Members.toListR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.lastValueR _root_.Spec.Stream.lastValue; (try simp only [Spec.Json.Members.toListR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.lastValueR _root_.Spec.Stream.lastValueR._f _root_.Spec.Stream.lastValue _root_.Spec.Stream.lastValue._f; (try simp only [Spec.Json.Members.toListR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.lastValueR _root_.Spec.Stream.lastValueR._unary _root_.Spec.Stream.lastValue _root_.Spec.Stream.lastValue._unary; (try simp only [Spec.Json.Members.toListR_eq]); (try rfl); done)

def setNatR (old : Option Nat) (u : Json) (k : String) : Option Nat :=
  match lastValueR u k with
  | some v => v.nat?
  | none => old

theorem setNatR_eq : @_root_.Spec.Stream.setNatR = @_root_.Spec.Stream.setNat := by
  first
  | (delta _root_.Spec.Stream.setNatR; (try simp only [Spec.Stream.lastValueR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.setNatR _root_.Spec.Stream.setNat; (try simp only [Spec.Stream.lastValueR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.setNatR _root_.Spec.Stream.setNatR._f _root_.Spec.Stream.setNat _root_.Spec.Stream.setNat._f; (try simp only [Spec.Stream.lastValueR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.setNatR _root_.Spec.Stream.setNatR._unary _root_.Spec.Stream.setNat _root_.Spec.Stream.setNat._unary; (try simp only [Spec.Stream.lastValueR_eq]); (try rfl); done)

def anthropicUsageR (us : Usage) : Option Json → Usage
  | some u =>
    if u.members?.isSome then
      ⟨setNatR us.inputTokens u "input_tokens", setNatR us.outputTokens u "output_tokens",
       setNatR us.cachedInputTokens u "cache_read_input_tokens", none⟩
    else us
  | none => us

theorem anthropicUsageR_eq : @_root_.Spec.Stream.anthropicUsageR = @_root_.Spec.Stream.anthropicUsage := by
  first
  | (delta _root_.Spec.Stream.anthropicUsageR; (try simp only [Spec.Stream.setNatR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.anthropicUsageR _root_.Spec.Stream.anthropicUsage; (try simp only [Spec.Stream.setNatR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.anthropicUsageR _root_.Spec.Stream.anthropicUsageR._f _root_.Spec.Stream.anthropicUsage _root_.Spec.Stream.anthropicUsage._f; (try simp only [Spec.Stream.setNatR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.anthropicUsageR _root_.Spec.Stream.anthropicUsageR._unary _root_.Spec.Stream.anthropicUsage _root_.Spec.Stream.anthropicUsage._unary; (try simp only [Spec.Stream.setNatR_eq]); (try rfl); done)

def anthropicMeterR (st : St) (u : Option Json) : St :=
  match u.bind members? with
  | some _ => st.meterR "usage" (Anthropic.addUsageR ((st.reported.get? "usage").getD (objOfR [])) u)
  | none => st

theorem anthropicMeterR_eq : @_root_.Spec.Stream.anthropicMeterR = @_root_.Spec.Stream.anthropicMeter := by
  first
  | (delta _root_.Spec.Stream.anthropicMeterR; (try simp only [Spec.Anthropic.addUsageR_eq, Spec.Json.objOfR_eq, Spec.StreamState.meterR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.anthropicMeterR _root_.Spec.Stream.anthropicMeter; (try simp only [Spec.Anthropic.addUsageR_eq, Spec.Json.objOfR_eq, Spec.StreamState.meterR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.anthropicMeterR _root_.Spec.Stream.anthropicMeterR._f _root_.Spec.Stream.anthropicMeter _root_.Spec.Stream.anthropicMeter._f; (try simp only [Spec.Anthropic.addUsageR_eq, Spec.Json.objOfR_eq, Spec.StreamState.meterR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.anthropicMeterR _root_.Spec.Stream.anthropicMeterR._unary _root_.Spec.Stream.anthropicMeter _root_.Spec.Stream.anthropicMeter._unary; (try simp only [Spec.Anthropic.addUsageR_eq, Spec.Json.objOfR_eq, Spec.StreamState.meterR_eq]); (try rfl); done)

def anthropicDeltaR (st : St) (key : String) (b : OpenBlock) (x : Part) (d : Json) : _root_.Spec.Stream.Step :=
  let bad : _root_.Spec.Stream.Step := .error (.malformed "content_block_delta")
  let ty := (d.getStr "type").getD ""
  let want : String :=
    if b.toolIndex.isSome || b.sealed != "" then "input_json_delta"
    else match x.common with
      | .text _ => "text_delta"
      | .reasoning _ => "thinking_delta"
      | _ => ""
  if !["text_delta", "thinking_delta", "signature_delta", "input_json_delta"].contains ty then .ok (st, []) else
  if ty = "signature_delta" ∧ want = "thinking_delta" then
    match d.getStr "signature" with
    | some g => .ok (st.resealR key fun _ => g, [])
    | none => bad
  else if ty ≠ want then bad else
  match (d.getStr (if ty = "input_json_delta" then "partial_json" else if ty = "text_delta" then "text" else "thinking")) with
  | some s =>
    if ty = "text_delta" ∧ s ≠ "" ∧ st.textAfterR b.position then .error (.malformed "a text delta out of order")
    else .ok (if ty = "input_json_delta" then st.argsR key s else st.growR key s)
  | none => bad

theorem anthropicDeltaR_eq : @_root_.Spec.Stream.anthropicDeltaR = @_root_.Spec.Stream.anthropicDelta := by
  first
  | (delta _root_.Spec.Stream.anthropicDeltaR; (try simp only [Spec.StreamState.argsR_eq, Spec.StreamState.growR_eq, Spec.StreamState.resealR_eq, Spec.StreamState.textAfterR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.anthropicDeltaR _root_.Spec.Stream.anthropicDelta; (try simp only [Spec.StreamState.argsR_eq, Spec.StreamState.growR_eq, Spec.StreamState.resealR_eq, Spec.StreamState.textAfterR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.anthropicDeltaR _root_.Spec.Stream.anthropicDeltaR._f _root_.Spec.Stream.anthropicDelta _root_.Spec.Stream.anthropicDelta._f; (try simp only [Spec.StreamState.argsR_eq, Spec.StreamState.growR_eq, Spec.StreamState.resealR_eq, Spec.StreamState.textAfterR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.anthropicDeltaR _root_.Spec.Stream.anthropicDeltaR._unary _root_.Spec.Stream.anthropicDelta _root_.Spec.Stream.anthropicDelta._unary; (try simp only [Spec.StreamState.argsR_eq, Spec.StreamState.growR_eq, Spec.StreamState.resealR_eq, Spec.StreamState.textAfterR_eq]); (try rfl); done)

def anthropicEndR (st : St) : Except Fail Reply :=
  if !st.finished then .error .interrupted else
  match st.refusal with
  | some (why, code) => .ok (.refused why code)
  | none =>
    match st.stop with
    | none => .error (.malformed "a message without content and stop_reason")
    | some sr => .ok (.turn ⟨.assistant, st.closeCallsR.turnPartsR⟩ sr st.usage)

theorem anthropicEndR_eq : @_root_.Spec.Stream.anthropicEndR = @_root_.Spec.Stream.anthropicEnd := by
  first
  | (delta _root_.Spec.Stream.anthropicEndR; (try simp only [Spec.StreamState.closeCallsR_eq, Spec.StreamState.turnPartsR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.anthropicEndR _root_.Spec.Stream.anthropicEnd; (try simp only [Spec.StreamState.closeCallsR_eq, Spec.StreamState.turnPartsR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.anthropicEndR _root_.Spec.Stream.anthropicEndR._f _root_.Spec.Stream.anthropicEnd _root_.Spec.Stream.anthropicEnd._f; (try simp only [Spec.StreamState.closeCallsR_eq, Spec.StreamState.turnPartsR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.anthropicEndR _root_.Spec.Stream.anthropicEndR._unary _root_.Spec.Stream.anthropicEnd _root_.Spec.Stream.anthropicEnd._unary; (try simp only [Spec.StreamState.closeCallsR_eq, Spec.StreamState.turnPartsR_eq]); (try rfl); done)

def geminiPartR (st : St) (first : Bool) (g : Gemini.GPart) : St × List Delta :=
  let joined : Option (St × List Delta) :=
    match first, st.partR (st.parts.size - 1), g with
    | true, some x, ⟨.text b, th, sig⟩ =>
      if joinable x th && st.parts.size > 0 then
        some (st.setPart (st.parts.size - 1) (Gemini.neutral (tag st) ⟨.text (textOf x ++ b), th, sig⟩),
              if th then [.reasoning b] else [.text b])
      else none
    | _, _, _ => none
  match joined with
  | some r => r
  | none =>
    let x := Gemini.neutral (tag st) g
    let args := match g.data with
      | .call _ a _ => (Json.obj a).compactR
      | _ => ""
    st.addWhole (st.turnPartsR.filter (!nothing ·)).length x args

theorem geminiPartR_eq : @_root_.Spec.Stream.geminiPartR = @_root_.Spec.Stream.geminiPart := by
  first
  | (delta _root_.Spec.Stream.geminiPartR; (try simp only [Spec.Json.compactR_eq, Spec.StreamState.partR_eq, Spec.StreamState.turnPartsR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.geminiPartR _root_.Spec.Stream.geminiPart; (try simp only [Spec.Json.compactR_eq, Spec.StreamState.partR_eq, Spec.StreamState.turnPartsR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.geminiPartR _root_.Spec.Stream.geminiPartR._f _root_.Spec.Stream.geminiPart _root_.Spec.Stream.geminiPart._f; (try simp only [Spec.Json.compactR_eq, Spec.StreamState.partR_eq, Spec.StreamState.turnPartsR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.geminiPartR _root_.Spec.Stream.geminiPartR._unary _root_.Spec.Stream.geminiPart _root_.Spec.Stream.geminiPart._unary; (try simp only [Spec.Json.compactR_eq, Spec.StreamState.partR_eq, Spec.StreamState.turnPartsR_eq]); (try rfl); done)

def geminiImagesR (st : St) (ps : List Gemini.GPart) : St :=
  let new := ps.filterMap fun g => match g.data with
    | .inline m _ => if m.startsWith "image/" then some (objOfR [("inlineData", objOfR [("mimeType", .str m)])]) else none
    | _ => none
  if new.isEmpty then st else
  let old := (((st.reported.get? "candidates").bind items?R).bind List.head?).bind (·.path ["content", "parts"])
  st.meterR "candidates" (arrOfR [objOfR [("content", objOfR [("parts", arrOfR (((old.bind items?R).getD []) ++ new))])]])

theorem geminiImagesR_eq : @_root_.Spec.Stream.geminiImagesR = @_root_.Spec.Stream.geminiImages := by
  first
  | (delta _root_.Spec.Stream.geminiImagesR; (try simp only [Spec.Json.arrOfR_eq, Spec.Json.items?R_eq, Spec.Json.objOfR_eq, Spec.StreamState.meterR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.geminiImagesR _root_.Spec.Stream.geminiImages; (try simp only [Spec.Json.arrOfR_eq, Spec.Json.items?R_eq, Spec.Json.objOfR_eq, Spec.StreamState.meterR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.geminiImagesR _root_.Spec.Stream.geminiImagesR._f _root_.Spec.Stream.geminiImages _root_.Spec.Stream.geminiImages._f; (try simp only [Spec.Json.arrOfR_eq, Spec.Json.items?R_eq, Spec.Json.objOfR_eq, Spec.StreamState.meterR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.geminiImagesR _root_.Spec.Stream.geminiImagesR._unary _root_.Spec.Stream.geminiImages _root_.Spec.Stream.geminiImages._unary; (try simp only [Spec.Json.arrOfR_eq, Spec.Json.items?R_eq, Spec.Json.objOfR_eq, Spec.StreamState.meterR_eq]); (try rfl); done)

def geminiEndR (st : St) : Except Fail Reply :=
  if !st.finished then .error .interrupted else
  match st.refusal with
  | some (why, code) => .ok (.refused why code)
  | none =>
    let ps := st.turnPartsR.filter (!nothing ·)
    let sr := match st.stop with
      | some .endTurn => if ps.any Part.isCall then .toolUse else .endTurn
      | some s => s
      | none => .other
    .ok (.turn ⟨.assistant, ps⟩ sr st.usage)

theorem geminiEndR_eq : @_root_.Spec.Stream.geminiEndR = @_root_.Spec.Stream.geminiEnd := by
  first
  | (delta _root_.Spec.Stream.geminiEndR; (try simp only [Spec.StreamState.turnPartsR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.geminiEndR _root_.Spec.Stream.geminiEnd; (try simp only [Spec.StreamState.turnPartsR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.geminiEndR _root_.Spec.Stream.geminiEndR._f _root_.Spec.Stream.geminiEnd _root_.Spec.Stream.geminiEnd._f; (try simp only [Spec.StreamState.turnPartsR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.geminiEndR _root_.Spec.Stream.geminiEndR._unary _root_.Spec.Stream.geminiEnd _root_.Spec.Stream.geminiEnd._unary; (try simp only [Spec.StreamState.turnPartsR_eq]); (try rfl); done)

def responsesMeterR (r : Json) : Json.Members :=
  let counted := ["image_generation_call", "web_search_call", "file_search_call", "code_interpreter_call"]
  let outs := ((r.getArrR "output").getD []).filter fun o => counted.contains ((o.getStr "type").getD "")
  Json.Members.ofListR (((r.field? "usage").map fun u => ("usage", u)).toList
    ++ (if outs.isEmpty then [] else [("output", arrOfR (outs.map fun o => objOfR [("type", (o.field? "type").getD .null)]))]))

theorem responsesMeterR_eq : @_root_.Spec.Stream.responsesMeterR = @_root_.Spec.Stream.responsesMeter := by
  first
  | (delta _root_.Spec.Stream.responsesMeterR; (try simp only [Spec.Json.Members.ofListR_eq, Spec.Json.arrOfR_eq, Spec.Json.getArrR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.responsesMeterR _root_.Spec.Stream.responsesMeter; (try simp only [Spec.Json.Members.ofListR_eq, Spec.Json.arrOfR_eq, Spec.Json.getArrR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.responsesMeterR _root_.Spec.Stream.responsesMeterR._f _root_.Spec.Stream.responsesMeter _root_.Spec.Stream.responsesMeter._f; (try simp only [Spec.Json.Members.ofListR_eq, Spec.Json.arrOfR_eq, Spec.Json.getArrR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.responsesMeterR _root_.Spec.Stream.responsesMeterR._unary _root_.Spec.Stream.responsesMeter _root_.Spec.Stream.responsesMeter._unary; (try simp only [Spec.Json.Members.ofListR_eq, Spec.Json.arrOfR_eq, Spec.Json.getArrR_eq, Spec.Json.objOfR_eq]); (try rfl); done)

def itemAgreesR (st : St) (i : Nat) (it : Json) : Bool :=
  match it.getStr "type" with
  | some "message" =>
    match st.block "text" with
    | some b =>
      match st.part b.position with
      | some ⟨.text t, _, _⟩ => (charsR t).isPrefixOf (charsR (Responses.textsR "" (it.field? "content")))
      | _ => true
    | none => true
  | some "function_call" =>
    match st.block (toString i) with
    | some b =>
      match b.toolIndex with
      | some k =>
        match st.calls[k]? with
        | some sc =>
          (it.getStr "call_id").all (· == sc.id) && (it.getStr "name").all (· == sc.name) &&
            (b.arguments == "" ||
              (it.getStr "arguments").all fun a => Client.argsFitR b.arguments (argsObjectR a))
        | none => true
      | none => true
    | none => true
  | _ => true

theorem itemAgreesR_eq : @_root_.Spec.Stream.itemAgreesR = @_root_.Spec.Stream.itemAgrees := by
  funext st i it
  simp only [itemAgreesR, itemAgrees, charsR_eq, Spec.Responses.textsR_eq, Spec.argsObjectR_eq,
    Spec.Client.argsFitR_eq]
  rfl

def responsesR (st : St) (e : Json) : _root_.Spec.Stream.Step :=
  if st.finished then .ok (st, []) else
  let i := (e.getNat "output_index").getD 0
  let delta := (e.getStr "delta").getD ""
  match e.getStr "type" with
  | some "response.output_item.added" =>
    let it := (e.field? "item").getD .null
    if it.getStr "type" = some "function_call" then
      .ok ((st.retire (toString i)).addCall (toString i) i ⟨.toolCall ((it.getStr "call_id").getD "") ((it.getStr "name").getD "") .nil, none, false⟩
        ((it.getStr "arguments").getD ""))
    else if it.getStr "type" = some "message" then .ok (st.dropBlock "text", [])
    else .ok (st, [])
  | some "response.output_item.done" =>
    if itemAgreesR st i ((e.field? "item").getD .null) then .ok (st, [])
    else .error (.malformed "a stream whose events do not add up as they arrive")
  | some "response.function_call_arguments.delta" => .ok (st.argsR (toString i) delta)
  | some "response.output_text.delta" => .ok (st.textR delta)
  | some "response.reasoning_text.delta" | some "response.reasoning_summary_text.delta" => .ok (st, [.reasoning delta])
  | some "response.completed" | some "response.incomplete" | some "response.failed" =>
    let r := (e.field? "response").getD .null
    let st := { st with reported := responsesMeterR r }
    match Responses.decodeR st.setup.profile.module (stripEnvelopeR r) with
    | .ok (.turn t sr u) =>
      .ok ({ st.setBlock ⟨"response", st.parts.size, "", "", none⟩ with
               parts := st.parts ++ t.parts.toArray.map (keepPart st), stop := some sr, usage := u, finished := true }, [])
    | .ok (.refused why code) => .ok ({ st with refusal := some (why, code), finished := true }, [])
    | .error f => .error f
  | some "error" => .error (Fail.inBand Responses.classifyR e)
  | _ => .ok (st, [])

theorem responsesR_eq : @_root_.Spec.Stream.responsesR = @_root_.Spec.Stream.responses := by
  first
  | (delta _root_.Spec.Stream.responsesR; (try simp only [Spec.Stream.itemAgreesR_eq, Spec.Responses.classifyR_eq, Spec.Responses.decodeR_eq, Spec.Stream.responsesMeterR_eq, Spec.StreamState.argsR_eq, Spec.StreamState.textR_eq, Spec.stripEnvelopeR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.responsesR _root_.Spec.Stream.responses; (try simp only [Spec.Stream.itemAgreesR_eq, Spec.Responses.classifyR_eq, Spec.Responses.decodeR_eq, Spec.Stream.responsesMeterR_eq, Spec.StreamState.argsR_eq, Spec.StreamState.textR_eq, Spec.stripEnvelopeR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.responsesR _root_.Spec.Stream.responsesR._f _root_.Spec.Stream.responses _root_.Spec.Stream.responses._f; (try simp only [Spec.Stream.itemAgreesR_eq, Spec.Responses.classifyR_eq, Spec.Responses.decodeR_eq, Spec.Stream.responsesMeterR_eq, Spec.StreamState.argsR_eq, Spec.StreamState.textR_eq, Spec.stripEnvelopeR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.responsesR _root_.Spec.Stream.responsesR._unary _root_.Spec.Stream.responses _root_.Spec.Stream.responses._unary; (try simp only [Spec.Stream.itemAgreesR_eq, Spec.Responses.classifyR_eq, Spec.Responses.decodeR_eq, Spec.Stream.responsesMeterR_eq, Spec.StreamState.argsR_eq, Spec.StreamState.textR_eq, Spec.stripEnvelopeR_eq]); (try rfl); done)

def shownAgreeR (st : St) (t : Turn) : Bool :=
  let calls := Client.calls t
  let shown := charsR (String.join (st.shownParts.filterMap fun x => match x.common with
    | .text s => some s
    | _ => none))
  _root_.Decidable.decide (st.calls.size ≤ calls.length) && shown.isPrefixOf (charsR (Client.content t)) &&
    (List.range st.calls.size).all fun i =>
      match st.calls[i]?, calls[i]? with
      | some sc, some (id, n, a) =>
        sc.id == id && sc.name == n &&
          (!sc.argsShown ||
            match st.blocks.find? (·.toolIndex == some i) with
            | some b => Client.argsFitR b.arguments a
            | none => true)
      | _, _ => true

theorem shownAgreeR_eq : @_root_.Spec.Stream.shownAgreeR = @_root_.Spec.Stream.shownAgree := by
  funext st t
  simp only [shownAgreeR, shownAgree, charsR_eq, Spec.Client.argsFitR_eq]
  rfl

def responsesEndR (st : St) : Except Fail Reply :=
  if !st.finished then .error .interrupted else
  match st.refusal with
  | some (why, code) => .ok (.refused why code)
  | none =>
    let t : Turn := ⟨.assistant, st.turnPartsR.drop st.boundary⟩
    if shownAgreeR st t then .ok (.turn t (st.stop.getD .endTurn) st.usage)
    else .error (.malformed "a stream whose events do not add up as they arrive")

theorem responsesEndR_eq : @_root_.Spec.Stream.responsesEndR = @_root_.Spec.Stream.responsesEnd := by
  first
  | (delta _root_.Spec.Stream.responsesEndR; (try simp only [Spec.StreamState.turnPartsR_eq, Spec.Stream.shownAgreeR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.responsesEndR _root_.Spec.Stream.responsesEnd; (try simp only [Spec.StreamState.turnPartsR_eq, Spec.Stream.shownAgreeR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.responsesEndR _root_.Spec.Stream.responsesEndR._f _root_.Spec.Stream.responsesEnd _root_.Spec.Stream.responsesEnd._f; (try simp only [Spec.StreamState.turnPartsR_eq, Spec.Stream.shownAgreeR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.responsesEndR _root_.Spec.Stream.responsesEndR._unary _root_.Spec.Stream.responsesEnd _root_.Spec.Stream.responsesEnd._unary; (try simp only [Spec.StreamState.turnPartsR_eq]); (try rfl); done)

def converseAddR (st : St) (key : String) (dl : Json) : _root_.Spec.Stream.Step :=
  let bad : _root_.Spec.Stream.Step := .error (.malformed "contentBlockDelta")
  let rc := dl.field? "reasoningContent"
  match st.block key with
  | none => bad
  | some b =>
    match st.partR b.position with
    | none => bad
    | some x =>
      match x.common with
      | .text _ => match dl.getStr "text" with
        | some t =>
          if t ≠ "" ∧ st.textAfterR b.position then .error (.malformed "a text delta out of order")
          else .ok (st.growR key t)
        | none => bad
      | .toolCall .. => match (dl.field? "toolUse").bind (·.getStr "input") with
        | some f => .ok (st.argsR key f)
        | none => bad
      | .reasoning _ => match rc.bind (·.getStr "text"), rc.bind (·.getStr "signature") with
        | some t, _ => .ok (st.growR key t)
        | none, some g => .ok (st.resealR key (· ++ g), [])
        | none, none => bad
      | _ => match rc.bind (·.getStr "redactedContent") with
        | some r => .ok (st.resealR key (· ++ r), [])
        | none => bad

theorem converseAddR_eq : @_root_.Spec.Stream.converseAddR = @_root_.Spec.Stream.converseAdd := by
  first
  | (delta _root_.Spec.Stream.converseAddR; (try simp only [Spec.StreamState.argsR_eq, Spec.StreamState.growR_eq, Spec.StreamState.partR_eq, Spec.StreamState.resealR_eq, Spec.StreamState.textAfterR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.converseAddR _root_.Spec.Stream.converseAdd; (try simp only [Spec.StreamState.argsR_eq, Spec.StreamState.growR_eq, Spec.StreamState.partR_eq, Spec.StreamState.resealR_eq, Spec.StreamState.textAfterR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.converseAddR _root_.Spec.Stream.converseAddR._f _root_.Spec.Stream.converseAdd _root_.Spec.Stream.converseAdd._f; (try simp only [Spec.StreamState.argsR_eq, Spec.StreamState.growR_eq, Spec.StreamState.partR_eq, Spec.StreamState.resealR_eq, Spec.StreamState.textAfterR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.converseAddR _root_.Spec.Stream.converseAddR._unary _root_.Spec.Stream.converseAdd _root_.Spec.Stream.converseAdd._unary; (try simp only [Spec.StreamState.argsR_eq, Spec.StreamState.growR_eq, Spec.StreamState.partR_eq, Spec.StreamState.resealR_eq, Spec.StreamState.textAfterR_eq]); (try rfl); done)

def converseR (st : St) (e : Json) : _root_.Spec.Stream.Step :=
  match e.field? "contentBlockStop" with
  | some s =>
    match s.getNat "contentBlockIndex" with
    | some i => .ok (st.endBlock (toString i), [])
    | none => .ok (st, [])
  | none =>
  match e.field? "contentBlockStart", e.field? "contentBlockDelta", e.field? "messageStop", e.field? "metadata" with
  | some s, _, _, _ =>
    match s.getNat "contentBlockIndex", s.path ["start", "toolUse"] with
    | some i, some u =>
      match u.getStr "toolUseId", u.getStr "name" with
      | some id, some n =>
        if i = st.opened then .ok (st.addCall (toString i) st.parts.size ⟨.toolCall id n .nil, none, false⟩ "")
        else .error (.malformed "a content block out of order")
      | _, _ => .error (.malformed "contentBlockStart")
    | _, _ => .ok (st, [])
  | none, some d, _, _ =>
    match d.getNat "contentBlockIndex", d.field? "delta" with
    | some i, some dl =>
      if i < st.opened then converseAddR st (toString i) dl
      else if i = st.opened then converseNew st (toString i) dl
      else .error (.malformed "a content block out of order")
    | _, _ => .error (.malformed "contentBlockDelta")
  | none, none, some m, _ =>
    let sr := (m.getStr "stopReason").getD ""
    .ok ({ st with stop := some (Converse.stopReason sr), finished := true,
                   refusal := if sr = "guardrail_intervened" ∨ sr = "content_filtered" then some (.policy, some sr) else none }, [])
  | none, none, none, some m =>
    match m.field? "usage" with
    | some u => .ok ({ st.meterR "usage" u with usage := Converse.usage (objOfR [("usage", u)]) }, [])
    | none => .ok (st, [])
  | none, none, none, none => .ok (st, [])

theorem converseR_eq : @_root_.Spec.Stream.converseR = @_root_.Spec.Stream.converse := by
  first
  | (delta _root_.Spec.Stream.converseR; (try simp only [Spec.Json.objOfR_eq, Spec.Stream.converseAddR_eq, Spec.StreamState.meterR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.converseR _root_.Spec.Stream.converse; (try simp only [Spec.Json.objOfR_eq, Spec.Stream.converseAddR_eq, Spec.StreamState.meterR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.converseR _root_.Spec.Stream.converseR._f _root_.Spec.Stream.converse _root_.Spec.Stream.converse._f; (try simp only [Spec.Json.objOfR_eq, Spec.Stream.converseAddR_eq, Spec.StreamState.meterR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.converseR _root_.Spec.Stream.converseR._unary _root_.Spec.Stream.converse _root_.Spec.Stream.converse._unary; (try simp only [Spec.Json.objOfR_eq, Spec.Stream.converseAddR_eq, Spec.StreamState.meterR_eq]); (try rfl); done)

def converseEndR (st : St) : Except Fail Reply :=
  if !st.finished then .error .interrupted else
  match st.refusal with
  | some (why, code) => .ok (.refused why code)
  | none => .ok (.turn ⟨.assistant, st.closeCallsR.turnPartsR⟩ (st.stop.getD .other) st.usage)

theorem converseEndR_eq : @_root_.Spec.Stream.converseEndR = @_root_.Spec.Stream.converseEnd := by
  first
  | (delta _root_.Spec.Stream.converseEndR; (try simp only [Spec.StreamState.closeCallsR_eq, Spec.StreamState.turnPartsR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.converseEndR _root_.Spec.Stream.converseEnd; (try simp only [Spec.StreamState.closeCallsR_eq, Spec.StreamState.turnPartsR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.converseEndR _root_.Spec.Stream.converseEndR._f _root_.Spec.Stream.converseEnd _root_.Spec.Stream.converseEnd._f; (try simp only [Spec.StreamState.closeCallsR_eq, Spec.StreamState.turnPartsR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.converseEndR _root_.Spec.Stream.converseEndR._unary _root_.Spec.Stream.converseEnd _root_.Spec.Stream.converseEnd._unary; (try simp only [Spec.StreamState.closeCallsR_eq, Spec.StreamState.turnPartsR_eq]); (try rfl); done)

def chatCallR (acc : St × List Delta) (d : Json) : Option (St × List Delta) := do
  let (st, ds) := acc
  let i ← d.getNat "index"
  let fn := (d.field? "function").getD (objOfR [])
  let key := "call" ++ toString i
  let frag := (fn.getStr "arguments").getD ""
  match st.block key with
  | some b =>
    let st := match st.partR b.position with
      | some x => st.setPart b.position (match x.common with
        | .toolCall id n a => { x with common := .toolCall ((d.getStr "id").getD id) ((fn.getStr "name").getD n) a }
        | _ => x)
      | none => st
    let (st, ds') := st.argsR key frag
    pure (st, ds ++ ds')
  | none =>
    if i = st.toolCalls then
      let (st, ds') := st.addCall key st.parts.size
        ⟨.toolCall ((d.getStr "id").getD "") ((fn.getStr "name").getD "") .nil, none, false⟩ frag
      pure (st, ds ++ ds')
    else none

theorem chatCallR_eq : @_root_.Spec.Stream.chatCallR = @_root_.Spec.Stream.chatCall := by
  first
  | (delta _root_.Spec.Stream.chatCallR; (try simp only [Spec.Json.objOfR_eq, Spec.StreamState.argsR_eq, Spec.StreamState.partR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.chatCallR _root_.Spec.Stream.chatCall; (try simp only [Spec.Json.objOfR_eq, Spec.StreamState.argsR_eq, Spec.StreamState.partR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.chatCallR _root_.Spec.Stream.chatCallR._f _root_.Spec.Stream.chatCall _root_.Spec.Stream.chatCall._f; (try simp only [Spec.Json.objOfR_eq, Spec.StreamState.argsR_eq, Spec.StreamState.partR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.chatCallR _root_.Spec.Stream.chatCallR._unary _root_.Spec.Stream.chatCall _root_.Spec.Stream.chatCall._unary; (try simp only [Spec.Json.objOfR_eq, Spec.StreamState.argsR_eq, Spec.StreamState.partR_eq]); (try rfl); done)

def chatR (st : St) (e : Json) : _root_.Spec.Stream.Step :=
  if e = .str "[DONE]" then .ok ({ st with finished := true }, []) else
  if (e.getObj "error").isSome then .error (Fail.inBand Chat.classifyR e) else
  let st := match e.getObj "usage" with
    | some u => { st.meterR "usage" (.obj u) with usage := Chat.usage (objOfR [("usage", .obj u)]) }
    | none => st
  match (e.getArrR "choices").bind List.head? with
  | none => .ok (st, [])
  | some ch =>
    let st := match ch.getStr "finish_reason" with
      | some fr =>
        let why : Option (RefusalReason × Option String) :=
          if fr = "content_filter" then some (.policy, some "content_filter")
          else if (st.block "refusal").isSome then some (.policy, none) else none
        { st with stop := some (Chat.stopReason fr), refusal := why }
      | none => st
    match ch.field? "delta" with
    | none => .ok (st, [])
    | some d =>
      let (th, tx) := match d.getArrR "content" with
        | some cs => Chat.chunksR cs
        | none => ("", (d.getStr "content").getD "")
      let str := fun (k : String) => (d.getStr k).getD ""
      let details := String.join (((d.getArrR "reasoning_details").getD []).map fun j => "," ++ j.compactR)
      let (st, ds1) := match Chat.flavor st.setup.profile.module with
        | .dialect .reasoningContent _ => st.reasonR (str "reasoning_content") ""
        | .dialect .reasoning _ => st.reasonR (str "reasoning") ""
        | .dialect .reasoningDetails _ => st.reasonR (str "reasoning") details
        | .dialect .encryptedOnMessage _ => st.reasonR (str "reasoning_content") (str "encrypted_content")
        | .mistral => st.reasonR th ""
        | _ => (st, [])
      let (st, ds2) := match Chat.flavor st.setup.profile.module with
        | .dialect .think _ => st.thinkTextR tx
        | _ => st.textR tx
      let st := if str "refusal" = "" then st else
        { st.setBlock ⟨"refusal", 0, "", "", none⟩ with refusal := st.refusal.or (some (.policy, none)) }
      let lp : List Delta := match st.setup.profile.module, ch.field? "logprobs" with
        | .chat _ _, some j => if j = .null then [] else [.logprobs j]
        | _, _ => []
      match ((d.getArrR "tool_calls").getD []).foldlM chatCallR (st, []) with
      | some (st, ds3) => .ok (st, ds1 ++ ds2 ++ ds3 ++ lp)
      | none => .error (.malformed "a tool call delta")

theorem chatR_eq : @_root_.Spec.Stream.chatR = @_root_.Spec.Stream.chat := by
  first
  | (delta _root_.Spec.Stream.chatR; (try simp only [Spec.Chat.chunksR_eq, Spec.Chat.classifyR_eq, Spec.Json.compactR_eq, Spec.Json.getArrR_eq, Spec.Json.objOfR_eq, Spec.Stream.chatCallR_eq, Spec.StreamState.meterR_eq, Spec.StreamState.reasonR_eq, Spec.StreamState.textR_eq, Spec.StreamState.thinkTextR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.chatR _root_.Spec.Stream.chat; (try simp only [Spec.Chat.chunksR_eq, Spec.Chat.classifyR_eq, Spec.Json.compactR_eq, Spec.Json.getArrR_eq, Spec.Json.objOfR_eq, Spec.Stream.chatCallR_eq, Spec.StreamState.meterR_eq, Spec.StreamState.reasonR_eq, Spec.StreamState.textR_eq, Spec.StreamState.thinkTextR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.chatR _root_.Spec.Stream.chatR._f _root_.Spec.Stream.chat _root_.Spec.Stream.chat._f; (try simp only [Spec.Chat.chunksR_eq, Spec.Chat.classifyR_eq, Spec.Json.compactR_eq, Spec.Json.getArrR_eq, Spec.Json.objOfR_eq, Spec.Stream.chatCallR_eq, Spec.StreamState.meterR_eq, Spec.StreamState.reasonR_eq, Spec.StreamState.textR_eq, Spec.StreamState.thinkTextR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.chatR _root_.Spec.Stream.chatR._unary _root_.Spec.Stream.chat _root_.Spec.Stream.chat._unary; (try simp only [Spec.Chat.chunksR_eq, Spec.Chat.classifyR_eq, Spec.Json.compactR_eq, Spec.Json.getArrR_eq, Spec.Json.objOfR_eq, Spec.Stream.chatCallR_eq, Spec.StreamState.meterR_eq, Spec.StreamState.reasonR_eq, Spec.StreamState.textR_eq, Spec.StreamState.thinkTextR_eq]); (try rfl); done)

def chatEndR (st : St) : Except Fail Reply :=
  if !st.finished then .error .interrupted else
  match st.refusal with
  | some (why, code) => .ok (.refused why code)
  | none =>
    let st := st.closeCallsR
    let ps := st.turnPartsR
    let rs := (ps.filter Part.isReasoning).filterMap fun x =>
      match Chat.flavor st.setup.profile.module with
      | .dialect .reasoningDetails _ =>
        if x.payload = "" then some x
        else some { x with sealed := x.sealed.map fun s => { s with payload := "[" ++ strOf (x.payload.toList.drop 1) ++ "]" } }
      | _ => some x
    let all := rs ++ joinTexts (ps.filter Part.isText) ++ ps.filter Part.isCall
    .ok (.turn ⟨.assistant, all⟩ (st.stop.getD (Chat.stopReason "")) st.usage)

theorem chatEndR_eq : @_root_.Spec.Stream.chatEndR = @_root_.Spec.Stream.chatEnd := by
  first
  | (delta _root_.Spec.Stream.chatEndR; (try simp only [Spec.StreamState.closeCallsR_eq, Spec.StreamState.turnPartsR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.chatEndR _root_.Spec.Stream.chatEnd; (try simp only [Spec.StreamState.closeCallsR_eq, Spec.StreamState.turnPartsR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.chatEndR _root_.Spec.Stream.chatEndR._f _root_.Spec.Stream.chatEnd _root_.Spec.Stream.chatEnd._f; (try simp only [Spec.StreamState.closeCallsR_eq, Spec.StreamState.turnPartsR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.chatEndR _root_.Spec.Stream.chatEndR._unary _root_.Spec.Stream.chatEnd _root_.Spec.Stream.chatEnd._unary; (try simp only [Spec.StreamState.closeCallsR_eq, Spec.StreamState.turnPartsR_eq]); (try rfl); done)

def cohereR (st : St) (e : Json) : _root_.Spec.Stream.Step :=
  let c := (e.path ["delta", "message", "content"]).getD (objOfR [])
  let tc := (e.path ["delta", "message", "tool_calls"]).getD (objOfR [])
  let tcStr := fun (p : List String) => ((tc.path p).bind str?).getD ""
  match e.getStr "type" with
  | some "content-start" =>
    let x : Part := match c.getStr "thinking" with
      | some s => ⟨.reasoning s, some ⟨tag st, "t"⟩, false⟩
      | none => ⟨.text ((c.getStr "text").getD ""), none, false⟩
    .ok ((st.setBlock ⟨"content", st.parts.size, "", "", none⟩).push x, shown x (textOf x))
  | some "content-delta" =>
    match st.block "content" with
    | some b =>
      let kind := match st.partR b.position with
        | some ⟨.reasoning _, _, _⟩ => "thinking"
        | _ => "text"
      let s := (c.getStr kind).getD ""
      if kind = "text" ∧ s ≠ "" ∧ st.textAfterR b.position then .error (.malformed "a text delta out of order")
      else .ok (st.growR "content" s)
    | none => .error (.malformed "content-delta before content-start")
  | some "tool-plan-delta" =>
    let s := ((e.path ["delta", "message", "tool_plan"]).bind str?).getD ""
    if s = "" then .ok (st, []) else
    match st.block "plan" with
    | some _ => .ok (st.growR "plan" s)
    | none => .ok (st.add "plan" ⟨.reasoning s, some ⟨tag st, "p"⟩, false⟩)
  | some "tool-call-start" =>
    .ok (st.addCall ("call" ++ toString st.toolCalls) st.parts.size
      ⟨.toolCall ((tc.getStr "id").getD "") (tcStr ["function", "name"]) .nil, none, false⟩ (tcStr ["function", "arguments"]))
  | some "tool-call-delta" =>
    if st.toolCalls = 0 then .error (.malformed "tool-call-delta before tool-call-start")
    else .ok (st.argsR ("call" ++ toString (st.toolCalls - 1)) (tcStr ["function", "arguments"]))
  | some "message-end" =>
    let fr := ((e.path ["delta", "finish_reason"]).bind str?).getD ""
    .ok ({ st with stop := some (Cohere.stopReason false fr), finished := true,
                   refusal := if fr = "ERROR_TOXIC" then some (.policy, some fr) else none,
                   usage := match e.path ["delta", "usage"] with
                     | some u => Cohere.usage (objOfR [("usage", u)])
                     | none => Usage.none,
                   reported := match e.path ["delta", "usage"] with
                     | some u => ((setMemberR "usage" u (.obj st.reported)).members?).getD .nil
                     | none => st.reported }, [])
  | _ => .ok (st, [])

theorem cohereR_eq : @_root_.Spec.Stream.cohereR = @_root_.Spec.Stream.cohere := by
  first
  | (delta _root_.Spec.Stream.cohereR; (try simp only [Spec.Json.objOfR_eq, Spec.StreamState.argsR_eq, Spec.StreamState.growR_eq, Spec.StreamState.partR_eq, Spec.StreamState.textAfterR_eq, Spec.setMemberR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.cohereR _root_.Spec.Stream.cohere; (try simp only [Spec.Json.objOfR_eq, Spec.StreamState.argsR_eq, Spec.StreamState.growR_eq, Spec.StreamState.partR_eq, Spec.StreamState.textAfterR_eq, Spec.setMemberR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.cohereR _root_.Spec.Stream.cohereR._f _root_.Spec.Stream.cohere _root_.Spec.Stream.cohere._f; (try simp only [Spec.Json.objOfR_eq, Spec.StreamState.argsR_eq, Spec.StreamState.growR_eq, Spec.StreamState.partR_eq, Spec.StreamState.textAfterR_eq, Spec.setMemberR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.cohereR _root_.Spec.Stream.cohereR._unary _root_.Spec.Stream.cohere _root_.Spec.Stream.cohere._unary; (try simp only [Spec.Json.objOfR_eq, Spec.StreamState.argsR_eq, Spec.StreamState.growR_eq, Spec.StreamState.partR_eq, Spec.StreamState.textAfterR_eq, Spec.setMemberR_eq]); (try rfl); done)

def cohereEndR (st : St) : Except Fail Reply :=
  if !st.finished then .error .interrupted else
  match st.refusal with
  | some (why, code) => .ok (.refused why code)
  | none =>
    let st := st.closeCallsR
    let ps := st.turnPartsR
    let all := ps.filter (fun x => x.isText || (x.isReasoning && x.payload == "t"))
      ++ ps.filter (fun x => x.isReasoning && x.payload == "p") ++ ps.filter Part.isCall
    let sr := match st.stop with
      | some .endTurn => if all.any Part.isCall then .toolUse else .endTurn
      | some s => s
      | none => .other
    .ok (.turn ⟨.assistant, all⟩ sr st.usage)

theorem cohereEndR_eq : @_root_.Spec.Stream.cohereEndR = @_root_.Spec.Stream.cohereEnd := by
  first
  | (delta _root_.Spec.Stream.cohereEndR; (try simp only [Spec.StreamState.closeCallsR_eq, Spec.StreamState.turnPartsR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.cohereEndR _root_.Spec.Stream.cohereEnd; (try simp only [Spec.StreamState.closeCallsR_eq, Spec.StreamState.turnPartsR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.cohereEndR _root_.Spec.Stream.cohereEndR._f _root_.Spec.Stream.cohereEnd _root_.Spec.Stream.cohereEnd._f; (try simp only [Spec.StreamState.closeCallsR_eq, Spec.StreamState.turnPartsR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.cohereEndR _root_.Spec.Stream.cohereEndR._unary _root_.Spec.Stream.cohereEnd _root_.Spec.Stream.cohereEnd._unary; (try simp only [Spec.StreamState.closeCallsR_eq, Spec.StreamState.turnPartsR_eq]); (try rfl); done)

def ollamaCallR (acc : St × List Delta) (tc : Json) : Option (St × List Delta) := do
  let (st, ds) := acc
  let fn ← tc.field? "function"
  let n ← fn.getStr "name"
  let a ← fn.getObj "arguments"
  let (st, ds') := st.addCall ("call" ++ toString st.toolCalls) st.parts.size ⟨.toolCall "" n a, none, false⟩ (Json.obj a).compactR
  pure (st, ds ++ ds')

theorem ollamaCallR_eq : @_root_.Spec.Stream.ollamaCallR = @_root_.Spec.Stream.ollamaCall := by
  first
  | (delta _root_.Spec.Stream.ollamaCallR; (try simp only [Spec.Json.compactR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.ollamaCallR _root_.Spec.Stream.ollamaCall; (try simp only [Spec.Json.compactR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.ollamaCallR _root_.Spec.Stream.ollamaCallR._f _root_.Spec.Stream.ollamaCall _root_.Spec.Stream.ollamaCall._f; (try simp only [Spec.Json.compactR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.ollamaCallR _root_.Spec.Stream.ollamaCallR._unary _root_.Spec.Stream.ollamaCall _root_.Spec.Stream.ollamaCall._unary; (try simp only [Spec.Json.compactR_eq]); (try rfl); done)

def ollamaR (st : St) (e : Json) : _root_.Spec.Stream.Step :=
  if (e.getStr "error").isSome then .error (Fail.inBand Ollama.classifyR e) else
  let m := (e.field? "message").getD (objOfR [])
  let (st, ds1) := st.reasonR ((m.getStr "thinking").getD "") ""
  let (st, ds2) := st.textR ((m.getStr "content").getD "")
  match ((m.getArrR "tool_calls").getD []).foldlM ollamaCallR (st, []) with
  | none => .error (.malformed "a tool call")
  | some (st, ds3) =>
    let st := if e.getBool "done" = some true then
        { st with finished := true,
                  stop := some (match e.getStr "done_reason" with
                    | some "length" => .maxTokens
                    | some "stop" => .endTurn
                    | _ => .other),
                  usage := ⟨e.getNat "prompt_eval_count", e.getNat "eval_count", none, none⟩,
                  reported := Json.Members.ofListR (["prompt_eval_count", "eval_count"].filterMap fun k =>
                    (e.field? k).map fun v => (k, v)) }
      else st
    .ok (st, ds1 ++ ds2 ++ ds3)

theorem ollamaR_eq : @_root_.Spec.Stream.ollamaR = @_root_.Spec.Stream.ollama := by
  first
  | (delta _root_.Spec.Stream.ollamaR; (try simp only [Spec.Json.Members.ofListR_eq, Spec.Json.getArrR_eq, Spec.Json.objOfR_eq, Spec.Ollama.classifyR_eq, Spec.Stream.ollamaCallR_eq, Spec.StreamState.reasonR_eq, Spec.StreamState.textR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.ollamaR _root_.Spec.Stream.ollama; (try simp only [Spec.Json.Members.ofListR_eq, Spec.Json.getArrR_eq, Spec.Json.objOfR_eq, Spec.Ollama.classifyR_eq, Spec.Stream.ollamaCallR_eq, Spec.StreamState.reasonR_eq, Spec.StreamState.textR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.ollamaR _root_.Spec.Stream.ollamaR._f _root_.Spec.Stream.ollama _root_.Spec.Stream.ollama._f; (try simp only [Spec.Json.Members.ofListR_eq, Spec.Json.getArrR_eq, Spec.Json.objOfR_eq, Spec.Ollama.classifyR_eq, Spec.Stream.ollamaCallR_eq, Spec.StreamState.reasonR_eq, Spec.StreamState.textR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.ollamaR _root_.Spec.Stream.ollamaR._unary _root_.Spec.Stream.ollama _root_.Spec.Stream.ollama._unary; (try simp only [Spec.Json.Members.ofListR_eq, Spec.Json.getArrR_eq, Spec.Json.objOfR_eq, Spec.Ollama.classifyR_eq, Spec.Stream.ollamaCallR_eq, Spec.StreamState.reasonR_eq, Spec.StreamState.textR_eq]); (try rfl); done)

def ollamaEndR (st : St) : Except Fail Reply :=
  if !st.finished then .error .interrupted else
  let all := joinTexts st.turnPartsR
  let sr := match st.stop with
    | some .maxTokens => .maxTokens
    | s => if all.any Part.isCall then .toolUse else s.getD .other
  .ok (.turn ⟨.assistant, all⟩ sr st.usage)

theorem ollamaEndR_eq : @_root_.Spec.Stream.ollamaEndR = @_root_.Spec.Stream.ollamaEnd := by
  first
  | (delta _root_.Spec.Stream.ollamaEndR; (try simp only [Spec.StreamState.turnPartsR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.ollamaEndR _root_.Spec.Stream.ollamaEnd; (try simp only [Spec.StreamState.turnPartsR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.ollamaEndR _root_.Spec.Stream.ollamaEndR._f _root_.Spec.Stream.ollamaEnd _root_.Spec.Stream.ollamaEnd._f; (try simp only [Spec.StreamState.turnPartsR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.ollamaEndR _root_.Spec.Stream.ollamaEndR._unary _root_.Spec.Stream.ollamaEnd _root_.Spec.Stream.ollamaEnd._unary; (try simp only [Spec.StreamState.turnPartsR_eq]); (try rfl); done)

def concludeR (st : St) : Except Fail Reply :=
  match st.setup.profile.module with
  | .anthropic _ => anthropicEndR st
  | .gemini _ => geminiEndR st
  | .geminiInteractions => .error (.malformed "Interactions streams are read whole")
  | .responses _ => responsesEndR st
  | .bedrockConverse => converseEndR st
  | .chat _ _ | .mistral => chatEndR st
  | .cohere => cohereEndR st
  | .ollama => ollamaEndR st

theorem concludeR_eq : @_root_.Spec.Stream.concludeR = @_root_.Spec.Stream.conclude := by
  first
  | (delta _root_.Spec.Stream.concludeR; (try simp only [Spec.Stream.anthropicEndR_eq, Spec.Stream.chatEndR_eq, Spec.Stream.cohereEndR_eq, Spec.Stream.converseEndR_eq, Spec.Stream.geminiEndR_eq, Spec.Stream.ollamaEndR_eq, Spec.Stream.responsesEndR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.concludeR _root_.Spec.Stream.conclude; (try simp only [Spec.Stream.anthropicEndR_eq, Spec.Stream.chatEndR_eq, Spec.Stream.cohereEndR_eq, Spec.Stream.converseEndR_eq, Spec.Stream.geminiEndR_eq, Spec.Stream.ollamaEndR_eq, Spec.Stream.responsesEndR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.concludeR _root_.Spec.Stream.concludeR._f _root_.Spec.Stream.conclude _root_.Spec.Stream.conclude._f; (try simp only [Spec.Stream.anthropicEndR_eq, Spec.Stream.chatEndR_eq, Spec.Stream.cohereEndR_eq, Spec.Stream.converseEndR_eq, Spec.Stream.geminiEndR_eq, Spec.Stream.ollamaEndR_eq, Spec.Stream.responsesEndR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.concludeR _root_.Spec.Stream.concludeR._unary _root_.Spec.Stream.conclude _root_.Spec.Stream.conclude._unary; (try simp only [Spec.Stream.anthropicEndR_eq, Spec.Stream.chatEndR_eq, Spec.Stream.cohereEndR_eq, Spec.Stream.converseEndR_eq, Spec.Stream.geminiEndR_eq, Spec.Stream.ollamaEndR_eq, Spec.Stream.responsesEndR_eq]); (try rfl); done)

end Spec.Stream
