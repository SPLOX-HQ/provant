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
Impl.Mirror.Ollama: the definitions of Spec.Ollama that reach a recursion whose depth grows with the
input, written again on loops. Each `f` is here as `fR`, which calls the R versions (the loops
themselves are in Impl/Prim and Impl/PrimI), and `fR_eq : @fR = @f` proves the two equal. Maintained
by hand: a change of `f` needs the same change here, and the proof fails until it is made.
-/

namespace Spec.Ollama

open Json

def userRunR : List String → List String → List Json
  | [], [] => []
  | ts, is => [objOfR ([("role", .str "user"), ("content", .str ("\n".intercalate ts.reverse))]
      ++ if is.isEmpty then [] else [("images", arrOfR (is.reverse.map Json.str))])]

theorem userRunR_eq : @_root_.Spec.Ollama.userRunR = @_root_.Spec.Ollama.userRun := by
  first
  | (delta _root_.Spec.Ollama.userRunR; (try simp only [Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Ollama.userRunR _root_.Spec.Ollama.userRun; (try simp only [Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Ollama.userRunR _root_.Spec.Ollama.userRunR._f _root_.Spec.Ollama.userRun _root_.Spec.Ollama.userRun._f; (try simp only [Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Ollama.userRunR _root_.Spec.Ollama.userRunR._unary _root_.Spec.Ollama.userRun _root_.Spec.Ollama.userRun._unary; (try simp only [Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)

def assistantMessageR (x : Ctx) (k : Nat) (t : Turn) : Except Reject Json := do
  let items ← (indexedR t.parts).mapM fun (j, y) =>
    match y.common, own y with
    | .text s, _ => pure (s, "", [])
    | .reasoning s, some _ => pure ("", s, [])
    | .toolCall _ n a, _ => pure ("", "", [objOfR [("function", objOfR [("name", .str n), ("arguments", .obj a)])]])
    | .reasoning _, none | .artifact, _ => pure ("", "", [])
    | _, _ => unsupported "an attachment or tool result in an assistant turn" (some (.part k j))
  let thinking := String.join (items.map (·.2.1))
  let calls := items.flatMap (·.2.2)
  pure (objOfR ([("role", .str "assistant"), ("content", .str (String.join (items.map (·.1))))]
    ++ (if thinking = "" then [] else [("thinking", .str thinking)])
    ++ (if calls.isEmpty then [] else [("tool_calls", arrOfR calls)])))

theorem assistantMessageR_eq : @_root_.Spec.Ollama.assistantMessageR = @_root_.Spec.Ollama.assistantMessage := by
  first
  | (delta _root_.Spec.Ollama.assistantMessageR; (try simp only [Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq, Spec.indexedR_eq]); (try rfl); done)
  | (delta _root_.Spec.Ollama.assistantMessageR _root_.Spec.Ollama.assistantMessage; (try simp only [Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq, Spec.indexedR_eq]); (try rfl); done)
  | (delta _root_.Spec.Ollama.assistantMessageR _root_.Spec.Ollama.assistantMessageR._f _root_.Spec.Ollama.assistantMessage _root_.Spec.Ollama.assistantMessage._f; (try simp only [Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq, Spec.indexedR_eq]); (try rfl); done)
  | (delta _root_.Spec.Ollama.assistantMessageR _root_.Spec.Ollama.assistantMessageR._unary _root_.Spec.Ollama.assistantMessage _root_.Spec.Ollama.assistantMessage._unary; (try simp only [Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq, Spec.indexedR_eq]); (try rfl); done)

def classifyR : NativeError → ErrorClass := classifyWithR []

theorem classifyR_eq : @_root_.Spec.Ollama.classifyR = @_root_.Spec.Ollama.classify := by
  first
  | (delta _root_.Spec.Ollama.classifyR; (try simp only [Spec.classifyWithR_eq]); (try rfl); done)
  | (delta _root_.Spec.Ollama.classifyR _root_.Spec.Ollama.classify; (try simp only [Spec.classifyWithR_eq]); (try rfl); done)
  | (delta _root_.Spec.Ollama.classifyR _root_.Spec.Ollama.classifyR._f _root_.Spec.Ollama.classify _root_.Spec.Ollama.classify._f; (try simp only [Spec.classifyWithR_eq]); (try rfl); done)
  | (delta _root_.Spec.Ollama.classifyR _root_.Spec.Ollama.classifyR._unary _root_.Spec.Ollama.classify _root_.Spec.Ollama.classify._unary; (try simp only [Spec.classifyWithR_eq]); (try rfl); done)

def decodeR (m : Module) (r : Json) : Except Fail Reply :=
  if (r.getStr "error").isSome then .error (Fail.inBand classifyR r) else
  match r.field? "message" with
  | none => .error (.malformed "a response without message")
  | some msg =>
    let thinking := (msg.getStr "thinking").getD ""
    let text := (msg.getStr "content").getD ""
    let calls := ((msg.getArrR "tool_calls").getD []).mapM fun tc => do
      let fn ← tc.field? "function"
      pure (Part.mk (.toolCall "" (← fn.getStr "name") (← fn.getObj "arguments")) none false)
    match calls with
    | none => .error (.malformed "a tool call")
    | some calls =>
      let ps := (if thinking = "" then [] else [⟨.reasoning thinking, some ⟨sealTag m, ""⟩, false⟩])
        ++ (if text = "" then [] else [⟨.text text, none, false⟩]) ++ calls
      let stop := match r.getStr "done_reason" with
        | some "length" => StopReason.maxTokens
        | some "stop" => if calls.isEmpty then .endTurn else .toolUse
        | _ => if calls.isEmpty then .other else .toolUse
      .ok (.turn ⟨.assistant, ps⟩ stop ⟨r.getNat "prompt_eval_count", r.getNat "eval_count", none, none⟩)

theorem decodeR_eq : @_root_.Spec.Ollama.decodeR = @_root_.Spec.Ollama.decode := by
  first
  | (delta _root_.Spec.Ollama.decodeR; (try simp only [Spec.Json.getArrR_eq, Spec.Ollama.classifyR_eq]); (try rfl); done)
  | (delta _root_.Spec.Ollama.decodeR _root_.Spec.Ollama.decode; (try simp only [Spec.Json.getArrR_eq, Spec.Ollama.classifyR_eq]); (try rfl); done)
  | (delta _root_.Spec.Ollama.decodeR _root_.Spec.Ollama.decodeR._f _root_.Spec.Ollama.decode _root_.Spec.Ollama.decode._f; (try simp only [Spec.Json.getArrR_eq, Spec.Ollama.classifyR_eq]); (try rfl); done)
  | (delta _root_.Spec.Ollama.decodeR _root_.Spec.Ollama.decodeR._unary _root_.Spec.Ollama.decode _root_.Spec.Ollama.decode._unary; (try simp only [Spec.Json.getArrR_eq, Spec.Ollama.classifyR_eq]); (try rfl); done)

def stepR (m : Module) (a : _root_.Spec.Ollama.Acc) (e : Json) : Except Fail _root_.Spec.Ollama.Acc :=
  if (e.getStr "error").isSome then .error (Fail.inBand classifyR e) else
  let m := (e.field? "message").getD (objOfR [])
  let a := { a with thinking := a.thinking ++ (m.getStr "thinking").getD "",
                    content := a.content ++ (m.getStr "content").getD "",
                    calls := a.calls ++ (m.getArrR "tool_calls").getD [] }
  if e.getBool "done" = some true then .ok { a with final := some e } else .ok a

theorem stepR_eq : @_root_.Spec.Ollama.stepR = @_root_.Spec.Ollama.step := by
  first
  | (delta _root_.Spec.Ollama.stepR; (try simp only [Spec.Json.getArrR_eq, Spec.Json.objOfR_eq, Spec.Ollama.classifyR_eq]); (try rfl); done)
  | (delta _root_.Spec.Ollama.stepR _root_.Spec.Ollama.step; (try simp only [Spec.Json.getArrR_eq, Spec.Json.objOfR_eq, Spec.Ollama.classifyR_eq]); (try rfl); done)
  | (delta _root_.Spec.Ollama.stepR _root_.Spec.Ollama.stepR._f _root_.Spec.Ollama.step _root_.Spec.Ollama.step._f; (try simp only [Spec.Json.getArrR_eq, Spec.Json.objOfR_eq, Spec.Ollama.classifyR_eq]); (try rfl); done)
  | (delta _root_.Spec.Ollama.stepR _root_.Spec.Ollama.stepR._unary _root_.Spec.Ollama.step _root_.Spec.Ollama.step._unary; (try simp only [Spec.Json.getArrR_eq, Spec.Json.objOfR_eq, Spec.Ollama.classifyR_eq]); (try rfl); done)

def assembleR (m : Module) (events : List Json) : Except Fail Json := do
  let a ← events.foldlM (stepR m) ⟨"", "", [], none⟩
  match a.final with
  | none => .error .interrupted
  | some f => pure (setMemberR "message" (objOfR ([("role", .str "assistant"), ("content", .str a.content)]
      ++ (if a.thinking = "" then [] else [("thinking", .str a.thinking)])
      ++ (if a.calls.isEmpty then [] else [("tool_calls", arrOfR a.calls)]))) f)

theorem assembleR_eq : @_root_.Spec.Ollama.assembleR = @_root_.Spec.Ollama.assemble := by
  first
  | (delta _root_.Spec.Ollama.assembleR; (try simp only [Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq, Spec.Ollama.stepR_eq, Spec.setMemberR_eq]); (try rfl); done)
  | (delta _root_.Spec.Ollama.assembleR _root_.Spec.Ollama.assemble; (try simp only [Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq, Spec.Ollama.stepR_eq, Spec.setMemberR_eq]); (try rfl); done)
  | (delta _root_.Spec.Ollama.assembleR _root_.Spec.Ollama.assembleR._f _root_.Spec.Ollama.assemble _root_.Spec.Ollama.assemble._f; (try simp only [Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq, Spec.Ollama.stepR_eq, Spec.setMemberR_eq]); (try rfl); done)
  | (delta _root_.Spec.Ollama.assembleR _root_.Spec.Ollama.assembleR._unary _root_.Spec.Ollama.assemble _root_.Spec.Ollama.assemble._unary; (try simp only [Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq, Spec.Ollama.stepR_eq, Spec.setMemberR_eq]); (try rfl); done)

def eventsR (m : Module) : StreamInput → Except Fail (List Json)
  | .text chunks => (ndjsonLinesR (charsR (String.join chunks))).mapM fun l =>
    match readCharsR l with
    | some j => .ok j
    | none => .error (.malformed "an NDJSON line that is not JSON")
  | .events _ => .error (.malformed "an AWS event-stream where NDJSON was expected")

theorem eventsR_eq : @_root_.Spec.Ollama.eventsR = @_root_.Spec.Ollama.events := by
  first
  | (delta _root_.Spec.Ollama.eventsR; (try simp only [Spec.charsR_eq, Spec.ndjsonLinesR_eq, Spec.readCharsR_eq]); (try rfl); done)
  | (delta _root_.Spec.Ollama.eventsR _root_.Spec.Ollama.events; (try simp only [Spec.charsR_eq, Spec.ndjsonLinesR_eq, Spec.readCharsR_eq]); (try rfl); done)
  | (delta _root_.Spec.Ollama.eventsR _root_.Spec.Ollama.eventsR._f _root_.Spec.Ollama.events _root_.Spec.Ollama.events._f; (try simp only [Spec.charsR_eq, Spec.ndjsonLinesR_eq, Spec.readCharsR_eq]); (try rfl); done)
  | (delta _root_.Spec.Ollama.eventsR _root_.Spec.Ollama.eventsR._unary _root_.Spec.Ollama.events _root_.Spec.Ollama.events._unary; (try simp only [Spec.charsR_eq, Spec.ndjsonLinesR_eq, Spec.readCharsR_eq]); (try rfl); done)

end Spec.Ollama
