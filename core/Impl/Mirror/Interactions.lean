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
Impl.Mirror.Interactions: the definitions of Spec.Interactions that reach a recursion whose depth
grows with the input, written again on loops. Each `f` is here as `fR`, which calls the R versions
(the loops themselves are in Impl/Prim and Impl/PrimI), and `fR_eq : @fR = @f` proves the two equal.
Maintained by hand: a change of `f` needs the same change here, and the proof fails until it is
made.

`assembleR` is more than a copy: it folds the events over `AccA`, the accumulator with its steps in
an array (`stepEventA`), as Anthropic's (Impl/Mirror/AnthropicB.lean): a step is pushed and a delta
changes its step in place (`Anthropic.updArr`, with `deltaOk`: where `deltaR` succeeds, read from the
delta alone), where `stepEventR` appends to the list and walks to the step. `stepEventA_of`:
`stepEventA` is `stepEventR` on the array of the list; `assembleR_eq` follows from it.
-/

namespace Spec.Interactions

open Json

def mediaR (kind : String) : Media → Json
  | .inline m d => objOfR [("type", .str kind), ("mime_type", .str m), ("data", .str d)]
  | .url m u => objOfR [("type", .str kind), ("mime_type", .str m), ("uri", .str u)]

theorem mediaR_eq : @_root_.Spec.Interactions.mediaR = @_root_.Spec.Interactions.media := by
  first
  | (delta _root_.Spec.Interactions.mediaR; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Interactions.mediaR _root_.Spec.Interactions.media; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Interactions.mediaR _root_.Spec.Interactions.mediaR._f _root_.Spec.Interactions.media _root_.Spec.Interactions.media._f; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Interactions.mediaR _root_.Spec.Interactions.mediaR._unary _root_.Spec.Interactions.media _root_.Spec.Interactions.media._unary; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)

def textItemR (s : String) : Json := objOfR [("type", .str "text"), ("text", .str s)]

theorem textItemR_eq : @_root_.Spec.Interactions.textItemR = @_root_.Spec.Interactions.textItem := by
  first
  | (delta _root_.Spec.Interactions.textItemR; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Interactions.textItemR _root_.Spec.Interactions.textItem; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Interactions.textItemR _root_.Spec.Interactions.textItemR._f _root_.Spec.Interactions.textItem _root_.Spec.Interactions.textItem._f; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Interactions.textItemR _root_.Spec.Interactions.textItemR._unary _root_.Spec.Interactions.textItem _root_.Spec.Interactions.textItem._unary; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)

def contentR (k j : Nat) (x : Part) : Except Reject Json :=
  match x.common with
  | .text s => pure (textItemR s)
  | .image m => pure (mediaR "image" m)
  | .file m _ => pure (mediaR "document" m)
  | _ => invalid "a part a user_input step cannot hold" (some (.part k j))

theorem contentR_eq : @_root_.Spec.Interactions.contentR = @_root_.Spec.Interactions.content := by
  first
  | (delta _root_.Spec.Interactions.contentR; (try simp only [Spec.Interactions.mediaR_eq, Spec.Interactions.textItemR_eq]); (try rfl); done)
  | (delta _root_.Spec.Interactions.contentR _root_.Spec.Interactions.content; (try simp only [Spec.Interactions.mediaR_eq, Spec.Interactions.textItemR_eq]); (try rfl); done)
  | (delta _root_.Spec.Interactions.contentR _root_.Spec.Interactions.contentR._f _root_.Spec.Interactions.content _root_.Spec.Interactions.content._f; (try simp only [Spec.Interactions.mediaR_eq, Spec.Interactions.textItemR_eq]); (try rfl); done)
  | (delta _root_.Spec.Interactions.contentR _root_.Spec.Interactions.contentR._unary _root_.Spec.Interactions.content _root_.Spec.Interactions.content._unary; (try simp only [Spec.Interactions.mediaR_eq, Spec.Interactions.textItemR_eq]); (try rfl); done)

def resultItemR : ResultItem → Json
  | .text s => textItemR s
  | .json v => textItemR v.compactR
  | .image m => mediaR "image" m

theorem resultItemR_eq : @_root_.Spec.Interactions.resultItemR = @_root_.Spec.Interactions.resultItem := by
  first
  | (delta _root_.Spec.Interactions.resultItemR; (try simp only [Spec.Interactions.mediaR_eq, Spec.Interactions.textItemR_eq, Spec.Json.compactR_eq]); (try rfl); done)
  | (delta _root_.Spec.Interactions.resultItemR _root_.Spec.Interactions.resultItem; (try simp only [Spec.Interactions.mediaR_eq, Spec.Interactions.textItemR_eq, Spec.Json.compactR_eq]); (try rfl); done)
  | (delta _root_.Spec.Interactions.resultItemR _root_.Spec.Interactions.resultItemR._f _root_.Spec.Interactions.resultItem _root_.Spec.Interactions.resultItem._f; (try simp only [Spec.Interactions.mediaR_eq, Spec.Interactions.textItemR_eq, Spec.Json.compactR_eq]); (try rfl); done)
  | (delta _root_.Spec.Interactions.resultItemR _root_.Spec.Interactions.resultItemR._unary _root_.Spec.Interactions.resultItem _root_.Spec.Interactions.resultItem._unary; (try simp only [Spec.Interactions.mediaR_eq, Spec.Interactions.textItemR_eq, Spec.Json.compactR_eq]); (try rfl); done)

def userInputR (run : List Json) : List Json :=
  if run.isEmpty then [] else [objOfR [("type", .str "user_input"), ("content", arrOfR run.reverse)]]

theorem userInputR_eq : @_root_.Spec.Interactions.userInputR = @_root_.Spec.Interactions.userInput := by
  first
  | (delta _root_.Spec.Interactions.userInputR; (try simp only [Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Interactions.userInputR _root_.Spec.Interactions.userInput; (try simp only [Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Interactions.userInputR _root_.Spec.Interactions.userInputR._f _root_.Spec.Interactions.userInput _root_.Spec.Interactions.userInput._f; (try simp only [Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Interactions.userInputR _root_.Spec.Interactions.userInputR._unary _root_.Spec.Interactions.userInput _root_.Spec.Interactions.userInput._unary; (try simp only [Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)

def assistantStepR (x : Ctx) (k j : Nat) (y : Part) : Except Reject (Option Json) :=
  match (own y).bind readJsonR, y.common with
  | some step, _ => pure (some step)
  | none, .text s => pure (some (objOfR [("type", .str "model_output"), ("content", arrOfR [textItemR s])]))
  | none, .toolCall id n a => pure (some (objOfR [("type", .str "function_call"), ("id", .str id),
      ("name", .str n), ("arguments", .obj a)]))
  | none, .reasoning _ | none, .artifact => pure none
  | none, _ => unsupported "an attachment or tool result in an assistant turn" (some (.part k j))

theorem assistantStepR_eq : @_root_.Spec.Interactions.assistantStepR = @_root_.Spec.Interactions.assistantStep := by
  first
  | (delta _root_.Spec.Interactions.assistantStepR; (try simp only [Spec.Interactions.textItemR_eq, Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq, Spec.readJsonR_eq]); (try rfl); done)
  | (delta _root_.Spec.Interactions.assistantStepR _root_.Spec.Interactions.assistantStep; (try simp only [Spec.Interactions.textItemR_eq, Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq, Spec.readJsonR_eq]); (try rfl); done)
  | (delta _root_.Spec.Interactions.assistantStepR _root_.Spec.Interactions.assistantStepR._f _root_.Spec.Interactions.assistantStep _root_.Spec.Interactions.assistantStep._f; (try simp only [Spec.Interactions.textItemR_eq, Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq, Spec.readJsonR_eq]); (try rfl); done)
  | (delta _root_.Spec.Interactions.assistantStepR _root_.Spec.Interactions.assistantStepR._unary _root_.Spec.Interactions.assistantStep _root_.Spec.Interactions.assistantStep._unary; (try simp only [Spec.Interactions.textItemR_eq, Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq, Spec.readJsonR_eq]); (try rfl); done)

def choiceJsonR (strict : Bool) : ToolChoice → Json
  | .auto => .str (if strict then "validated" else "auto")
  | .none => .str "none"
  | .required => .str "any"
  | .named n => objOfR [("allowed_tools", objOfR [("mode", .str "any"), ("tools", arrOfR [.str n])])]

theorem choiceJsonR_eq : @_root_.Spec.Interactions.choiceJsonR = @_root_.Spec.Interactions.choiceJson := by
  first
  | (delta _root_.Spec.Interactions.choiceJsonR; (try simp only [Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Interactions.choiceJsonR _root_.Spec.Interactions.choiceJson; (try simp only [Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Interactions.choiceJsonR _root_.Spec.Interactions.choiceJsonR._f _root_.Spec.Interactions.choiceJson _root_.Spec.Interactions.choiceJson._f; (try simp only [Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Interactions.choiceJsonR _root_.Spec.Interactions.choiceJsonR._unary _root_.Spec.Interactions.choiceJson _root_.Spec.Interactions.choiceJson._unary; (try simp only [Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)

def textsR (j : Option Json) : String :=
  String.join (((j.bind items?R).getD []).filterMap (·.getStr "text"))

theorem textsR_eq : @_root_.Spec.Interactions.textsR = @_root_.Spec.Interactions.texts := by
  first
  | (delta _root_.Spec.Interactions.textsR; (try simp only [Spec.Json.items?R_eq]); (try rfl); done)
  | (delta _root_.Spec.Interactions.textsR _root_.Spec.Interactions.texts; (try simp only [Spec.Json.items?R_eq]); (try rfl); done)
  | (delta _root_.Spec.Interactions.textsR _root_.Spec.Interactions.textsR._f _root_.Spec.Interactions.texts _root_.Spec.Interactions.texts._f; (try simp only [Spec.Json.items?R_eq]); (try rfl); done)
  | (delta _root_.Spec.Interactions.textsR _root_.Spec.Interactions.textsR._unary _root_.Spec.Interactions.texts _root_.Spec.Interactions.texts._unary; (try simp only [Spec.Json.items?R_eq]); (try rfl); done)

def stepR (tag : Tag) (j : Json) : Option (Option Part) :=
  let sealed := some ⟨tag, j.compactR⟩
  match j.getStr "type" with
  | some "thought" => some (some ⟨.reasoning (textsR (j.field? "summary")), sealed, false⟩)
  | some "model_output" => some (some ⟨.text (textsR (j.field? "content")), sealed, false⟩)
  | some "function_call" => do
    pure (some ⟨.toolCall (← j.getStr "id") (← j.getStr "name") (← j.getObj "arguments"), sealed, false⟩)
  | some "user_input" | some "function_result" => some none
  | _ => some (some ⟨.artifact, sealed, false⟩)

theorem stepR_eq : @_root_.Spec.Interactions.stepR = @_root_.Spec.Interactions.step := by
  first
  | (delta _root_.Spec.Interactions.stepR; (try simp only [Spec.Interactions.textsR_eq, Spec.Json.compactR_eq]); (try rfl); done)
  | (delta _root_.Spec.Interactions.stepR _root_.Spec.Interactions.step; (try simp only [Spec.Interactions.textsR_eq, Spec.Json.compactR_eq]); (try rfl); done)
  | (delta _root_.Spec.Interactions.stepR _root_.Spec.Interactions.stepR._f _root_.Spec.Interactions.step _root_.Spec.Interactions.step._f; (try simp only [Spec.Interactions.textsR_eq, Spec.Json.compactR_eq]); (try rfl); done)
  | (delta _root_.Spec.Interactions.stepR _root_.Spec.Interactions.stepR._unary _root_.Spec.Interactions.step _root_.Spec.Interactions.step._unary; (try simp only [Spec.Interactions.textsR_eq, Spec.Json.compactR_eq]); (try rfl); done)

def classifyR : NativeError → ErrorClass := classifyWithR googleTable

theorem classifyR_eq : @_root_.Spec.Interactions.classifyR = @_root_.Spec.Interactions.classify := by
  first
  | (delta _root_.Spec.Interactions.classifyR; (try simp only [Spec.classifyWithR_eq]); (try rfl); done)
  | (delta _root_.Spec.Interactions.classifyR _root_.Spec.Interactions.classify; (try simp only [Spec.classifyWithR_eq]); (try rfl); done)
  | (delta _root_.Spec.Interactions.classifyR _root_.Spec.Interactions.classifyR._f _root_.Spec.Interactions.classify _root_.Spec.Interactions.classify._f; (try simp only [Spec.classifyWithR_eq]); (try rfl); done)
  | (delta _root_.Spec.Interactions.classifyR _root_.Spec.Interactions.classifyR._unary _root_.Spec.Interactions.classify _root_.Spec.Interactions.classify._unary; (try simp only [Spec.classifyWithR_eq]); (try rfl); done)

def decodeR (m : Module) (r : Json) : Except Fail Reply :=
  if (r.getObj "error").isSome && r.getStr "status" != some "failed" then .error (Fail.inBand classifyR r) else
  match r.getStr "status" with
  | some "failed" => .error (Fail.inBand classifyR (objOfR [("error", (r.field? "error").getD .null)]))
  | some st =>
    if st = "completed" ∨ st = "requires_action" ∨ st = "incomplete" then
      match ((r.getArrR "steps").getD []).mapM (stepR (sealTag m)) with
      | none => .error (.malformed "a function_call step")
      | some ps =>
        let ps := ps.filterMap id
        let stop := if st = "incomplete" then StopReason.maxTokens
          else if st = "requires_action" || ps.any (·.common.isToolCall) then .toolUse else .endTurn
        .ok (.turn ⟨.assistant, ps⟩ stop (usage r))
    else .error (.malformed ("an interaction of status " ++ st))
  | none => .error (.malformed "an interaction without status")

theorem decodeR_eq : @_root_.Spec.Interactions.decodeR = @_root_.Spec.Interactions.decode := by
  first
  | (delta _root_.Spec.Interactions.decodeR; (try simp only [Spec.Interactions.classifyR_eq, Spec.Interactions.stepR_eq, Spec.Json.getArrR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Interactions.decodeR _root_.Spec.Interactions.decode; (try simp only [Spec.Interactions.classifyR_eq, Spec.Interactions.stepR_eq, Spec.Json.getArrR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Interactions.decodeR _root_.Spec.Interactions.decodeR._f _root_.Spec.Interactions.decode _root_.Spec.Interactions.decode._f; (try simp only [Spec.Interactions.classifyR_eq, Spec.Interactions.stepR_eq, Spec.Json.getArrR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Interactions.decodeR _root_.Spec.Interactions.decodeR._unary _root_.Spec.Interactions.decode _root_.Spec.Interactions.decode._unary; (try simp only [Spec.Interactions.classifyR_eq, Spec.Interactions.stepR_eq, Spec.Json.getArrR_eq, Spec.Json.objOfR_eq]); (try rfl); done)

def deltaR (d : Json) (s : Json) : Option Json :=
  match d.getStr "type" with
  | some "text" => do
    let t ← d.getStr "text"
    let cs := (s.getArrR "content").getD []
    let cs := match cs.getLast? with
      | some l => match l.getStr "text" with
        | some u => cs.dropLast ++ [setMemberR "text" (.str (u ++ t)) l]
        | none => cs ++ [textItemR t]
      | none => [textItemR t]
    pure (setMemberR "content" (arrOfR cs) s)
  | some "thought_signature" => (d.getStr "signature").map fun g => setMemberR "signature" (.str g) s
  | _ => none

theorem deltaR_eq : @_root_.Spec.Interactions.deltaR = @_root_.Spec.Interactions.delta := by
  first
  | (delta _root_.Spec.Interactions.deltaR; (try simp only [Spec.Interactions.textItemR_eq, Spec.Json.arrOfR_eq, Spec.Json.getArrR_eq, Spec.setMemberR_eq]); (try rfl); done)
  | (delta _root_.Spec.Interactions.deltaR _root_.Spec.Interactions.delta; (try simp only [Spec.Interactions.textItemR_eq, Spec.Json.arrOfR_eq, Spec.Json.getArrR_eq, Spec.setMemberR_eq]); (try rfl); done)
  | (delta _root_.Spec.Interactions.deltaR _root_.Spec.Interactions.deltaR._f _root_.Spec.Interactions.delta _root_.Spec.Interactions.delta._f; (try simp only [Spec.Interactions.textItemR_eq, Spec.Json.arrOfR_eq, Spec.Json.getArrR_eq, Spec.setMemberR_eq]); (try rfl); done)
  | (delta _root_.Spec.Interactions.deltaR _root_.Spec.Interactions.deltaR._unary _root_.Spec.Interactions.delta _root_.Spec.Interactions.delta._unary; (try simp only [Spec.Interactions.textItemR_eq, Spec.Json.arrOfR_eq, Spec.Json.getArrR_eq, Spec.setMemberR_eq]); (try rfl); done)

def stepEventR (m : Module) (a : _root_.Spec.Interactions.Acc) (e : Json) : Except Fail _root_.Spec.Interactions.Acc :=
  if (e.getObj "error").isSome then .error (Fail.inBand classifyR e) else
  match e.getStr "event_type" with
  | some "step.start" =>
    match e.getNat "index", e.field? "step" with
    | some i, some s => if i = a.steps.length then .ok { a with steps := a.steps ++ [s] }
                        else .error (.malformed "a step out of order")
    | _, _ => .error (.malformed "step.start")
  | some "step.delta" =>
    match e.getNat "index", e.field? "delta" with
    | some i, some d =>
      match Anthropic.updateAtR (deltaR d) a.steps i with
      | some ss => .ok { a with steps := ss }
      | none => .error (.malformed "step.delta")
    | _, _ => .error (.malformed "step.delta")
  | some "interaction.completed" => .ok { a with done := e.field? "interaction" }
  | _ => .ok a

theorem stepEventR_eq : @_root_.Spec.Interactions.stepEventR = @_root_.Spec.Interactions.stepEvent := by
  first
  | (delta _root_.Spec.Interactions.stepEventR; (try simp only [Spec.Anthropic.updateAtR_eq, Spec.Interactions.classifyR_eq, Spec.Interactions.deltaR_eq]); (try rfl); done)
  | (delta _root_.Spec.Interactions.stepEventR _root_.Spec.Interactions.stepEvent; (try simp only [Spec.Anthropic.updateAtR_eq, Spec.Interactions.classifyR_eq, Spec.Interactions.deltaR_eq]); (try rfl); done)
  | (delta _root_.Spec.Interactions.stepEventR _root_.Spec.Interactions.stepEventR._f _root_.Spec.Interactions.stepEvent _root_.Spec.Interactions.stepEvent._f; (try simp only [Spec.Anthropic.updateAtR_eq, Spec.Interactions.classifyR_eq, Spec.Interactions.deltaR_eq]); (try rfl); done)
  | (delta _root_.Spec.Interactions.stepEventR _root_.Spec.Interactions.stepEventR._unary _root_.Spec.Interactions.stepEvent _root_.Spec.Interactions.stepEvent._unary; (try simp only [Spec.Anthropic.updateAtR_eq, Spec.Interactions.classifyR_eq, Spec.Interactions.deltaR_eq]); (try rfl); done)

/-- Where `deltaR d` succeeds (`deltaOk_eq`): it depends on the delta alone. -/
def deltaOk (d : Json) (_s : Json) : Bool :=
  match d.getStr "type" with
  | some "text" => (d.getStr "text").isSome
  | some "thought_signature" => (d.getStr "signature").isSome
  | _ => false

theorem deltaOk_eq (d : Json) (s : Json) : deltaOk d s = (deltaR d s).isSome := by
  simp only [deltaOk, deltaR]
  split <;> (try rfl)
  · cases d.getStr "text" <;> rfl
  · cases d.getStr "signature" <;> rfl

/-- `Acc` with its steps in an array. -/
structure AccA where
  steps : Array Json
  done : Option Json

def AccA.of (a : Acc) : AccA := ⟨a.steps.toArray, a.done⟩

def AccA.toAcc (a : AccA) : Acc := ⟨a.steps.toList, a.done⟩

theorem AccA.toAcc_of (a : Acc) : (AccA.of a).toAcc = a := rfl

/-- `stepEventR` on `AccA`: the accumulator taken apart first, so that its array of steps is not
shared, and is pushed to and changed in place. -/
def stepEventA (_m : Module) (a : AccA) (e : Json) : Except Fail AccA :=
  match a with
  | ⟨steps, done⟩ =>
    if (e.getObj "error").isSome then .error (Fail.inBand classifyR e) else
    match e.getStr "event_type" with
    | some "step.start" =>
      match e.getNat "index", e.field? "step" with
      | some i, some s => if i = steps.size then .ok ⟨steps.push s, done⟩
                          else .error (.malformed "a step out of order")
      | _, _ => .error (.malformed "step.start")
    | some "step.delta" =>
      match e.getNat "index", e.field? "delta" with
      | some i, some d =>
        match Anthropic.updArr (deltaOk d) (deltaR d) .null steps i with
        | some ss => .ok ⟨ss, done⟩
        | none => .error (.malformed "step.delta")
      | _, _ => .error (.malformed "step.delta")
    | some "interaction.completed" => .ok ⟨steps, e.field? "interaction"⟩
    | _ => .ok ⟨steps, done⟩

theorem stepEventA_of (m : Module) (a : Acc) (e : Json) :
    stepEventA m (AccA.of a) e = AccA.of <$> stepEventR m a e := by
  obtain ⟨steps, done⟩ := a
  simp only [stepEventA, stepEventR, AccA.of]
  by_cases he : (e.getObj "error").isSome = true
  · simp only [he, ↓reduceIte]
    rfl
  · simp only [he, Bool.false_eq_true, ↓reduceIte]
    generalize e.getStr "event_type" = t
    rcases t with _ | t
    · rfl
    by_cases h1 : t = "step.start"
    · subst h1
      simp only []
      generalize e.getNat "index" = x
      generalize e.field? "step" = y
      rcases x with _ | i <;> rcases y with _ | st
      · rfl
      · rfl
      · rfl
      · simp only [List.size_toArray]
        split
        · simp only [List.push_toArray]
          rfl
        · rfl
    by_cases h2 : t = "step.delta"
    · subst h2
      simp only []
      generalize e.getNat "index" = x
      generalize e.field? "delta" = y
      rcases x with _ | i <;> rcases y with _ | d
      · rfl
      · rfl
      · rfl
      · simp only [Anthropic.updArr_toArray (deltaOk d) (deltaR d) _ (deltaOk_eq d),
          Anthropic.updateAtR_eq]
        cases Anthropic.updateAt (deltaR d) steps i <;> rfl
    by_cases h3 : t = "interaction.completed"
    · subst h3; rfl
    · split <;> (try (simp_all; done)) <;> (try split) <;> (try (simp_all; done)) <;> rfl

theorem foldEventA_of (m : Module) : ∀ (es : List Json) (a : Acc),
    es.foldlM (stepEventA m) (AccA.of a) = AccA.of <$> es.foldlM (stepEventR m) a
  | [], _ => rfl
  | e :: es, a => by
    simp only [List.foldlM_cons, stepEventA_of]
    cases stepEventR m a e with
    | error _ => rfl
    | ok a' => exact foldEventA_of m es a'

theorem foldEventA_eq (m : Module) (es : List Json) (a : Acc) :
    AccA.toAcc <$> es.foldlM (stepEventA m) (AccA.of a) = es.foldlM (stepEventR m) a := by
  rw [foldEventA_of, Functor.map_map]
  exact (congrArg (· <$> es.foldlM (stepEventR m) a)
    (funext AccA.toAcc_of : (fun x => (AccA.of x).toAcc) = id)).trans (id_map _)

def assembleR (m : Module) (events : List Json) : Except Fail Json := do
  let a ← AccA.toAcc <$> events.foldlM (stepEventA m) ⟨#[], none⟩
  match a.done with
  | some i => pure (setMemberR "steps" (arrOfR a.steps) i)
  | none => .error .interrupted

/-- The fold over `AccA` is the fold over `Acc` (`foldEventA_eq`). -/
theorem assembleR_eq : @_root_.Spec.Interactions.assembleR = @_root_.Spec.Interactions.assemble := by
  funext m events
  have h := foldEventA_eq m events ⟨[], none⟩
  simp only [assembleR, assemble]
  rw [show (⟨#[], none⟩ : AccA) = AccA.of ⟨[], none⟩ from rfl, h]
  simp only [Spec.Interactions.stepEventR_eq, Spec.Json.arrOfR_eq, Spec.setMemberR_eq]
  rfl

end Spec.Interactions
