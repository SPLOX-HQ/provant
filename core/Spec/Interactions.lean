import Spec.Anthropic
/-
Gemini Interactions API, stateless: `POST /interactions` (AI Studio; Vertex availability is not
confirmed, so it has no host parameter), `store: false`, the whole history re-sent as steps.

Sources (trusted to be what the provider does, docs/DESIGN.md):
  https://aistudio.google.com/docs/interactions-overview.md
  https://aistudio.google.com/docs/migrate-to-interactions.md
  https://aistudio.google.com/docs/interactions-breaking-changes-may-2026.md   (steps; stateless history)
  https://aistudio.google.com/docs/thinking.md
  https://aistudio.google.com/api-reference/interactions-api/create-interaction.md

Every output step is sealed whole (a thought with its signature, a function_call, a model_output)
and goes back verbatim, in place, to its own issuer. Decisions (not settled by the documentation, so
rejected rather than guessed): streaming is not requested (the delta shapes of thought summaries
and arguments are not documented), a mid-conversation system message has no form, a tool result
cannot be marked as an error.
-/
namespace Spec.Interactions
open Json

def media (kind : String) : Media → Json
  | .inline m d => objOf [("type", .str kind), ("mime_type", .str m), ("data", .str d)]
  | .url m u => objOf [("type", .str kind), ("mime_type", .str m), ("uri", .str u)]

def textItem (s : String) : Json := objOf [("type", .str "text"), ("text", .str s)]

def content (k j : Nat) (x : Part) : Except Reject Json :=
  match x.common with
  | .text s => pure (textItem s)
  | .image m => pure (media "image" m)
  | .file m _ => pure (media "document" m)
  | _ => invalid "a part a user_input step cannot hold" (some (.part k j))

def resultItem : ResultItem → Json
  | .text s => textItem s
  | .json v => textItem v.compact
  | .image m => media "image" m

def userInput (run : List Json) : List Json :=
  if run.isEmpty then [] else [objOf [("type", .str "user_input"), ("content", arrOf run.reverse)]]

/-- The steps of a user turn: its tool results as function_result steps named after their
calls, its other parts as one user_input step for each run of them, in order. -/
def userSteps (x : Ctx) (k : Nat) : List (Nat × Part) → List Json → Except Reject (List Json)
  | [], run => pure (userInput run)
  | (j, y) :: ys, run =>
    match y.common with
    | .toolResult id items e => do
      if e then unsupported "a tool result marked as an error" (some (.part k j))
      let name ← match callName x.turns k id with
        | some n => pure n
        | none => invalid "a tool result that answers no earlier tool call" (some (.part k j))
      let rest ← userSteps x k ys []
      pure (userInput run ++ objOf [("type", .str "function_result"), ("call_id", .str id),
        ("name", .str name), ("result", arrOf (items.map resultItem))] :: rest)
    | _ => do
      let i ← content k j y
      userSteps x k ys (i :: run)

/-- A step of an assistant turn: with a seal it may take back, the step as it came; else a text
is a model_output, a call a function_call. -/
def assistantStep (x : Ctx) (k j : Nat) (y : Part) : Except Reject (Option Json) :=
  match (own y).bind readJson, y.common with
  | some step, _ => pure (some step)
  | none, .text s => pure (some (objOf [("type", .str "model_output"), ("content", arrOf [textItem s])]))
  | none, .toolCall id n a => pure (some (objOf [("type", .str "function_call"), ("id", .str id),
      ("name", .str n), ("arguments", .obj a)]))
  | none, .reasoning _ | none, .artifact => pure none
  | none, _ => unsupported "an attachment or tool result in an assistant turn" (some (.part k j))

def choiceJson (strict : Bool) : ToolChoice → Json
  | .auto => .str (if strict then "validated" else "auto")
  | .none => .str "none"
  | .required => .str "any"
  | .named n => objOf [("allowed_tools", objOf [("mode", .str "any"), ("tools", arrOf [.str n])])]

def encode (x : Ctx) : Except Reject NativeRequest := do
  if x.s.stream then unsupported "streaming" (some (.setting "stream"))
  let tools := x.tools
  if !tools.isEmpty && !x.s.parallelToolCalls then
    unsupported "a limit of one tool call per turn" (some (.setting "parallel_tool_calls"))
  let system ← (indexed x.system).mapM fun (j, y) =>
    match y.common with
    | .text t => pure t
    | _ => unsupported "a top system prompt that is not text" (some (.system j))
  let steps ← x.turns.mapM fun (k, t) =>
    match t.role with
    | .user => userSteps x k (indexed t.parts) []
    | .assistant => do
      let ss ← (indexed t.parts).mapM fun (j, y) => assistantStep x k j y
      pure (ss.filterMap id)
    | .system _ => unsupported "a mid-conversation system message" (some (.turn k))
  let strict ← globalStrict tools true
  let config := (match x.s.maxOutputTokens with | some n => [("max_output_tokens", nat n)] | none => [])
    ++ (if x.level = "" then [] else
          [("thinking_level", .str x.level),
           ("thinking_summaries", .str (if x.s.effort = .none then "none" else "auto"))])
    ++ (if tools.isEmpty then [] else [("tool_choice", choiceJson (strict.getD x.s.strictTools) x.s.toolChoice)])
    ++ (match x.s.temperature with | some d => [("temperature", dec d)] | none => [])
    ++ (match x.s.topP with | some d => [("top_p", dec d)] | none => [])
    ++ (if x.s.stopSequences.isEmpty then [] else [("stop_sequences", arrOf (x.s.stopSequences.map Json.str))])
    ++ (match x.s.seed with | some n => [("seed", Json.num n 0)] | none => [])
  pure ⟨"/interactions", [], objOf ([("model", .str x.p.model)]
    ++ (if system.isEmpty then [] else [("system_instruction", .str ("\n".intercalate system))])
    ++ (if tools.isEmpty then [] else [("tools", arrOf (tools.map fun t => objOf [("type", .str "function"),
          ("name", .str t.name), ("description", .str t.description), ("parameters", t.inputSchema)]))])
    ++ [("input", arrOf steps.flatten), ("generation_config", objOf config),
        ("store", .bool false), ("stream", .bool false)])⟩

/-! ## Decode -/

def texts (j : Option Json) : String :=
  String.join (((j.bind items?).getD []).filterMap (·.getStr "text"))

/-- An output step as a neutral part, sealed whole; the echo of the input (user_input,
function_result) is no part; any other step is an artifact. none: malformed. -/
def step (tag : Tag) (j : Json) : Option (Option Part) :=
  let sealed := some ⟨tag, j.compact⟩
  match j.getStr "type" with
  | some "thought" => some (some ⟨.reasoning (texts (j.field? "summary")), sealed, false⟩)
  | some "model_output" => some (some ⟨.text (texts (j.field? "content")), sealed, false⟩)
  | some "function_call" => do
    pure (some ⟨.toolCall (← j.getStr "id") (← j.getStr "name") (← j.getObj "arguments"), sealed, false⟩)
  | some "user_input" | some "function_result" => some none
  | _ => some (some ⟨.artifact, sealed, false⟩)

def classify : NativeError → ErrorClass := classifyWith googleTable

def usage (r : Json) : Usage :=
  match r.field? "usage" with
  | some u => ⟨u.getNat "total_input_tokens", u.getNat "total_output_tokens", none, none⟩
  | none => Usage.none

/-- An interaction: failed is its error (an error body too); completed, requires_action and
incomplete are a turn of its output steps (stop: requires_action or a function_call toolUse,
incomplete maxTokens); any other status is malformed. -/
def decode (m : Module) (r : Json) : Except Fail Reply :=
  if (r.getObj "error").isSome && r.getStr "status" != some "failed" then .error (Fail.inBand classify r) else
  match r.getStr "status" with
  | some "failed" => .error (Fail.inBand classify (objOf [("error", (r.field? "error").getD .null)]))
  | some st =>
    if st = "completed" ∨ st = "requires_action" ∨ st = "incomplete" then
      match ((r.getArr "steps").getD []).mapM (step (sealTag m)) with
      | none => .error (.malformed "a function_call step")
      | some ps =>
        let ps := ps.filterMap id
        let stop := if st = "incomplete" then StopReason.maxTokens
          else if st = "requires_action" || ps.any (·.common.isToolCall) then .toolUse else .endTurn
        .ok (.turn ⟨.assistant, ps⟩ stop (usage r))
    else .error (.malformed ("an interaction of status " ++ st))
  | none => .error (.malformed "an interaction without status")

/-! ## Stream (read, though never requested) -/

structure Acc where
  steps : List Json
  done : Option Json

/-- A step.delta on its step: `text` appends to its last text content, `thought_signature` sets
its signature; any other delta is not documented here: malformed. -/
def delta (d : Json) (s : Json) : Option Json :=
  match d.getStr "type" with
  | some "text" => do
    let t ← d.getStr "text"
    let cs := (s.getArr "content").getD []
    let cs := match cs.getLast? with
      | some l => match l.getStr "text" with
        | some u => cs.dropLast ++ [setMember "text" (.str (u ++ t)) l]
        | none => cs ++ [textItem t]
      | none => [textItem t]
    pure (setMember "content" (arrOf cs) s)
  | some "thought_signature" => (d.getStr "signature").map fun g => setMember "signature" (.str g) s
  | _ => none

def stepEvent (m : Module) (a : Acc) (e : Json) : Except Fail Acc :=
  if (e.getObj "error").isSome then .error (Fail.inBand classify e) else
  match e.getStr "event_type" with
  | some "step.start" =>
    match e.getNat "index", e.field? "step" with
    | some i, some s => if i = a.steps.length then .ok { a with steps := a.steps ++ [s] }
                        else .error (.malformed "a step out of order")
    | _, _ => .error (.malformed "step.start")
  | some "step.delta" =>
    match e.getNat "index", e.field? "delta" with
    | some i, some d =>
      match Anthropic.updateAt (delta d) a.steps i with
      | some ss => .ok { a with steps := ss }
      | none => .error (.malformed "step.delta")
    | _, _ => .error (.malformed "step.delta")
  | some "interaction.completed" => .ok { a with done := e.field? "interaction" }
  | _ => .ok a

def assemble (m : Module) (events : List Json) : Except Fail Json := do
  let a ← events.foldlM (stepEvent m) ⟨[], none⟩
  match a.done with
  | some i => pure (setMember "steps" (arrOf a.steps) i)
  | none => .error .interrupted

def wire : Wire := { encode, decode, events := fun _ => sseJson, assemble, classify, idOk := fun _ => true }

end Spec.Interactions
