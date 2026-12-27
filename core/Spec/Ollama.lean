import Spec.Chat
/-
Ollama native chat: `POST /api/chat`, NDJSON stream.

Sources (trusted to be what the provider does, docs/DESIGN.md):
  https://docs.ollama.com/api/chat.md ; https://docs.ollama.com/capabilities/thinking.md
  https://github.com/ollama/ollama/blob/main/api/types.go   (Message.ToolName `tool_name`, Thinking `thinking`)

Reasoning is `message.thinking`, plain text, sealed with its issuer's tag (payload empty) and sent
back on the assistant message. Tool calls have no id on the wire: a call gets the neutral id
`call_{k}_{j}` from its turn and position, and a result names its call by `tool_name`. Decisions:
images must be bytes; files, a tool choice other than auto and a single-tool-call limit have no
Ollama form.
-/
namespace Spec.Ollama
open Json

/-- The user message of a run of parts: its texts (newest first in `ts`) joined, its images (newest
first in `is`) as base64 in `images`; none for an empty run. -/
def userRun : List String → List String → List Json
  | [], [] => []
  | ts, is => [objOf ([("role", .str "user"), ("content", .str ("\n".intercalate ts.reverse))]
      ++ if is.isEmpty then [] else [("images", arrOf (is.reverse.map Json.str))])]

/-- A user turn: tool results as role tool messages with `tool_name`, the other parts one user
message for each run of them (texts joined, images as base64 in `images`). -/
def userMessages (x : Ctx) (k : Nat) : List (Nat × Part) → List String → List String → Except Reject (List Json)
  | [], ts, is => pure (userRun ts is)
  | (j, y) :: ys, ts, is =>
    match y.common with
    | .toolResult id items _ => do
      let text ← match items.mapM itemText with
        | some t => pure ("\n".intercalate t)
        | none => unsupported "an image in a tool result" (some (.part k j))
      let name ← match callName x.turns k id with
        | some n => pure n
        | none => invalid "a tool result that answers no earlier tool call" (some (.part k j))
      let rest ← userMessages x k ys [] []
      pure (userRun ts is ++ objOf [("role", .str "tool"), ("content", .str text), ("tool_name", .str name)] :: rest)
    | .text s => userMessages x k ys (s :: ts) is
    | .image (.inline _ d) => userMessages x k ys ts (d :: is)
    | .image (.url ..) => unsupported "an image by URL" (some (.part k j))
    | .file .. => unsupported "a file" (some (.part k j))
    | _ => invalid "a part a user message cannot hold" (some (.part k j))

def assistantMessage (x : Ctx) (k : Nat) (t : Turn) : Except Reject Json := do
  let items ← (indexed t.parts).mapM fun (j, y) =>
    match y.common, own y with
    | .text s, _ => pure (s, "", [])
    | .reasoning s, some _ => pure ("", s, [])
    | .toolCall _ n a, _ => pure ("", "", [objOf [("function", objOf [("name", .str n), ("arguments", .obj a)])]])
    | .reasoning _, none | .artifact, _ => pure ("", "", [])
    | _, _ => unsupported "an attachment or tool result in an assistant turn" (some (.part k j))
  let thinking := String.join (items.map (·.2.1))
  let calls := items.flatMap (·.2.2)
  pure (objOf ([("role", .str "assistant"), ("content", .str (String.join (items.map (·.1))))]
    ++ (if thinking = "" then [] else [("thinking", .str thinking)])
    ++ (if calls.isEmpty then [] else [("tool_calls", arrOf calls)])))

/-- `think`: false at effort none; else the profile's level when it is one Ollama names, else true. -/
def think (x : Ctx) : Json :=
  if x.s.effort = .none then .bool false
  else if ["low", "medium", "high"].contains x.level then .str x.level else .bool true

def encode (x : Ctx) : Except Reject NativeRequest := do
  let tools := x.tools
  let _ ← globalStrict tools false
  if !tools.isEmpty && x.s.toolChoice != .auto then unsupported "a tool choice other than auto" (some (.setting "tool_choice"))
  if !tools.isEmpty && !x.s.parallelToolCalls then
    unsupported "a limit of one tool call per turn" (some (.setting "parallel_tool_calls"))
  if x.s.asks "response_format" && (jsonFormat x.s).isNone then refuse "response_format"
  let system ← (indexed x.system).mapM fun (j, y) =>
    match y.common with
    | .text t => pure (objOf [("role", .str "system"), ("content", .str t)])
    | _ => unsupported "a top system prompt that is not text" (some (.system j))
  let messages ← (nativeTurns x.turns).mapM fun (k, t) =>
    match t.role with
    | .user => userMessages x k (indexed t.parts) [] []
    | .assistant => (assistantMessage x k t).map ([·])
    | .system none => pure (t.parts.filterMap fun y => match y.common with
        | .text s => some (objOf [("role", .str "system"), ("content", .str s)])
        | _ => none)
    | .system (some _) => unsupported "a system message cleared at the next user message" (some (.turn k))
  let options := (match x.s.maxOutputTokens with | some n => [("num_predict", nat n)] | none => [])
    ++ (match x.s.temperature with | some d => [("temperature", dec d)] | none => [])
    ++ (match x.s.topP with | some d => [("top_p", dec d)] | none => [])
    ++ (if x.s.stopSequences.isEmpty then [] else [("stop", arrOf (x.s.stopSequences.map Json.str))])
    ++ (match x.s.seed with | some n => [("seed", Json.num n 0)] | none => [])
    ++ (match x.s.presencePenalty with | some d => [("presence_penalty", dec d)] | none => [])
    ++ (match x.s.frequencyPenalty with | some d => [("frequency_penalty", dec d)] | none => [])
  pure ⟨"/api/chat", [], objOf ([("model", .str x.p.model), ("messages", arrOf (system ++ messages.flatten))]
    ++ (if tools.isEmpty then [] else
          [("tools", arrOf (tools.map fun t => objOf [("type", .str "function"), ("function", objOf
              [("name", .str t.name), ("description", .str t.description), ("parameters", t.inputSchema)])]))])
    ++ [("stream", .bool x.s.stream)] ++ (if x.level = "" then [] else [("think", think x)])
    ++ (if options.isEmpty then [] else [("options", objOf options)])
    ++ (match jsonFormat x.s with
        | some "json_schema" => [("format", (formatSchema x.s).getD (.str "json"))]
        | some _ => [("format", .str "json")]
        | none => []))⟩

/-! ## Decode -/

def classify : NativeError → ErrorClass := classifyWith []

/-- A final response (`done: true`): an `error` member is its error; else its thinking (sealed),
content and tool calls (no ids: the gateway gives them), with done_reason and the eval counts. -/
def decode (m : Module) (r : Json) : Except Fail Reply :=
  if (r.getStr "error").isSome then .error (Fail.inBand classify r) else
  match r.field? "message" with
  | none => .error (.malformed "a response without message")
  | some msg =>
    let thinking := (msg.getStr "thinking").getD ""
    let text := (msg.getStr "content").getD ""
    let calls := ((msg.getArr "tool_calls").getD []).mapM fun tc => do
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

/-! ## Stream -/

structure Acc where
  thinking : String
  content : String
  calls : List Json
  final : Option Json

/-- One NDJSON line: an error is an error of the same model; else its message's thinking and
content are appended, its tool calls added; the line with `done: true` ends the stream. -/
def step (m : Module) (a : Acc) (e : Json) : Except Fail Acc :=
  if (e.getStr "error").isSome then .error (Fail.inBand classify e) else
  let m := (e.field? "message").getD (objOf [])
  let a := { a with thinking := a.thinking ++ (m.getStr "thinking").getD "",
                    content := a.content ++ (m.getStr "content").getD "",
                    calls := a.calls ++ (m.getArr "tool_calls").getD [] }
  if e.getBool "done" = some true then .ok { a with final := some e } else .ok a

def assemble (m : Module) (events : List Json) : Except Fail Json := do
  let a ← events.foldlM (step m) ⟨"", "", [], none⟩
  match a.final with
  | none => .error .interrupted
  | some f => pure (setMember "message" (objOf ([("role", .str "assistant"), ("content", .str a.content)]
      ++ (if a.thinking = "" then [] else [("thinking", .str a.thinking)])
      ++ (if a.calls.isEmpty then [] else [("tool_calls", arrOf a.calls)]))) f)

/-- The events: each complete NDJSON line, read as JSON. -/
def events (m : Module) : StreamInput → Except Fail (List Json)
  | .text chunks => (ndjsonLines (chars (String.join chunks))).mapM fun l =>
    match readChars l with
    | some j => .ok j
    | none => .error (.malformed "an NDJSON line that is not JSON")
  | .events _ => .error (.malformed "an AWS event-stream where NDJSON was expected")

def wire : Wire := { encode, decode, events, assemble, classify, idOk := fun _ => true }

end Spec.Ollama
