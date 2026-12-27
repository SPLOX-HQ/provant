import Spec.Chat
/-
Cohere v2 Chat: `POST /chat` under the profile's base URL (`https://api.cohere.com/v2`).

Sources (trusted to be what the provider does, docs/DESIGN.md):
  https://docs.cohere.com/docs/reasoning.md
  https://docs.cohere.com/reference/chat.md
  https://raw.githubusercontent.com/cohere-ai/cohere-developer-experience/main/cohere-openapi.yaml

Reasoning is plain text: `{type:"thinking"}` content (seal payload `t`) and `tool_plan` (payload
`p`), each sealed with its issuer's tag. Whether thinking must be passed back is not confirmed; the
chat reference allows thinking content on assistant messages, so own reasoning is sent back where it
came from. Decisions: a named tool choice and a single-tool-call limit have no Cohere form.
-/
namespace Spec.Cohere
open Json

def textItem (s : String) : Json := objOf [("type", .str "text"), ("text", .str s)]

def userContent (k j : Nat) (x : Part) : Except Reject Json :=
  match x.common with
  | .text s => pure (textItem s)
  | .image m => pure (objOf [("type", .str "image_url"), ("image_url", objOf [("url", .str m.uri)])])
  | .file .. => unsupported "a file" (some (.part k j))
  | _ => invalid "a part a user message cannot hold" (some (.part k j))

def userMessage (run : List Json) : List Json :=
  if run.isEmpty then [] else [objOf [("role", .str "user"), ("content", arrOf run.reverse)]]

/-- A user turn: tool results as role tool messages (their text items as documents), the other
parts one user message for each run of them. -/
def userMessages (k : Nat) : List (Nat × Part) → List Json → Except Reject (List Json)
  | [], run => pure (userMessage run)
  | (j, y) :: ys, run =>
    match y.common with
    | .toolResult id items _ => do
      let docs ← items.mapM fun i => match itemText i with
        | some t => pure (objOf [("type", .str "document"), ("document", objOf [("data", .str t)])])
        | none => unsupported "an image in a tool result" (some (.part k j))
      let rest ← userMessages k ys []
      pure (userMessage run ++ objOf [("role", .str "tool"), ("tool_call_id", .str id), ("content", arrOf docs)] :: rest)
    | _ => do
      let c ← userContent k j y
      userMessages k ys (c :: run)

/-- An assistant turn: own thinking and texts as content items in order, own tool_plan, calls. -/
def assistantMessage (x : Ctx) (k : Nat) (t : Turn) : Except Reject Json := do
  let items ← (indexed t.parts).mapM fun (j, y) =>
    match y.common, own y with
    | .text s, _ => pure ([textItem s], [], [])
    | .reasoning s, some "t" => pure ([objOf [("type", .str "thinking"), ("thinking", .str s)]], [], [])
    | .reasoning s, some "p" => pure ([], [s], [])
    | .toolCall id n a, _ => pure ([], [], [Chat.callJson id n a])
    | .reasoning _, _ | .artifact, _ => pure ([], [], [])
    | _, _ => unsupported "an attachment or tool result in an assistant turn" (some (.part k j))
  let content := items.flatMap (·.1)
  let plan := String.join (items.flatMap (·.2.1))
  let calls := items.flatMap (·.2.2)
  pure (objOf ([("role", .str "assistant")]
    ++ (if content.isEmpty then [] else [("content", arrOf content)])
    ++ (if plan = "" then [] else [("tool_plan", .str plan)])
    ++ (if calls.isEmpty then [] else [("tool_calls", arrOf calls)])))

/-- The further members the v2 Chat API documents (https://docs.cohere.com/reference/chat): `seed`,
`presence_penalty`, `frequency_penalty`, and a JSON `response_format` as `{"type": "json_object"}`
with the schema as `json_schema`. -/
def extra (s : Settings) : List (String × Json) :=
  (match s.seed with | some n => [("seed", Json.num n 0)] | none => [])
  ++ (match s.presencePenalty with | some d => [("presence_penalty", dec d)] | none => [])
  ++ (match s.frequencyPenalty with | some d => [("frequency_penalty", dec d)] | none => [])
  ++ (match jsonFormat s with
      | some _ => [("response_format", objOf ([("type", .str "json_object")]
          ++ ((formatSchema s).map fun j => ("json_schema", j)).toList))]
      | none => [])

def encode (x : Ctx) : Except Reject NativeRequest := do
  let tools := x.tools
  let strict ← globalStrict tools true
  if !tools.isEmpty && !x.s.parallelToolCalls then
    unsupported "a limit of one tool call per turn" (some (.setting "parallel_tool_calls"))
  if x.s.asks "response_format" && (jsonFormat x.s).isNone then refuse "response_format"
  let choice ← match x.s.toolChoice with
    | .auto => pure []
    | .none => pure [("tool_choice", Json.str "NONE")]
    | .required => pure [("tool_choice", Json.str "REQUIRED")]
    | .named _ => if tools.isEmpty then pure [] else unsupported "a named tool choice" (some (.setting "tool_choice"))
  let system ← (indexed x.system).mapM fun (j, y) =>
    match y.common with
    | .text t => pure (objOf [("role", .str "system"), ("content", .str t)])
    | _ => unsupported "a top system prompt that is not text" (some (.system j))
  let messages ← (nativeTurns x.turns).mapM fun (k, t) =>
    match t.role with
    | .user => userMessages k (indexed t.parts) []
    | .assistant => (assistantMessage x k t).map ([·])
    | .system none => pure (t.parts.filterMap fun y => match y.common with
        | .text s => some (objOf [("role", .str "system"), ("content", .str s)])
        | _ => none)
    | .system (some _) => unsupported "a system message cleared at the next user message" (some (.turn k))
  pure ⟨"/chat", [], objOf ([("model", .str x.p.model), ("messages", arrOf (system ++ messages.flatten))]
    ++ (if tools.isEmpty then [] else
          [("tools", arrOf (tools.map fun t => objOf [("type", .str "function"), ("function", objOf
              [("name", .str t.name), ("description", .str t.description), ("parameters", t.inputSchema)])]))]
          ++ (strict.map fun b => ("strict_tools", Json.bool b)).toList ++ choice)
    ++ (if x.level = "" then [] else
          [("thinking", objOf [("type", .str (if x.s.effort = .none then "disabled" else "enabled"))])])
    ++ (match x.s.maxOutputTokens with | some n => [("max_tokens", nat n)] | none => [])
    ++ (match x.s.temperature with | some d => [("temperature", dec d)] | none => [])
    ++ (match x.s.topP with | some d => [("p", dec d)] | none => [])
    ++ (if x.s.stopSequences.isEmpty then [] else [("stop_sequences", arrOf (x.s.stopSequences.map Json.str))])
    ++ [("stream", .bool x.s.stream)]
    ++ extra x.s)⟩

/-! ## Decode -/

def stopReason (calls : Bool) : String → StopReason
  | "COMPLETE" => if calls then .toolUse else .endTurn
  | "TOOL_CALL" => .toolUse
  | "MAX_TOKENS" => .maxTokens
  | "STOP_SEQUENCE" => .stopSequence
  | _ => .other

def classify : NativeError → ErrorClass := classifyWith openaiTable

def usage (r : Json) : Usage :=
  match r.path ["usage", "tokens"] with
  | some u => ⟨u.getNat "input_tokens", u.getNat "output_tokens", none, none⟩
  | none => Usage.none

/-- A chat response: finish_reason ERROR_TOXIC is a refusal (policy); else the message's
thinking (sealed `t`) and text items in order, its tool_plan (sealed `p`), its tool calls. -/
def decode (m : Module) (r : Json) : Except Fail Reply :=
  match r.getStr "finish_reason", r.field? "message" with
  | some "ERROR_TOXIC", _ => .ok (.refused .policy (some "ERROR_TOXIC"))
  | some fr, some msg =>
    let tag := sealTag m
    let content := ((msg.getArr "content").getD []).filterMap fun i =>
      match i.getStr "type" with
      | some "thinking" => (i.getStr "thinking").map fun s => ⟨.reasoning s, some ⟨tag, "t"⟩, false⟩
      | some "text" => (i.getStr "text").map fun s => ⟨.text s, none, false⟩
      | _ => none
    let plan := ((msg.getStr "tool_plan").map fun s => [⟨.reasoning s, some ⟨tag, "p"⟩, false⟩]).getD []
    match ((msg.getArr "tool_calls").getD []).mapM Chat.toolCall with
    | none => .error (.malformed "a tool call without id, name or arguments")
    | some calls =>
      let ps : List Part := content ++ plan ++ calls
      .ok (.turn ⟨.assistant, ps⟩ (stopReason (!calls.isEmpty) fr) (usage r))
  | _, _ => if (r.getStr "message").isSome then .error (Fail.inBand classify r)
            else .error (.malformed "a response without message and finish_reason")

/-! ## Stream -/

structure Acc where
  content : List Json
  plan : String
  calls : List Chat.Call
  finish : Option String
  usage : Option Json

/-- One event by its `type`: content-start and content-delta build the content items (thinking or text),
tool-plan-delta the plan, tool-call-start and tool-call-delta the calls; message-end gives finish_reason and
usage; anything else changes nothing. -/
def step (m : Module) (a : Acc) (e : Json) : Except Fail Acc :=
  let c := (e.path ["delta", "message", "content"]).getD (objOf [])
  let tc := (e.path ["delta", "message", "tool_calls"]).getD (objOf [])
  match e.getStr "type" with
  | some "content-start" =>
    let kind := if (c.getStr "thinking").isSome then "thinking" else "text"
    .ok { a with content := a.content ++ [objOf [("type", .str kind), (kind, .str ((c.getStr kind).getD ""))]] }
  | some "content-delta" =>
    match a.content.getLast? with
    | some last =>
      let kind := (last.getStr "type").getD "text"
      .ok { a with content := a.content.dropLast ++ [setMember kind (.str ((last.getStr kind).getD "" ++ (c.getStr kind).getD "")) last] }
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

def assemble (m : Module) (events : List Json) : Except Fail Json := do
  let a ← events.foldlM (step m) ⟨[], "", [], none, none⟩
  match a.finish with
  | none => .error .interrupted
  | some fr =>
    pure (objOf ([("finish_reason", .str fr), ("message", objOf ([("role", .str "assistant"), ("content", arrOf a.content)]
      ++ (if a.plan = "" then [] else [("tool_plan", .str a.plan)])
      ++ (if a.calls.isEmpty then [] else [("tool_calls", arrOf (a.calls.map fun c =>
            objOf [("id", .str c.id), ("type", .str "function"),
                   ("function", objOf [("name", .str c.name), ("arguments", .str c.args)])]))])))]
      ++ (match a.usage with | some u => [("usage", u)] | none => [])))

def wire : Wire := { encode, decode, events := fun _ => sseJson, assemble, classify, idOk := fun i => !i.isEmpty }

end Spec.Cohere
