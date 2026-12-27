import Spec.Wire
/-
OpenAI Responses, stateless: OpenAI, Azure OpenAI v1 and xAI (`ResponsesHost`), the same wire under
the path `/responses` of each one's base URL.

Sources (trusted to be what the provider does, docs/DESIGN.md):
  https://developers.openai.com/api/docs/guides/reasoning.md
  https://developers.openai.com/api/docs/guides/keep-prefix-unchanged.md
  https://developers.openai.com/api/docs/guides/streaming-responses.md
  https://developers.openai.com/api/reference/resources/responses/streaming-events.md
  https://developers.openai.com/api/reference/resources/responses/methods/create.md
  https://github.com/openai/openai-python/blob/main/src/openai/types/responses/response.py
  https://learn.microsoft.com/en-us/azure/ai-foundry/openai/how-to/responses
  https://docs.grok.com/developers/model-capabilities/text/reasoning.md

Every output item is sealed whole: a reasoning item with its encrypted_content, an assistant
message with its `phase`, a function_call with its ids. To its own issuer (organisation or team as
the account, model family, prefix and end user: `accepts`) it goes back verbatim, in place; any
other target receives its common layer. A mismatched blob is never sent, so the provider never has
to remove one silently. `store: false`, no previous_response_id: every request is stateless.
-/
namespace Spec.Responses
open Json

def textItem (kind s : String) : Json := objOf [("type", .str kind), ("text", .str s)]

/-- A user attachment as an input content item. -/
def input (k j : Nat) (x : Part) : Except Reject Json :=
  match x.common with
  | .text s => pure (textItem "input_text" s)
  | .image m => pure (objOf [("type", .str "input_image"), ("image_url", .str m.uri)])
  | .file (.inline m d) n => pure (objOf ([("type", .str "input_file")]
      ++ (match n with | some f => [("filename", .str f)] | none => [])
      ++ [("file_data", .str (Media.inline m d).uri)]))
  | .file (.url _ u) _ => pure (objOf [("type", .str "input_file"), ("file_url", .str u)])
  | _ => invalid "a part a user message cannot hold" (some (.part k j))

/-- A function_call_output's output: one text (texts and JSON joined by newlines) or, when the
result holds an image, the list of its items. -/
def output (items : List ResultItem) : Json :=
  match items.mapM itemText with
  | some ts => .str ("\n".intercalate ts)
  | none => arrOf (items.map fun
      | .text s => textItem "input_text" s
      | .json v => textItem "input_text" v.compact
      | .image m => objOf [("type", .str "input_image"), ("image_url", .str m.uri)])

def message (role : String) (content : List Json) : Json :=
  objOf [("type", .str "message"), ("role", .str role), ("content", arrOf content)]

/-- The items of a user turn: its tool results as function_call_output items, its other parts as
one message item for each run of them, all in order. -/
def userItems (k : Nat) : List (Nat × Part) → List Json → Except Reject (List Json)
  | [], [] => pure []
  | [], run => pure [message "user" run.reverse]
  | (j, x) :: xs, run =>
    match x.common with
    | .toolResult id items _ => do
      let rest ← userItems k xs []
      pure ((if run.isEmpty then [] else [message "user" run.reverse])
        ++ objOf [("type", .str "function_call_output"), ("call_id", .str id), ("output", output items)] :: rest)
    | _ => do
      let i ← input k j x
      userItems k xs (i :: run)

/-- The items of an assistant turn, one per part: with a seal it may take back, the item as it
came; else a text is an assistant message, a call a function_call. -/
def assistantItem (x : Ctx) (k j : Nat) (y : Part) : Except Reject (Option Json) :=
  match (own y).bind readJson, y.common with
  | some item, _ => pure (some item)
  | none, .text s => pure (some (objOf [("type", .str "message"), ("role", .str "assistant"),
      ("content", arrOf [objOf [("type", .str "output_text"), ("text", .str s)]])]))
  | none, .toolCall id n a => pure (some (objOf [("type", .str "function_call"), ("call_id", .str id),
      ("name", .str n), ("arguments", .str (Json.obj a).compact)]))
  | none, .reasoning _ | none, .artifact => pure none
  | none, _ => unsupported "an attachment or tool result in an assistant turn" (some (.part k j))

def turnItems (x : Ctx) (k : Nat) (t : Turn) : Except Reject (List Json) :=
  match t.role with
  | .user => userItems k (indexed t.parts) []
  | .assistant => do
    let is ← (indexed t.parts).mapM fun (j, y) => assistantItem x k j y
    pure (is.filterMap id)
  | .system none => pure [message "developer" (t.parts.filterMap fun y =>
      match y.common with | .text s => some (textItem "input_text" s) | _ => none)]
  | .system (some _) => unsupported "a system message cleared at the next user message" (some (.turn k))

def toolJson (strict : Bool) (t : Tool) : Json :=
  objOf [("type", .str "function"), ("name", .str t.name), ("description", .str t.description),
         ("parameters", t.inputSchema), ("strict", .bool (t.strict.getD strict))]

def choiceJson : ToolChoice → Json
  | .auto => .str "auto"
  | .none => .str "none"
  | .required => .str "required"
  | .named n => objOf [("type", .str "function"), ("name", .str n)]

/-- A JSON response_format as `text.format`
(https://platform.openai.com/docs/api-reference/responses/create): `{"type": "json_object"}`, or
`{"type": "json_schema"}` followed by the members of the client's `json_schema` (name, schema,
strict, description, as given). -/
def textFormat (s : Settings) : Option Json :=
  match jsonFormat s with
  | some "json_schema" =>
    some (objOf ([("type", .str "json_schema")]
      ++ ((s.responseFormat.bind (·.getObj "json_schema")).map Json.Members.toList).getD []))
  | some _ => some (objOf [("type", .str "json_object")])
  | none => none

/-- The request. The top system prompt is a system message first in the input; a
mid-conversation system message is a developer message appended where it stands. Stop sequences
cannot be expressed on Responses. -/
def encode (x : Ctx) : Except Reject NativeRequest := do
  if !x.s.stopSequences.isEmpty then unsupported "stop sequences" (some (.setting "stop"))
  if x.s.asks "response_format" && (jsonFormat x.s).isNone then refuse "response_format"
  let system ← (indexed x.system).mapM fun (j, y) =>
    match y.common with
    | .text t => pure (textItem "input_text" t)
    | _ => unsupported "a top system prompt that is not text" (some (.system j))
  let items ← (nativeTurns x.turns).mapM fun (k, t) => turnItems x k t
  let tools := x.tools
  pure ⟨"/responses", [], objOf ([("model", .str x.p.model)]
    ++ (if tools.isEmpty then [] else [("tools", arrOf (tools.map (toolJson x.s.strictTools)))])
    ++ [("input", arrOf ((if system.isEmpty then [] else [message "system" system]) ++ items.flatten))]
    ++ (if tools.isEmpty then [] else [("tool_choice", choiceJson x.s.toolChoice)]
          ++ (if x.s.parallelToolCalls then [] else [("parallel_tool_calls", .bool false)]))
    ++ (match x.s.maxOutputTokens with | some n => [("max_output_tokens", nat n)] | none => [])
    ++ (if x.level = "" then [] else
          [("reasoning", objOf ([("effort", .str x.level)]
            ++ if x.s.effort = .none then [] else [("summary", .str "auto")]))])
    ++ [("include", arrOf [.str "reasoning.encrypted_content"]), ("store", .bool false),
        ("stream", .bool x.s.stream)]
    ++ (match x.s.temperature with | some d => [("temperature", dec d)] | none => [])
    ++ (match x.s.topP with | some d => [("top_p", dec d)] | none => [])
    ++ (match x.s.endUser, x.p.module with
        | some u, .responses .xai => [("user", .str u)]
        | some u, _ => [("safety_identifier", .str u)]
        | none, _ => [])
    ++ (match textFormat x.s with
        | some f => [("text", objOf [("format", f)])]
        | none => []))⟩

/-! ## Decode -/

/-- The texts of a list of content or summary items, joined. -/
def texts (sep : String) (j : Option Json) : String :=
  sep.intercalate (((j.bind items?).getD []).filterMap (·.getStr "text"))

/-- An output item as a neutral part, sealed whole: reasoning (its reasoning_text, else its
summary), an assistant message (its output_text), a function_call; any other item is an artifact.
none: malformed. -/
def item (tag : Tag) (j : Json) : Option Part :=
  let sealed := some ⟨tag, j.compact⟩
  match j.getStr "type" with
  | some "reasoning" =>
    let content := texts "" (j.field? "content")
    some ⟨.reasoning (if content = "" then texts "\n\n" (j.field? "summary") else content), sealed, false⟩
  | some "message" => some ⟨.text (texts "" (j.field? "content")), sealed, false⟩
  | some "function_call" => do
    pure ⟨.toolCall (← j.getStr "call_id") (← j.getStr "name") (argsObject (← j.getStr "arguments")), sealed, false⟩
  | _ => some ⟨.artifact, sealed, false⟩

/-- Whether an output message holds a refusal. -/
def refusalIn (items : List Json) : Bool :=
  items.any fun i => i.getStr "type" == some "message" &&
    ((i.getArr "content").getD []).any (·.getStr "type" == some "refusal")

def classify : NativeError → ErrorClass := classifyWith openaiTable

def usage (r : Json) : Usage :=
  match r.field? "usage" with
  | some u => ⟨u.getNat "input_tokens", u.getNat "output_tokens",
               (u.path ["input_tokens_details", "cached_tokens"]).bind nat?,
               (u.path ["output_tokens_details", "reasoning_tokens"]).bind nat?⟩
  | none => Usage.none

/-- A response: status failed is its error; an error body its error; incomplete for
content_filter, or an output message holding a refusal, a refusal (policy); else the output items
in order, with the stop reason (incomplete for max_output_tokens: maxTokens; a function_call:
toolUse) and usage. -/
def decode (m : Module) (r : Json) : Except Fail Reply :=
  if r.getStr "status" = some "failed" then
    .error (Fail.inBand classify (objOf [("error", (r.field? "error").getD .null)])) else
  if (r.getObj "error").isSome then .error (Fail.inBand classify r) else
  match r.getArr "output" with
  | none => .error (.malformed "a response without output")
  | some items =>
    let why := (r.path ["incomplete_details", "reason"]).bind str?
    if why = some "content_filter" then .ok (.refused .policy (some "content_filter")) else
    if refusalIn items then .ok (.refused .policy none) else
    match items.mapM (item (sealTag m)) with
    | none => .error (.malformed "a function_call without call_id, name or arguments")
    | some ps =>
      let stop := if why = some "max_output_tokens" then StopReason.maxTokens
        else if ps.any (·.common.isToolCall) then .toolUse else .endTurn
      .ok (.turn ⟨.assistant, ps⟩ stop (usage r))

/-- The response a stream adds up to: the `response` of response.completed or
response.incomplete; response.failed and error events are errors of the same model; a stream
without either end is interrupted. Every other event repeats what the final response holds. -/
def assemble (m : Module) (events : List Json) : Except Fail Json :=
  match events.findSome? fun e =>
    match e.getStr "type" with
    | some "response.completed" | some "response.incomplete" => some (.ok ((e.field? "response").getD .null))
    | some "response.failed" => some (.ok ((e.field? "response").getD .null))
    | some "error" => some (.error (Fail.inBand classify e))
    | _ => none with
  | some r => r
  | none => .error .interrupted

def wire : Wire :=
  { encode, decode, events := fun _ => sseJson, assemble, classify, idOk := fun i => !i.isEmpty }

end Spec.Responses
