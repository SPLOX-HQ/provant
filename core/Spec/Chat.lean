import Spec.Anthropic
/-
Chat completions: one module parameterised by a dialect profile (where reasoning is carried, and
when it is passed back), and Mistral, whose reasoning is a thinking chunk inside `content`. All
under the path `/chat/completions` of the profile's base URL.

Sources (trusted to be what the provider does, docs/DESIGN.md):
  https://github.com/openai/openai-python/blob/main/src/openai/types/chat/chat_completion_message.py
  https://developers.openai.com/api/reference/resources/chat/subresources/completions/methods/create.md
  https://api-docs.deepseek.com/guides/thinking_mode.md   (with tools, reasoning_content on every later request, else 400)
  https://platform.kimi.ai/docs/guide/use-thinking-models.md ; https://docs.z.ai/guides/capabilities/thinking-mode.md
  https://docs.vllm.ai/en/latest/features/reasoning_outputs.html ; https://console.groq.com/docs/reasoning.md
  https://inference-docs.cerebras.ai/capabilities/reasoning.md
  https://openrouter.ai/docs/guides/best-practices/reasoning-tokens.md   (reasoning_details, unmodified, in order)
  https://ark.volcengine.com/region:cn-beijing/docs/agent-model-invocation-practice.md   (encrypted_content)
  https://www.alibabacloud.com/help/en/model-studio/qwen-api-via-openai-chat-completions
  https://docs.mistral.ai/capabilities/reasoning/ ; https://docs.mistral.ai/openapi.yaml

Seals: the reasoning of a reply is one reasoning part sealed with its issuer's tag; its payload is
the opaque part of it: the whole reasoning_details array (compact), the encrypted_content blob, or
empty when the reasoning is plain text. Own reasoning goes back where the dialect carries it, when
its pass-back rule says so; another issuer's never (`prepare`).
-/
namespace Spec.Chat
open Json

/-- The dialect of a profile; Mistral as its own. -/
inductive Flavor where
  | dialect (carrier : ReasoningCarrier) (passBack : PassBack)
  | mistral

def flavor (m : Module) : Flavor :=
  match m with
  | .chat c b => .dialect c b
  | _ => .mistral

/-- Whether own reasoning is sent back in this request: always; in tool loops once the request has
tools (DeepSeek: then on every assistant message); never. Mistral: always (the docs: replay the
full assistant message). -/
def sendsReasoning (f : Flavor) (tools : List Tool) : Bool :=
  match f with
  | .dialect _ .always => true
  | .dialect _ .inToolLoops => !tools.isEmpty
  | .dialect _ .never => false
  | .mistral => true

def textChunk (s : String) : Json := objOf [("type", .str "text"), ("text", .str s)]

def userContent (k j : Nat) (x : Part) : Except Reject Json :=
  match x.common with
  | .text s => pure (textChunk s)
  | .image m => pure (objOf [("type", .str "image_url"), ("image_url", objOf [("url", .str m.uri)])])
  | .file .. => unsupported "a file" (some (.part k j))
  | _ => invalid "a part a user message cannot hold" (some (.part k j))

def userMessage (run : List Json) : List Json :=
  match run.reverse with
  | [] => []
  | [c] => match c.getStr "type", c.getStr "text" with
    | some "text", some s => [objOf [("role", .str "user"), ("content", .str s)]]
    | _, _ => [objOf [("role", .str "user"), ("content", arrOf [c])]]
  | cs => [objOf [("role", .str "user"), ("content", arrOf cs)]]

/-- The messages of a user turn: a tool result is a role tool message with tool_call_id (on Mistral
also the name of its call), its content the text of its items; the other parts, one user message for
each run of them (a single text as a string). -/
def userMessages (x : Ctx) (k : Nat) : List (Nat × Part) → List Json → Except Reject (List Json)
  | [], run => pure (userMessage run)
  | (j, y) :: ys, run =>
    match y.common with
    | .toolResult id items _ => do
      let text ← match items.mapM itemText with
        | some ts => pure ("\n".intercalate ts)
        | none => unsupported "an image in a tool result" (some (.part k j))
      let name ← match flavor x.p.module, callName x.turns k id with
        | .mistral, some n => pure [("name", Json.str n)]
        | .mistral, none => invalid "a tool result that answers no earlier tool call" (some (.part k j))
        | _, _ => pure []
      let rest ← userMessages x k ys []
      pure (userMessage run ++ objOf ([("role", .str "tool"), ("tool_call_id", .str id)] ++ name
        ++ [("content", .str text)]) :: rest)
    | _ => do
      let c ← userContent k j y
      userMessages x k ys (c :: run)

/-- What an assistant turn holds for a chat message. -/
structure Assistant where
  text : String
  calls : List Json
  /-- Own reasoning: its text and seal payload. -/
  own : List (String × String)

def callJson (id n : String) (a : Json.Members) : Json :=
  objOf [("id", .str id), ("type", .str "function"),
         ("function", objOf [("name", .str n), ("arguments", .str (Json.obj a).compact)])]

def collect (x : Ctx) (k : Nat) : List (Nat × Part) → Except Reject Assistant
  | [] => pure ⟨"", [], []⟩
  | (j, y) :: ys => do
    let r ← collect x k ys
    match y.common, own y with
    | .text s, _ => pure { r with text := s ++ r.text }
    | .toolCall id n a, _ => pure { r with calls := callJson id n a :: r.calls }
    | .reasoning s, some g => pure { r with own := (s, g) :: r.own }
    | .reasoning s, none => pure { r with own := (s, "") :: r.own }
    | .artifact, _ => pure r
    | _, _ => unsupported "an attachment or tool result in an assistant turn" (some (.part k j))

/-- The assistant message of a turn: its texts joined as `content` (null when empty and there are
calls), its calls as tool_calls, and own reasoning where the flavour carries it, when it is sent
back (`sendsReasoning`). For reasoning_content and reasoning, a sent-back message with no own
reasoning carries the field empty, so that a provider that requires it (DeepSeek) never sees it
missing. -/
def assistantMessage (f : Flavor) (send : Bool) (a : Assistant) : Json :=
  let r := String.join (a.own.map (·.1))
  let blob := String.join (a.own.map (·.2))
  let has := send && !a.own.isEmpty
  let plain := fun (t : String) => if t = "" && !a.calls.isEmpty then Json.null else .str t
  let content : Json := match f with
    | .dialect .think _ => plain (if has then "<think>" ++ r ++ "</think>" ++ a.text else a.text)
    | .mistral =>
      if has then arrOf ([objOf [("type", .str "thinking"), ("thinking", arrOf [textChunk r])]]
        ++ if a.text = "" then [] else [textChunk a.text])
      else plain a.text
    | _ => plain a.text
  let carried : List (String × Json) := match f with
    | .dialect .reasoningContent _ => if send then [("reasoning_content", .str r)] else []
    | .dialect .reasoning _ => if send then [("reasoning", .str r)] else []
    | .dialect .reasoningDetails _ =>
      if has && blob == "" && r != "" then [("reasoning", .str r)]
      else if has then [("reasoning_details", arrOf (a.own.flatMap fun (_, g) => ((readJson g).bind items?).getD []))]
      else []
    | .dialect .encryptedOnMessage _ =>
      if has then [("reasoning_content", .str r)] ++ (if blob = "" then [] else [("encrypted_content", .str blob)])
      else []
    | _ => []
  objOf ([("role", .str "assistant"), ("content", content)] ++ carried
    ++ if a.calls.isEmpty then [] else [("tool_calls", arrOf a.calls)])

def turnMessages (x : Ctx) (k : Nat) (t : Turn) : Except Reject (List Json) :=
  match t.role with
  | .user => userMessages x k (indexed t.parts) []
  | .assistant => do
    let a ← collect x k (indexed t.parts)
    pure [assistantMessage (flavor x.p.module) (sendsReasoning (flavor x.p.module) x.tools) a]
  | .system none => pure (t.parts.filterMap fun y => match y.common with
      | .text s => some (objOf [("role", .str "system"), ("content", .str s)])
      | _ => none)
  | .system (some _) => unsupported "a system message cleared at the next user message" (some (.turn k))

def choiceJson (f : Flavor) : ToolChoice → Json
  | .auto => .str "auto"
  | .none => .str "none"
  | .required => .str (match f with | .mistral => "any" | _ => "required")
  | .named n => objOf [("type", .str "function"), ("function", objOf [("name", .str n)])]

/-- The standard members passed through as the client gave them, after the request's other members:
`seed`, `n`, `response_format`, `logprobs`, `top_logprobs`, `presence_penalty`, `frequency_penalty`,
`logit_bias`. Mistral's API names the seed `random_seed` (it has no `logprobs`, `top_logprobs`,
`logit_bias`: the gateway refuses them, `uncarried`). -/
def standard (f : Flavor) (s : Settings) : List (String × Json) :=
  (match s.seed with
   | some n => [(match f with | .mistral => "random_seed" | _ => "seed", Json.num n 0)]
   | none => [])
  ++ (match s.n with | some k => [("n", nat k)] | none => [])
  ++ (match s.responseFormat with | some v => [("response_format", v)] | none => [])
  ++ (match s.logprobs with | some b => [("logprobs", .bool b)] | none => [])
  ++ (match s.topLogprobs with | some k => [("top_logprobs", nat k)] | none => [])
  ++ (match s.presencePenalty with | some d => [("presence_penalty", dec d)] | none => [])
  ++ (match s.frequencyPenalty with | some d => [("frequency_penalty", dec d)] | none => [])
  ++ (match s.logitBias with | some v => [("logit_bias", v)] | none => [])

/-- The request. The output limit is `max_completion_tokens` on plain OpenAI chat completions,
`max_tokens` elsewhere; the effort is the profile's native name in `reasoning_effort` (no member
when that name is empty); the end user is `user` where the dialect has it (not Mistral). -/
def encode (x : Ctx) : Except Reject NativeRequest := do
  let f := flavor x.p.module
  let tools := x.tools
  let system ← (indexed x.system).mapM fun (j, y) =>
    match y.common with
    | .text t => pure (objOf [("role", .str "system"), ("content", .str t)])
    | _ => unsupported "a top system prompt that is not text" (some (.system j))
  let messages ← (nativeTurns x.turns).mapM fun (k, t) => turnMessages x k t
  let maxKey := match f with | .dialect .none _ => "max_completion_tokens" | _ => "max_tokens"
  pure ⟨"/chat/completions", [], objOf ([("model", .str x.p.model), ("messages", arrOf (system ++ messages.flatten))]
    ++ (if tools.isEmpty then [] else
          [("tools", arrOf (tools.map fun t => objOf [("type", .str "function"), ("function", objOf
              ([("name", .str t.name), ("description", .str t.description), ("parameters", t.inputSchema)]
                ++ strictMember t.strict))])),
           ("tool_choice", choiceJson f x.s.toolChoice)]
          ++ (if x.s.parallelToolCalls then [] else [("parallel_tool_calls", .bool false)]))
    ++ (match x.s.maxOutputTokens with | some n => [(maxKey, nat n)] | none => [])
    ++ (if x.level = "" then [] else [("reasoning_effort", .str x.level)])
    ++ [("stream", .bool x.s.stream)]
    ++ (match f with
        | .mistral => []
        | _ => if x.s.stream then [("stream_options", objOf [("include_usage", .bool true)])] else [])
    ++ (match x.s.temperature with | some d => [("temperature", dec d)] | none => [])
    ++ (match x.s.topP with | some d => [("top_p", dec d)] | none => [])
    ++ (if x.s.stopSequences.isEmpty then [] else [("stop", arrOf (x.s.stopSequences.map Json.str))])
    ++ (match f, x.s.endUser with
        | .dialect .., some u => [("user", .str u)]
        | _, _ => [])
    ++ standard f x.s)⟩

/-! ## Decode -/

/-- `pat` and the text after its first occurrence: the text before it, and after it. -/
def splitOn (pat : List Char) : List Char → Option (List Char × List Char)
  | [] => if pat = [] then some ([], []) else none
  | c :: cs =>
    if pat.isPrefixOf (c :: cs) then some ([], (c :: cs).drop pat.length)
    else (splitOn pat cs).map fun (a, b) => (c :: a, b)

/-- `<think>…</think>` at the start of content: the reasoning and the rest of the content. -/
def splitThink (s : String) : Option (String × String) :=
  if "<think>".toList.isPrefixOf s.toList then
    (splitOn "</think>".toList (s.toList.drop 7)).map fun (a, b) => (strOf a, strOf b)
  else none

/-- Mistral content chunks: the thinking text and the text. -/
def chunks (cs : List Json) : String × String :=
  (String.join (cs.filterMap fun c => if c.getStr "type" = some "thinking"
      then some (String.join (((c.getArr "thinking").getD []).filterMap (·.getStr "text"))) else none),
   String.join (cs.filterMap fun c => if c.getStr "type" = some "text" then c.getStr "text" else none))

/-- The reasoning (text and seal payload) and the visible text of a message, by flavour. -/
def reasoningAndText (f : Flavor) (m : Json) : Option (String × String) × String :=
  let content := (m.getStr "content").getD ""
  let some' := fun (r g : String) => if r = "" && g = "" then none else some (r, g)
  match f with
  | .dialect .reasoningContent _ => (some' ((m.getStr "reasoning_content").getD "") "", content)
  | .dialect .reasoning _ => (some' ((m.getStr "reasoning").getD "") "", content)
  | .dialect .reasoningDetails _ =>
    match m.getArr "reasoning_details" with
    | some (d :: ds) => (some ((m.getStr "reasoning").getD "", (arrOf (d :: ds)).compact), content)
    | _ => (some' ((m.getStr "reasoning").getD "") "", content)
  | .dialect .think _ =>
    match splitThink content with
    | some (r, rest) => (some (r, ""), rest)
    | none => (none, content)
  | .dialect .encryptedOnMessage _ =>
    (some' ((m.getStr "reasoning_content").getD "") ((m.getStr "encrypted_content").getD ""), content)
  | .dialect .none _ => (none, content)
  | .mistral =>
    match m.getArr "content" with
    | some cs => let (r, t) := chunks cs; (some' r "", t)
    | none => (none, content)

def toolCall (j : Json) : Option Part := do
  let fn ← j.field? "function"
  pure ⟨.toolCall (← j.getStr "id") (← fn.getStr "name") (argsObject (← fn.getStr "arguments")), none, false⟩

def stopReason : String → StopReason
  | "stop" => .endTurn
  | "length" | "model_length" => .maxTokens
  | "tool_calls" | "function_call" => .toolUse
  | _ => .other

def classify : NativeError → ErrorClass := classifyWith openaiTable

def usage (r : Json) : Usage :=
  match r.field? "usage" with
  | some u => ⟨u.getNat "prompt_tokens", u.getNat "completion_tokens",
               (u.path ["prompt_tokens_details", "cached_tokens"]).bind nat?,
               (u.path ["completion_tokens_details", "reasoning_tokens"]).bind nat?⟩
  | none => Usage.none

/-- A completion: an error body is its error; a message with a refusal, or finish_reason
content_filter, a refusal (policy); else the first choice's message: its reasoning (sealed), its
text, its tool calls, in that order. -/
def decode (m : Module) (r : Json) : Except Fail Reply :=
  if (r.getObj "error").isSome then .error (Fail.inBand classify r) else
  match (r.getArr "choices").bind List.head? with
  | none => .error (.malformed "a completion with no choice")
  | some ch =>
    let fr := (ch.getStr "finish_reason").getD ""
    if fr = "content_filter" then .ok (.refused .policy (some "content_filter")) else
    match ch.field? "message" with
    | none => .error (.malformed "a choice without message")
    | some msg =>
      if ((msg.getStr "refusal").getD "") ≠ "" then .ok (.refused .policy none) else
      let (rs, text) := reasoningAndText (flavor m) msg
      match ((msg.getArr "tool_calls").getD []).mapM toolCall with
      | none => .error (.malformed "a tool call without id, name or arguments")
      | some calls =>
        let tag := sealTag m
        let ps := (match rs with | some (s, g) => [⟨.reasoning s, some ⟨tag, g⟩, false⟩] | none => [])
          ++ (if text = "" then [] else [⟨.text text, none, false⟩]) ++ calls
        .ok (.turn ⟨.assistant, ps⟩ (stopReason fr) (usage r))

/-! ## Stream -/

structure Call where
  id : String
  name : String
  args : String

structure Acc where
  content : String
  thinking : String
  reasoningContent : String
  reasoning : String
  details : List Json
  encrypted : String
  refusal : String
  calls : List Call
  finish : Option String
  usage : Option Json
  done : Bool

def addStr (acc : String) (v : Option String) : String := acc ++ v.getD ""

/-- A tool call delta at its index: the next index starts a call; id and name are set when given,
argument fragments appended. -/
def addCall (calls : List Call) (d : Json) : Option (List Call) := do
  let i ← d.getNat "index"
  let fn := (d.field? "function").getD (objOf [])
  let upd := fun (c : Call) => some { id := (d.getStr "id").getD c.id, name := (fn.getStr "name").getD c.name,
                                      args := addStr c.args (fn.getStr "arguments") }
  if i < calls.length then Anthropic.updateAt upd calls i
  else if i = calls.length then (upd ⟨"", "", ""⟩).map (calls ++ [·])
  else none

/-- One chunk: `[DONE]` ends the stream; an error is an error of the same model; else the first
choice's delta is added (content as text or as Mistral chunks, the dialect's reasoning fields,
tool call fragments) and its finish_reason and the usage kept. -/
def step (m : Module) (a : Acc) (e : Json) : Except Fail Acc :=
  if e = .str "[DONE]" then .ok { a with done := true } else
  if (e.getObj "error").isSome then .error (Fail.inBand classify e) else
  let a := { a with usage := (e.getObj "usage").map Json.obj |>.or a.usage }
  match (e.getArr "choices").bind List.head? with
  | none => .ok a
  | some ch =>
    let a := { a with finish := (ch.getStr "finish_reason").or a.finish }
    match ch.field? "delta" with
    | none => .ok a
    | some d =>
      let (th, tx) := match d.getArr "content" with
        | some cs => chunks cs
        | none => ("", (d.getStr "content").getD "")
      match ((d.getArr "tool_calls").getD []).foldlM addCall a.calls with
      | none => .error (.malformed "a tool call delta")
      | some calls =>
        .ok { a with content := a.content ++ tx, thinking := a.thinking ++ th,
                     reasoningContent := addStr a.reasoningContent (d.getStr "reasoning_content"),
                     reasoning := addStr a.reasoning (d.getStr "reasoning"),
                     details := a.details ++ (d.getArr "reasoning_details").getD [],
                     encrypted := addStr a.encrypted (d.getStr "encrypted_content"),
                     refusal := addStr a.refusal (d.getStr "refusal"), calls }

def nonemptyStr (k v : String) : List (String × Json) := if v = "" then [] else [(k, .str v)]

/-- The completion a stream adds up to; one that ends before `[DONE]` is interrupted. -/
def assemble (m : Module) (events : List Json) : Except Fail Json := do
  let a ← events.foldlM (step m) ⟨"", "", "", "", [], "", "", [], none, none, false⟩
  if !a.done then .error .interrupted else
  let content : Json := if a.thinking = "" then .str a.content
    else arrOf [objOf [("type", .str "thinking"), ("thinking", arrOf [textChunk a.thinking])], textChunk a.content]
  let message := objOf ([("role", .str "assistant"), ("content", content)]
    ++ nonemptyStr "reasoning_content" a.reasoningContent ++ nonemptyStr "reasoning" a.reasoning
    ++ (if a.details.isEmpty then [] else [("reasoning_details", arrOf a.details)])
    ++ nonemptyStr "encrypted_content" a.encrypted ++ nonemptyStr "refusal" a.refusal
    ++ (if a.calls.isEmpty then [] else [("tool_calls", arrOf (a.calls.map fun c =>
          objOf [("id", .str c.id), ("type", .str "function"),
                 ("function", objOf [("name", .str c.name), ("arguments", .str c.args)])]))]))
  pure (objOf ([("choices", arrOf [objOf [("message", message), ("finish_reason", (a.finish.map Json.str).getD .null)]])]
    ++ (match a.usage with | some u => [("usage", u)] | none => [])))

/-- Mistral tool call ids: 9 characters `[a-zA-Z0-9]`; any non-empty id elsewhere. -/
def mistralIdOk (id : String) : Bool := id.length = 9 && id.toList.all Char.isAlphanum

def wire : Wire :=
  { encode, decode, events := fun _ => sseJson, assemble, classify, idOk := fun i => !i.isEmpty }

def mistralWire : Wire := { wire with idOk := mistralIdOk }

end Spec.Chat
