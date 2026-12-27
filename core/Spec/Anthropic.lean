import Spec.Wire
/-
Anthropic Messages, and its hosting envelopes and the Anthropic-compatible endpoints of other
vendors, which are profiles of this module (`AnthropicHost`): the same body, their own path,
headers and framing, and their own issuer.

Sources (the provider specification; trusted to be what the provider does, docs/DESIGN.md):
  https://platform.claude.com/docs/en/build-with-claude/extended-thinking   (thinking blocks)
  https://platform.claude.com/docs/en/build-with-claude/preserved-thinking.md
  https://platform.claude.com/docs/en/build-with-claude/preserved-thinking/prefix-checks.md
  https://platform.claude.com/docs/en/build-with-claude/mid-conversation-system-messages.md
  https://platform.claude.com/docs/en/build-with-claude/prompt-caching.md
  https://platform.claude.com/docs/en/build-with-claude/streaming.md
  https://platform.claude.com/docs/en/api/errors.md
  https://platform.claude.com/docs/en/build-with-claude/claude-models-on-google-cloud/google-managed.md
  https://platform.claude.com/docs/en/build-with-claude/claude-on-amazon-bedrock-legacy.md
  https://platform.claude.com/docs/en/build-with-claude/claude-in-amazon-bedrock.md
  https://platform.claude.com/docs/en/build-with-claude/claude-in-microsoft-foundry.md
  https://api-docs.deepseek.com/guides/anthropic_api.md   (DeepSeek: forced tool choice + thinking → 400)
  https://platform.kimi.ai/docs/api/messages.md
-/
namespace Spec.Anthropic
open Json

/-- A content block. `raw` is a block kept verbatim: a server tool block (server_tool_use,
web_search_tool_result, ...) or a block of a type this module does not read. -/
inductive Block where
  | text (s : String)
  | image (img : Media)
  | document (doc : Media) (title : Option String)
  | toolUse (id name : String) (input : Json.Members)
  | toolResult (toolUseId : String) (content : List ResultItem) (isError : Bool)
  | thinking (thinking signature : String)
  | redacted (data : String)
  | raw (block : Json)
  deriving DecidableEq

/-- A message: its role (`system` is a mid-conversation system message) and its blocks, each with
whether it carries `cache_control`. -/
structure Message where
  role : Role
  content : List (Block × Bool)
  deriving DecidableEq

/-- A request. `system` is the top system prompt as text blocks with their cache flags. Thinking
is off for effort `none`, else adaptive with `output_config.effort` the profile's name for it;
neither is sent when that name is empty.
`parallel = false` is `disable_parallel_tool_use`. -/
structure Request where
  model : String
  tools : List Tool
  system : List (String × Bool)
  messages : List Message
  toolChoice : ToolChoice
  maxTokens : Nat
  parallel : Bool
  effort : Effort
  level : String
  stream : Bool
  /-- `temperature`, `top_p`, `stop_sequences` and `metadata` as given (`sampling`). -/
  sampling : List (String × Json)
  deriving DecidableEq

/-! ## A valid request -/

/-- Which blocks a message of each role may hold: tool_result, image and document only in a user
message; tool_use, thinking, redacted_thinking and verbatim blocks only in an assistant message; a
system message only text. -/
def allowedIn : Role → Block → Bool
  | .user, .text _ | .user, .image _ | .user, .document .. | .user, .toolResult .. => true
  | .assistant, .text _ | .assistant, .toolUse .. | .assistant, .thinking ..
  | .assistant, .redacted _ => true
  | .assistant, .raw j => ((j.members?.map (·.toList)).getD []).lookup "type" != some (.str "tool_result")
  | .system _, .text _ => true
  | _, _ => false

/-- Every mid-conversation system message directly follows a user message (one holding
tool_result counts). So it is never first and never between a tool_use and its tool_result. -/
def systemPlaced : Option Role → List Message → Bool
  | _, [] => true
  | prev, m :: ms => (!m.role.isSystem || prev == some .user) && systemPlaced (some m.role) ms

/-- A valid request: at least one message, none empty, every block where its role allows it,
system messages placed legally, at most 4 cache breakpoints. Breakpoints are counted as every
member named `cache_control` anywhere in the body (`Request.json` below), so a tool's schema or a
tool call's input holding such a key counts too: the count errs on the side of rejecting. -/
def Valid (r : Request) (body : Json) : Bool :=
  !r.messages.isEmpty
    && r.messages.all (fun m => !m.content.isEmpty && m.content.all (fun b => allowedIn m.role b.1))
    && systemPlaced none r.messages
    && decide (Json.countKey "cache_control" body ≤ 4)

/-! ## The wire form -/

def source : Media → Json
  | .url _ u => objOf [("type", .str "url"), ("url", .str u)]
  | .inline m d => objOf [("type", .str "base64"), ("media_type", .str m), ("data", .str d)]

def imageMembers (i : Media) : List (String × Json) := [("type", .str "image"), ("source", source i)]

/-- A tool result item; a JSON item is a text block holding its compact text. -/
def itemJson : ResultItem → Json
  | .text s => objOf [("type", .str "text"), ("text", .str s)]
  | .image i => objOf (imageMembers i)
  | .json v => objOf [("type", .str "text"), ("text", .str v.compact)]

def Block.members : Block → List (String × Json)
  | .text s => [("type", .str "text"), ("text", .str s)]
  | .image i => imageMembers i
  | .document d t => [("type", .str "document"), ("source", source d)]
      ++ (match t with | some n => [("title", .str n)] | none => [])
  | .toolUse id n a => [("type", .str "tool_use"), ("id", .str id), ("name", .str n), ("input", .obj a)]
  | .toolResult id cs e => [("type", .str "tool_result"), ("tool_use_id", .str id),
      ("content", arrOf (cs.map itemJson)), ("is_error", .bool e)]
  | .thinking t g => [("type", .str "thinking"), ("thinking", .str t), ("signature", .str g)]
  | .redacted d => [("type", .str "redacted_thinking"), ("data", .str d)]
  | .raw j => (j.members?.map Json.Members.toList).getD []

def blockJson (b : Block) (cache : Bool) : Json :=
  objOf (b.members ++ if cache then [("cache_control", objOf [("type", .str "ephemeral")])] else [])

def roleName : Role → String
  | .user => "user"
  | .assistant => "assistant"
  | .system _ => "system"

/-- A message; a system message with a clear point has `clear_at` after its content, as the own
client sends it. -/
def messageJson (m : Message) : Json :=
  objOf ([("role", .str (roleName m.role)), ("content", arrOf (m.content.map fun (b, k) => blockJson b k))]
    ++ match m.role with
      | .system (some .nextUserMessage) => [("clear_at", .str "next_user_message")]
      | _ => [])

def toolJson (t : Tool) : Json :=
  objOf ([("name", .str t.name), ("description", .str t.description), ("input_schema", t.inputSchema)]
    ++ strictMember t.strict)

/-- The tool choice; with `parallel = false`, `"disable_parallel_tool_use": true` as its last
member, except on choice none, which calls no tool and has no such member. -/
def choiceJson (parallel : Bool) : ToolChoice → Json
  | .none => objOf [("type", .str "none")]
  | ch => objOf ((match ch with
      | .named n => [("type", .str "tool"), ("name", .str n)]
      | .required => [("type", .str "any")]
      | _ => [("type", .str "auto")])
    ++ if parallel then [] else [("disable_parallel_tool_use", .bool true)])

/-- The members of the body. Members in cache prefix order first (tools, system, messages), then
the settings. -/
def Request.members (r : Request) : List (String × Json) :=
  [("model", .str r.model)]
    ++ (if r.tools.isEmpty then [] else [("tools", arrOf (r.tools.map toolJson))])
    ++ (if r.system.isEmpty then [] else
          [("system", arrOf (r.system.map fun (s, k) => blockJson (.text s) k))])
    ++ [("messages", arrOf (r.messages.map messageJson))]
    ++ (if r.tools.isEmpty then [] else [("tool_choice", choiceJson r.parallel r.toolChoice)])
    ++ [("max_tokens", nat r.maxTokens)]
    ++ (if r.level = "" then [] else if r.effort = .none then [("thinking", objOf [("type", .str "disabled")])]
        else [("thinking", objOf [("type", .str "adaptive")]),
              ("output_config", objOf [("effort", .str r.level)])])
    ++ [("stream", .bool r.stream)]
    ++ r.sampling

def Request.json (r : Request) : Json := objOf r.members

/-- The betas a request needs: `clear_at` on a system message. -/
def betas (r : Request) : List String :=
  if r.messages.any (·.role == .system (some .nextUserMessage))
  then ["mid-conversation-system-clear-at-2026-08-21"] else []

/-- The request in its hosting envelope. The Claude API, bedrock-mantle, Foundry and the
compatible endpoints: `/v1/messages` under the profile's base URL, `anthropic-version` and
`anthropic-beta` headers, the body unchanged. Vertex rawPredict: the model in the path and not in
the body, `anthropic_version: vertex-2023-10-16` first in the body. Bedrock InvokeModel: the model
in the path, the stream chosen by the path, `anthropic_version: bedrock-2023-05-31` first in the
body, the betas as the body array `anthropic_beta`. -/
def envelope (h : AnthropicHost) (r : Request) : NativeRequest :=
  let bs := betas r
  let betaHeader := if bs.isEmpty then [] else [("anthropic-beta", ",".intercalate bs)]
  match h with
  | .vertex =>
    ⟨"/models/" ++ r.model ++ (if r.stream then ":streamRawPredict" else ":rawPredict"), betaHeader,
     objOf (("anthropic_version", .str "vertex-2023-10-16") :: r.members.filter (·.1 ≠ "model"))⟩
  | .bedrockInvoke =>
    ⟨"/model/" ++ r.model ++ (if r.stream then "/invoke-with-response-stream" else "/invoke"), [],
     objOf (("anthropic_version", .str "bedrock-2023-05-31")
       :: r.members.filter (fun m => m.1 ≠ "model" && m.1 ≠ "stream")
       ++ (if bs.isEmpty then [] else [("anthropic_beta", arrOf (bs.map Json.str))]))⟩
  | _ => ⟨"/v1/messages", [("anthropic-version", "2023-06-01")] ++ betaHeader, r.json⟩

/-! ## Encode -/

/-- A sealed payload that is a whole block (a server tool block, a block kept verbatim): a JSON
object with a `type`. Any other payload is a signature or redacted data. -/
def rawBlock (g : String) : Option Json :=
  (readJson g).bind fun j => if (j.getStr "type").isSome then some j else none

/-- The block an artifact's payload stands for: redacted thinking, its data marked by a leading
`r` (so data that happens to be JSON is still redacted thinking), or a verbatim block. -/
def redactedOrRaw (g : String) : Block :=
  match g.toList with
  | 'r' :: d => .redacted (strOf d)
  | _ => (rawBlock g).elim (.redacted g) .raw

/-- The media types a document block takes. -/
def documentTypes : List String := ["application/pdf", "text/plain"]

/-- Part `j` of prepared turn `k` as a block, given the payload of its seal if it may be sent
here. A thinking block is replayed only from its own seal: its text and signature as they came;
reasoning with no such seal never reaches here (`prepare` drops it: on this module foreign
reasoning is never text). A server tool block goes back verbatim from its seal. An attachment in a
non-user turn, or a document of a type Anthropic does not take, is an unsupported feature. -/
def block (role : Role) (own : Option String) (k j : Nat) (x : Part) : Except Reject (Option Block) :=
  match x.common, own with
  | .text s, _ => pure (some (.text s))
  | .image i, _ =>
    if role == .user then pure (some (.image i)) else unsupported "an image outside a user turn" (some (.part k j))
  | .file d t, _ =>
    if role != .user then unsupported "a file outside a user turn" (some (.part k j))
    else if documentTypes.contains d.mediaType then pure (some (.document d t))
    else unsupported ("a file of type " ++ d.mediaType) (some (.part k j))
  | .toolCall id n a, some g => pure (some ((rawBlock g).elim (.toolUse id n a) .raw))
  | .toolCall id n a, none =>
    if role == .assistant then pure (some (.toolUse id n a))
    else invalid "a tool call outside an assistant turn" (some (.part k j))
  | .toolResult id cs e, some g => pure (some ((rawBlock g).elim (.toolResult id cs e) .raw))
  | .toolResult id cs e, none => pure (some (.toolResult id cs e))
  | .reasoning s, some g => pure (some (.thinking s g))
  | .reasoning _, none => pure none
  | .artifact, some d => pure (some (redactedOrRaw d))
  | .artifact, none => pure none

/-- The blocks the API takes of a message: it refuses an empty text, and a message whose blocks are all
blank texts. -/
def said (bs : List (Block × Bool)) : List (Block × Bool) :=
  if bs.all (fun b => match b.1 with | .text s => blank s | _ => false) then []
  else bs.filter (fun b => match b.1 with | .text s => s != "" | _ => true)

def isToolUse : Block → Bool
  | .toolUse .. => true
  | _ => false

def isThinking : Block → Bool
  | .thinking .. => true
  | _ => false

/-- With thinking on, DeepSeek's endpoint refuses a tool call of the open turn whose message has no
thinking block, and takes an empty one: there a message with a tool call and no thinking of its own
begins with an empty thinking block. Whatever the effort, so that changing it keeps the prefix. -/
def withThinking (m : Module) (bs : List (Block × Bool)) : List (Block × Bool) :=
  if m == .anthropic .deepseek && bs.any (isToolUse ·.1) && !bs.any (isThinking ·.1) then
    (.thinking "" "", false) :: bs
  else bs

/-- Prepared turn `k` as a message: one block per part sent, in order, nothing merged, without the
texts that say nothing (`said`), with the thinking block DeepSeek asks for (`withThinking`). -/
def message (x : Ctx) (k : Nat) (t : Turn) : Except Reject Message := do
  let content ← (indexed t.parts).mapM fun (j, part) =>
    (block t.role (own part) k j part).map fun b => b.map (·, part.cacheBreakpoint)
  pure ⟨t.role, withThinking x.p.module (said (content.filterMap id))⟩

/-- Only unbounded instructions can move past a user. An assistant or a `clear_at`
message ends the run. Adjacent unbounded instructions share one system message,
retaining every block, its position within the role and its cache flag. -/
def movable (m : Message) : Bool := m.role == .system none
/-- Reserve the user immediately before a clearing instruction as its anchor. -/
def passUser (m : Message) (tail : List Message) : Bool :=
  m.role == .user && !(tail.head?.any (·.role == .system (some .nextUserMessage)))

def joinSystem (m : Message) : List Message → List Message
  | [] => [m]
  | n :: ns => if movable m && movable n then
      ⟨.system none, m.content ++ n.content⟩ :: ns else m :: n :: ns

def place (ms : List Message) : List Message :=
  (slide movable passUser [] ms).foldr joinSystem []

/-- Never split a result group to accommodate a fixed clearing instruction. -/
def resultsTogether : Bool → List Message → Bool
  | _, [] => true
  | afterSystem, m :: ms =>
    !(afterSystem && m.content.any (fun b => match b.1 with
      | .toolResult .. => true | _ => false)) && resultsTogether m.role.isSystem ms

/-- The direct Messages endpoint alone supports automatic caching. Called after Valid;
the conservative recursive count includes explicit marks even in verbatim blocks.
A single new member on an unmarked body cannot exhaust the four-breakpoint budget. -/
def autoCache (mod : Module) (req : NativeRequest) : NativeRequest :=
  if mod = .anthropic .anthropic ∧ Json.countKey "cache_control" req.body = 0 then
    match req.body with
    | .obj ms => { req with body := .obj (.cons "cache_control"
        (objOf [("type", .str "ephemeral")]) ms) }
    | _ => req
  else req

/-- Whether the tool choice forces a call. -/
def forced : ToolChoice → Bool
  | .required | .named _ => true
  | _ => false

/-- The host an Anthropic module names; `.anthropic` for any other module. -/
def host : Module → AnthropicHost
  | .anthropic h => h
  | _ => .anthropic

/-- `temperature`, `top_p`, `stop` as `stop_sequences`, and on Anthropic's own API the end user as
`metadata.user_id`, in that order, each when given (Messages API:
https://docs.claude.com/en/api/messages; elsewhere the end user is not sent). -/
def sampling (h : AnthropicHost) (s : Settings) : List (String × Json) :=
  (match s.temperature with | some d => [("temperature", dec d)] | none => [])
  ++ (match s.topP with | some d => [("top_p", dec d)] | none => [])
  ++ (if s.stopSequences.isEmpty then [] else [("stop_sequences", arrOf (s.stopSequences.map Json.str))])
  ++ (match h, s.endUser with
      | .anthropic, some u => [("metadata", objOf [("user_id", .str u)])]
      | _, _ => [])

/-- With thinking on, the API takes a temperature of 1 only and a top_p of at least 0.95
(https://docs.claude.com/en/docs/build-with-claude/extended-thinking): the member that breaks this. -/
def thinkingBreaks (s : Settings) : Option String :=
  if s.effort = .none then none
  else if s.temperature.any (fun d => d.mantissa != ((10 ^ d.exponent : Nat) : Int)) then some "temperature"
  else if s.topP.any (fun d => d.mantissa * 100 < ((95 * 10 ^ d.exponent : Nat) : Int)) then some "top_p"
  else none

/-- The request. max_tokens is required: the client's limit, else the model's configured one, else
the request is refused. The top system prompt must be text, and its blank texts are left out; DeepSeek's endpoint refuses a forced tool
choice with thinking on. -/
def encode (x : Ctx) : Except Reject NativeRequest :=
  match x.s.maxOutputTokens.or x.p.maxOutput with
  | none => invalid "an output limit (max_tokens) is required" (some (.setting "max_tokens"))
  | some maxTokens => do
    let system ← (indexed x.system).mapM fun (j, part) =>
      match part.common with
      | .text t => pure (t, part.cacheBreakpoint)
      | _ => unsupported "a top system prompt that is not text" (some (.system j))
    if x.p.module == .anthropic .deepseek && x.s.effort != .none && forced x.s.toolChoice && !x.tools.isEmpty then
      unsupported "a forced tool choice with thinking on" (some (.setting "tool_choice"))
    match thinkingBreaks x.s with
    | some k => refuse k
    | none => pure ()
    let messages ← x.turns.mapM fun (k, t) => message x k t
    let placed := place (messages.filter (!·.content.isEmpty))
    if !systemPlaced none placed || !resultsTogether false placed then
      unsupported "a system message without a user anchor preserving clear_at" none
    let r : Request := ⟨x.p.model, x.tools, system.filter (!blank ·.1), placed,
      x.s.toolChoice, maxTokens, x.s.parallelToolCalls, x.s.effort, x.level, x.s.stream,
      sampling (host x.p.module) x.s⟩
    if Valid r r.json then pure (autoCache x.p.module (envelope (host x.p.module) r))
    else invalid "the Messages request rules (no message, a block its role does not allow, or more than 4 cache breakpoints)" none

/-! ## Decode -/

/-- The visible result of a server tool result block's content: its text items, a search result
as its title and URL; a content that is an object as JSON. -/
def visible (content : Json) : List ResultItem :=
  match content with
  | .str s => [.text s]
  | .arr is => is.toList.filterMap fun i =>
      match i.getStr "text", i.getStr "url" with
      | some t, _ => some (.text t)
      | none, some u => some (.text (((i.getStr "title").map (· ++ " ")).getD "" ++ u))
      | none, none => none
  | .obj ms => [.json (.obj ms)]
  | _ => []

/-- The common layer of a verbatim block: a server_tool_use is a tool call; a `*_tool_result`
block a tool result of its visible content; anything else an artifact. -/
def rawCommon (j : Json) : Common :=
  match j.getStr "type" with
  | some "server_tool_use" =>
    match j.getStr "id", j.getStr "name", j.getObj "input" with
    | some i, some n, some a => .toolCall i n a
    | _, _, _ => .artifact
  | some ty =>
    if "_tool_result".toList.isSuffixOf ty.toList then
      match j.getStr "tool_use_id" with
      | some i => .toolResult i (visible ((j.field? "content").getD .null)) false
      | none => .artifact
    else .artifact
  | none => .artifact

/-- A block of a response (or of `content_block_start` in a stream): text, thinking,
redacted_thinking, tool_use (an empty id is malformed: Anthropic ids are nonempty); any other
block with a type is kept verbatim. Fields not read here
(citations, ids of the message) are the provider's envelope. -/
def responseBlock (j : Json) : Option Block :=
  match j.getStr "type" with
  | some "text" => (j.getStr "text").map .text
  | some "thinking" => do pure (.thinking (← j.getStr "thinking") (← j.getStr "signature"))
  | some "redacted_thinking" => (j.getStr "data").map .redacted
  | some "tool_use" => do
    let id ← j.getStr "id"
    if id = "" then none else pure (.toolUse id (← j.getStr "name") (← j.getObj "input"))
  | some _ => some (.raw j)
  | none => none

/-- A block as a neutral part. Thinking and redacted thinking are sealed with the issuer's tag:
the signature, `r` and the redacted data; a verbatim block is sealed with its whole compact text. -/
def part (tag : Tag) : Block → Part
  | .thinking t g => ⟨.reasoning t, some ⟨tag, g⟩, false⟩
  | .redacted d => ⟨.artifact, some ⟨tag, "r" ++ d⟩, false⟩
  | .raw j => ⟨rawCommon j, some ⟨tag, j.compact⟩, false⟩
  | .text s => ⟨.text s, none, false⟩
  | .image i => ⟨.image i, none, false⟩
  | .document d t => ⟨.file d t, none, false⟩
  | .toolUse id n a => ⟨.toolCall id n a, none, false⟩
  | .toolResult id cs e => ⟨.toolResult id cs e, none, false⟩

def stopReason : String → StopReason
  | "end_turn" => .endTurn
  | "max_tokens" => .maxTokens
  | "tool_use" => .toolUse
  | "stop_sequence" => .stopSequence
  | _ => .other

def classify : NativeError → ErrorClass := classifyWith (anthropicTable ++ awsTable ++ googleTable)

def usage (r : Json) : Usage :=
  match r.field? "usage" with
  | some u => ⟨u.getNat "input_tokens", u.getNat "output_tokens", u.getNat "cache_read_input_tokens", none⟩
  | none => Usage.none

/-- A response body: an error; or stop_reason "refusal", a refusal of class policy with
stop_details.category as its code, whatever the content holds (none of it is kept); or `content`
and `stop_reason`, the turn. Anything else is malformed. -/
def decode (m : Module) (r : Json) : Except Fail Reply :=
  if r.getStr "type" = some "error" then .error (Fail.inBand classify r) else
  if r.getStr "stop_reason" = some "refusal" then
    .ok (.refused .policy ((r.path ["stop_details", "category"]).bind str?)) else
  match (do pure ((← (← r.getArr "content").mapM responseBlock), (← r.getStr "stop_reason"))) with
  | some (blocks, sr) =>
    .ok (.turn ⟨.assistant, blocks.map (part (sealTag m))⟩ (stopReason sr) (usage r))
  | none => .error (.malformed "a message without content and stop_reason")

/-! ## Stream -/

/-- A stream so far: the blocks started, each with the input_json fragments of a tool_use (or of
a server_tool_use); the stop reason and details; the usage reported; whether message_stop came. -/
structure Acc where
  blocks : List (Block × String)
  stop : Option String
  details : Option Json
  usage : Json
  stopped : Bool

def updateAt {α : Type} (f : α → Option α) : List α → Nat → Option (List α)
  | [], _ => none
  | a :: t, 0 => (f a).map (· :: t)
  | a :: t, n + 1 => (updateAt f t n).map (a :: ·)

/-- A content_block_delta applied to its block: text_delta and thinking_delta append,
signature_delta sets the signature, input_json_delta adds a fragment (to a tool_use or a verbatim
block). A delta of a known type on a block of another type is malformed; a delta of an unknown type
changes nothing. -/
def delta (d : Json) : Block × String → Option (Block × String)
  | (.text s, x) => match d.getStr "type" with
    | some "text_delta" => (d.getStr "text").map fun t => (.text (s ++ t), x)
    | some "thinking_delta" | some "signature_delta" | some "input_json_delta" => none
    | _ => some (.text s, x)
  | (.thinking t g, x) => match d.getStr "type" with
    | some "thinking_delta" => (d.getStr "thinking").map fun u => (.thinking (t ++ u) g, x)
    | some "signature_delta" => (d.getStr "signature").map fun g' => (.thinking t g', x)
    | some "text_delta" | some "input_json_delta" => none
    | _ => some (.thinking t g, x)
  | (.toolUse i n a, x) => match d.getStr "type" with
    | some "input_json_delta" => (d.getStr "partial_json").map fun f => (.toolUse i n a, x ++ f)
    | some "text_delta" | some "thinking_delta" | some "signature_delta" => none
    | _ => some (.toolUse i n a, x)
  | (.raw j, x) => match d.getStr "type" with
    | some "input_json_delta" => (d.getStr "partial_json").map fun f => (.raw j, x ++ f)
    | some "text_delta" | some "thinking_delta" | some "signature_delta" => none
    | _ => some (.raw j, x)
  | (b, x) => match d.getStr "type" with
    | some "text_delta" | some "thinking_delta" | some "signature_delta" | some "input_json_delta" => none
    | _ => some (b, x)

/-- The usage members of `u` added to those before, a later value replacing an earlier one. -/
def addUsage (acc : Json) (u : Option Json) : Json :=
  match u.bind members? with
  | some ms => ms.toList.foldl (fun a (k, v) => setMember k v a) acc
  | none => acc

/-- One event (its data, by its `type`): error ends the stream as that error (an error of the same
model, not a truncated reply); message_start gives usage; content_block_start appends a block at the
next index; content_block_delta changes a started block; message_delta may give the stop reason,
its details and usage; message_stop ends the message; anything else (content_block_stop, ping,
unknown) changes nothing. -/
def step (m : Module) (a : Acc) (e : Json) : Except Fail Acc :=
  match e.getStr "type" with
  | some "error" => .error (Fail.inBand classify e)
  | some "message_start" => .ok { a with usage := addUsage a.usage (e.path ["message", "usage"]) }
  | some "content_block_start" =>
    match e.getNat "index", (e.field? "content_block").bind responseBlock with
    | some i, some b =>
      if i = a.blocks.length then .ok { a with blocks := a.blocks ++ [(b, "")] }
      else .error (.malformed "a content block out of order")
    | _, _ => .error (.malformed "content_block_start")
  | some "content_block_delta" =>
    match e.getNat "index", e.field? "delta" with
    | some i, some d =>
      match updateAt (delta d) a.blocks i with
      | some bs => .ok { a with blocks := bs }
      | none => .error (.malformed "content_block_delta")
    | _, _ => .error (.malformed "content_block_delta")
  | some "message_delta" =>
    let a := { a with usage := addUsage a.usage (e.field? "usage") }
    match (e.field? "delta").bind (·.getStr "stop_reason") with
    | some r => .ok { a with stop := some r, details := (e.path ["delta", "stop_details"]).or a.details }
    | none => .ok a
  | some "message_stop" => .ok { a with stopped := true }
  | _ => .ok a

/-- A finished block: a tool_use (or server_tool_use) that received fragments has them as its input
(`argsObject`). -/
def finish : Block × String → Block
  | (.toolUse i n a, x) => .toolUse i n (if x = "" then a else argsObject x)
  | (.raw j, x) => if x = "" then .raw j else .raw (setMember "input" (.obj (argsObject x)) j)
  | (b, _) => b

/-- The response a stream adds up to: its blocks, stop reason and usage. A stream that ends
before message_stop is interrupted. A stream that stops with reason refusal adds up to a refusal
with no content, whatever it streamed before. -/
def assemble (m : Module) (events : List Json) : Except Fail Json := do
  let a ← events.foldlM (step m) ⟨[], none, none, objOf [], false⟩
  if !a.stopped then .error .interrupted else
  if a.stop = some "refusal" then
    pure (objOf ([("content", arrOf []), ("stop_reason", .str "refusal")]
      ++ (match a.details with | some d => [("stop_details", d)] | none => [])))
  else
  pure (objOf [("content", arrOf ((a.blocks.map finish).map (blockJson · false))),
    ("stop_reason", (a.stop.map Json.str).getD .null), ("usage", a.usage)])

/-- The events: SSE data; on Bedrock InvokeModel, AWS event-stream frames each carrying one event
as base64 in `bytes`, an exception frame being that error. -/
def events (m : Module) (s : StreamInput) : Except Fail (List Json) :=
  match m, s with
  | .anthropic .bedrockInvoke, .events fs => fs.mapM fun f =>
    match frameError f with
    | some e => .error (.native (classify e) e)
    | none =>
      match ((f.payload.getStr "bytes").bind base64Text).bind readJson with
      | some j => .ok j
      | none => .error (.malformed "an event-stream frame without a base64 JSON event")
  | .anthropic .bedrockInvoke, .text _ => .error (.malformed "a text stream where an AWS event-stream was expected")
  | _, s => sseJson s

/-- Tool-use ids: `^[a-zA-Z0-9_-]+$`. -/
def idOk (id : String) : Bool :=
  !id.isEmpty && id.toList.all fun ch => ch.isAlphanum || ch == '_' || ch == '-'

def wire : Wire := { encode, decode, events, assemble, classify, idOk }

end Spec.Anthropic
