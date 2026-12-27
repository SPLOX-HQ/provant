import Spec.Gateway
import Spec.Lenient
/-
The client-facing format, compatible with chat.completions, so ordinary OpenAI SDKs work.
A client request is read into a neutral conversation and settings; a neutral reply, refusal or
error is rendered as the client's HTTP reply or SSE stream. Sealed parts and reasoning travel in one
extra member of the assistant message, `"provant"`, which is enough to rebuild the neutral turn
exactly. Without it, the two plain reasoning fields carry text, never an issuer's seal.

Shapes (trusted to be what the SDKs send and read):
  https://developers.openai.com/api/reference/resources/chat/subresources/completions/methods/create.md
  https://github.com/openai/openai-python/blob/main/src/openai/types/chat/chat_completion_message.py
-/
namespace Spec.Client
open Json

/-! ## Seals and parts inside `"provant"` -/

def anthropicHosts : List AnthropicHost :=
  [.anthropic, .vertex, .bedrockInvoke, .bedrockMantle, .foundry, .deepseek, .kimi, .doubao, .zai,
   .minimax, .perplexity]

def carriers : List ReasoningCarrier :=
  [.reasoningContent, .reasoning, .reasoningDetails, .think, .encryptedOnMessage, .none]

/-- Every module, so a module is read back by its name. -/
def modules : List Module :=
  anthropicHosts.map .anthropic ++ [.gemini .aiStudio, .gemini .vertex, .geminiInteractions,
    .responses .openai, .responses .azure, .responses .xai, .bedrockConverse]
  ++ carriers.flatMap (fun c => [.chat c .always, .chat c .inToolLoops, .chat c .never])
  ++ [.cohere, .mistral, .ollama]

def optStr : Option String → Json
  | some s => .str s
  | none => .null

/-- A seal as the client carries it: its tag and its payload, opaque to the client (the glue may
encrypt it with the gateway key; docs/SPEC.md, "Trusted"). -/
def sealJson (s : Sealed) : Json :=
  objOf [("module", .str s.tag.module.name), ("issuer", .str s.tag.issuer),
         ("account", .str s.tag.account), ("model", .str s.tag.model),
         ("model_family", .str s.tag.modelFamily), ("end_user", optStr s.tag.endUser),
         ("prefix_hash", .str s.tag.prefixHash), ("payload", .str s.payload)]

def readOptStr : Option Json → Option (Option String)
  | some .null => some none
  | some (.str s) => some (some s)
  | _ => none

def readSeal (j : Json) : Option Sealed := do
  let m ← modules.find? fun m => some m.name == j.getStr "module"
  pure ⟨⟨m, ← j.getStr "issuer", ← j.getStr "account", ← j.getStr "model",
          ← j.getStr "model_family", ← readOptStr (j.field? "end_user"), ← j.getStr "prefix_hash"⟩,
        ← j.getStr "payload"⟩

def mediaJson : Media → Json
  | .url m u => objOf [("media_type", .str m), ("url", .str u)]
  | .inline m d => objOf [("media_type", .str m), ("data", .str d)]

def readMedia (j : Json) : Option Media := do
  let m ← j.getStr "media_type"
  match j.getStr "url", j.getStr "data" with
  | some u, _ => some (.url m u)
  | none, some d => some (.inline m d)
  | none, none => none

def itemJson : ResultItem → Json
  | .text s => objOf [("type", .str "text"), ("text", .str s)]
  | .image m => objOf [("type", .str "image"), ("media", mediaJson m)]
  | .json v => objOf [("type", .str "json"), ("value", v)]

def readItem (j : Json) : Option ResultItem :=
  match j.getStr "type" with
  | some "text" => (j.getStr "text").map .text
  | some "image" => ((j.field? "media").bind readMedia).map .image
  | some "json" => (j.field? "value").map .json
  | _ => none

/-- A part of an assistant turn in `"provant"`, in turn order. A text is the next `length` characters
of `content`; a tool call the next element of `tool_calls` (its arguments here as JSON, there as
text, `argsText`); everything else is here in full. Its seal and cache breakpoint, when it has
them. -/
def partJson (x : Part) : Json :=
  objOf ((match x.common with
    | .text s => [("type", .str "text"), ("length", nat s.length)]
    | .toolCall _ _ a => [("type", .str "tool_call"), ("arguments", .obj a)]
    | .reasoning s => [("type", .str "reasoning"), ("text", .str s)]
    | .artifact => [("type", .str "artifact")]
    | .toolResult id items e =>
      [("type", .str "tool_result"), ("tool_call_id", .str id), ("content", arrOf (items.map itemJson)),
       ("is_error", .bool e)]
    | .image m => [("type", .str "image"), ("media", mediaJson m)]
    | .file m n => [("type", .str "file"), ("media", mediaJson m), ("name", optStr n)])
    ++ (match x.sealed with | some s => [("seal", sealJson s)] | none => [])
    ++ (if x.cacheBreakpoint then [("cache_breakpoint", .bool true)] else []))

/-- The arguments of a tool call as the text a client is shown: the object's compact text or, when the
model's text spelled none (`argsRead`), that text. -/
def argsText (a : Json.Members) : String :=
  match a with
  | .cons "INVALID_JSON" (.str s) .nil =>
    match (Stream.Lenient.readJson s).bind members? with
    | none => s
    | some _ => (Json.obj a).compact
  | _ => (Json.obj a).compact

/-- The tool calls of a turn as `tool_calls`, arguments as text (`argsText`). -/
def callJson (id n : String) (a : Json.Members) : List (String × Json) :=
  [("id", .str id), ("type", .str "function"),
   ("function", objOf [("name", .str n), ("arguments", .str (argsText a))])]

def calls (t : Turn) : List (String × String × Json.Members) :=
  t.parts.filterMap fun x => match x.common with
    | .toolCall id n a => some (id, n, a)
    | _ => none

/-- The visible text of a turn: its text parts joined. -/
def content (t : Turn) : String :=
  String.join (t.parts.filterMap fun x => match x.common with
    | .text s => some s
    | _ => none)

def _root_.Spec.RefusalReason.name : RefusalReason → String
  | .policy => "policy" | .recitation => "recitation" | .other => "other"

/-- The `"provant"` member of a refusal: our class, and the provider's code when it is shown. -/
def refusalJson (why : RefusalReason) (code : Option String) : Json :=
  objOf ([("refused", .str why.name)] ++ match code with | some c => [("code", .str c)] | none => [])

/-- The assistant message of a turn: content (null when empty and there are calls), tool_calls, and
`"provant"` with every part. -/
def message (t : Turn) : Json :=
  let cs := calls t
  objOf ([("role", .str "assistant"),
          ("content", if content t = "" && !cs.isEmpty then .null else .str (content t))]
    ++ (if cs.isEmpty then [] else [("tool_calls", arrOf (cs.map fun (i, n, a) => objOf (callJson i n a)))])
    ++ [("provant", objOf [("parts", arrOf (t.parts.map partJson))])])

/-! ## Reading a client request -/

/-- A member, a JSON null read as absent. -/
def get (j : Json) (k : String) : Option Json :=
  match j.field? k with
  | some .null => none
  | v => v

/-- `data:<type>;base64,<data>`. -/
def dataUrl (s : String) : Option Media := do
  let rest ← if "data:".toList.isPrefixOf s.toList then some (s.toList.drop 5) else none
  let (m, d) ← Chat.splitOn ";base64,".toList rest
  pure (.inline (strOf m) (strOf d))

/-- What the reading of a message may say: the error's rule and the field path. -/
abbrev R := Except (String × String)

def bad {α : Type} (rule path : String) : R α := .error (rule, path)

def at' (i : Nat) (k : String) : String := "messages[" ++ toString i ++ "]" ++ k

/-- A content part of a user message: text, image_url (a data URL is the image's bytes, any other
URL is kept as a URL, its media type `image_url.media_type` or empty), file (its `file_data` as a
data URL; a provider `file_id` is not accepted from a client). A `cache_control` member sets a
cache breakpoint. -/
def userPart (path : String) (j : Json) : R Part :=
  let cb := (get j "cache_control").isSome
  match j.getStr "type" with
  | some "text" =>
    match j.getStr "text" with
    | some s => pure ⟨.text s, none, cb⟩
    | none => bad "a text part without text" path
  | some "image_url" =>
    match (get j "image_url").bind (·.getStr "url") with
    | some u =>
      let m := (dataUrl u).getD (.url (((get j "image_url").bind (·.getStr "media_type")).getD "") u)
      pure ⟨.image m, none, cb⟩
    | none => bad "an image_url part without url" path
  | some "file" =>
    match ((get j "file").bind (·.getStr "file_data")).bind dataUrl with
    | some m => pure ⟨.file m ((get j "file").bind (·.getStr "filename")), none, cb⟩
    | none => bad "a file part without file_data as a data URL" path
  | _ => bad "a content part of unknown type" path

/-- A content: a string is one text part; an array, its parts. -/
def contentParts (path : String) (j : Option Json) : R (List Part) :=
  match j with
  | some (.str s) => pure [⟨.text s, none, false⟩]
  | some (.arr is) => (indexed is.toList).mapM fun (n, x) => userPart (path ++ "[" ++ toString n ++ "]") x
  | none => pure []
  | some _ => bad "a content that is neither a string nor an array" path

def onlyText (path : String) (ps : List Part) : R (List Part) :=
  if ps.all (·.common.isText) then pure ps else bad "a part that is not text" path

/-- The text of an assistant content: a string, null, or text parts joined. -/
def assistantText (path : String) (j : Option Json) : R String := do
  let ps ← contentParts path j
  let ps ← onlyText path ps
  pure (String.join (ps.filterMap fun x => match x.common with | .text s => some s | _ => none))

/-- A tool call of a client message: its id, its function's name and its arguments text. -/
def callParts (path : String) (j : Json) : R (String × String × String) :=
  let fn := (get j "function").getD .null
  match j.getStr "id", fn.getStr "name", fn.getStr "arguments" with
  | some id, some n, some a => pure (id, n, a)
  | _, _, _ => bad "a tool call without id, function.name or function.arguments" path

/-- A tool call's `function.arguments` text fits the arguments `m` of `"provant"`: it is the text a
client was shown for them (`argsText`), or, read as JSON with the reader a client uses
(`Stream.Lenient.readJson`: any whitespace), it is the same JSON value as the provant arguments (member
order irrelevant) or the value the shown text reads as; a text that does not read as JSON fits only as
text. -/
def argsFit (a : String) (m : Json.Members) : Bool :=
  a = argsText m ||
    match Stream.Lenient.readJson a with
    | some v => Json.same v (.obj m) || Stream.Lenient.readJson (argsText m) = some v
    | none => false

/-- An assistant turn's parts rebuilt from `"provant"`, the content text left and the tool calls
left; none when they do not fit together (a tool call's arguments must fit the arguments in
`"provant"`, `argsFit`). -/
def rebuild : List Json → List Char → List (String × String × String) → Option (List Part)
  | [], [], [] => some []
  | [], _, _ => none
  | e :: es, cs, tcs => do
    let sealed ← match e.field? "seal" with
      | none => some none
      | some j => (readSeal j).map some
    let cb := e.getBool "cache_breakpoint" = some true
    let mk := fun (c : Common) => (⟨c, sealed, cb⟩ : Part)
    match e.getStr "type" with
    | some "text" =>
      let n ← e.getNat "length"
      if n ≤ cs.length then (mk (.text (strOf (cs.take n))) :: ·) <$> rebuild es (cs.drop n) tcs
      else none
    | some "tool_call" =>
      match tcs, e.getObj "arguments" with
      | (id, n, a) :: rest, some m =>
        if argsFit a m then (mk (.toolCall id n m) :: ·) <$> rebuild es cs rest else none
      | _, _ => none
    | some "reasoning" => do (mk (.reasoning (← e.getStr "text")) :: ·) <$> rebuild es cs tcs
    | some "artifact" => (mk .artifact :: ·) <$> rebuild es cs tcs
    | some "tool_result" => do
      let items ← (← e.getArr "content").mapM readItem
      (mk (.toolResult (← e.getStr "tool_call_id") items (← e.getBool "is_error")) :: ·) <$> rebuild es cs tcs
    | some "image" => do (mk (.image (← (e.field? "media").bind readMedia)) :: ·) <$> rebuild es cs tcs
    | some "file" => do
      (mk (.file (← (e.field? "media").bind readMedia) (← readOptStr (e.field? "name"))) :: ·) <$> rebuild es cs tcs
    | _ => none

/-- The two deltas of `Stream` carry the same text. Clients may keep either or both.
Null and empty are absent. A disagreement is an error, not a choice between two histories. -/
def unsigned (i : Nat) (a b : Option Json) : R (List Part) :=
  let put := fun (s : String) => if s = "" then [] else [({ common := .reasoning s, sealed := none, cacheBreakpoint := false } : Part)]
  match a, b with
  | none, none => .ok []
  | some (.str r), none | none, some (.str r) => .ok (put r)
  | some (.str r), some (.str s) =>
    if r = "" then .ok (put s) else if s = "" ∨ s = r then .ok (put r)
    else bad "reasoning and reasoning_content disagree" (at' i ".reasoning")
  | none, _ | some (.str _), _ => bad "reasoning must be a string" (at' i ".reasoning")
  | _, _ => bad "reasoning_content must be a string" (at' i ".reasoning_content")

/-- `provant.parts` is authoritative when present. Without a block, the plaintext is an
unsigned reasoning part before the text and calls, subject to the target's foreign policy. -/
def assistantParts (i : Nat) (m : Json) : R (List Part) := do
  let text ← assistantText (at' i ".content") (get m "content")
  let tcs ← match get m "tool_calls" with
    | some (.arr is) => (indexed is.toList).mapM fun (n, x) => callParts (at' i (".tool_calls[" ++ toString n ++ "]")) x
    | none => pure []
    | some _ => bad "tool_calls that is not an array" (at' i ".tool_calls")
  match get m "provant" with
  | none =>
    let calls := tcs.map fun (id, name, a) => (⟨.toolCall id name (argsObject a), none, false⟩ : Part)
    let rs ← unsigned i (get m "reasoning_content") (get m "reasoning")
    pure (rs ++ (if text = "" then [] else [⟨.text text, none, false⟩]) ++ calls)
  | some x =>
    match rebuild ((x.getArr "parts").getD []) text.toList tcs with
    | some ps => pure ps
    | none => bad "a provant member that does not fit the message's content and tool_calls" (at' i ".provant")

/-- A tool message's result: a string that is a JSON object or array is a JSON item, any other
string a text item; an array, its text and image parts. -/
def toolItems (path : String) (j : Option Json) : R (List ResultItem) :=
  match j with
  | some (.str s) =>
    match readJson s with
    | some (.obj o) => pure [.json (.obj o)]
    | some (.arr a) => pure [.json (.arr a)]
    | _ => pure [.text s]
  | _ => do
    let ps ← contentParts path j
    ps.mapM fun x => match x.common with
      | .text s => pure (.text s)
      | .image m => pure (.image m)
      | _ => bad "a tool result part that is neither text nor an image" path

/-- One client message after the first as a turn (none when it holds nothing), with whether it
is a tool message: consecutive tool messages are one user turn. -/
def turnOf (i : Nat) (m : Json) : R (Option (Bool × Turn)) :=
  let some' := fun (b : Bool) (r : Role) (ps : List Part) =>
    if ps.isEmpty then none else some (b, (⟨r, ps⟩ : Turn))
  match m.getStr "role" with
  | some "user" => do
    let ps ← contentParts (at' i ".content") (get m "content")
    pure (some' false .user ps)
  | some "assistant" => do pure (some' false .assistant (← assistantParts i m))
  | some "tool" =>
    match m.getStr "tool_call_id" with
    | some id => do
      let items ← toolItems (at' i ".content") (get m "content")
      pure (some (true, ⟨.user, [⟨.toolResult id items false, none, false⟩]⟩))
    | none => bad "a tool message without tool_call_id" (at' i ".tool_call_id")
  | some "system" | some "developer" => do
    let ps ← onlyText (at' i ".content") (← contentParts (at' i ".content") (get m "content"))
    let clear := if ((get m "provant").bind (·.getStr "clear_at")) = some "next_user_message"
      then some ClearAt.nextUserMessage else none
    pure (some' false (.system clear) ps)
  | _ => bad "a message of unknown role" (at' i ".role")

/-- Consecutive tool messages as one user turn. -/
def groupTools (ts : List (Bool × Turn × Nat)) : List (Bool × Turn × Nat) :=
  ts.foldr (fun (b, t, i) acc =>
    match acc with
    | (true, u, _) :: rest => if b then (true, ⟨.user, t.parts ++ u.parts⟩, i) :: rest else (b, t, i) :: acc
    | _ => (b, t, i) :: acc) []

/-- A system or developer message. -/
def isSystem (m : Json) : Bool := m.getStr "role" = some "system" || m.getStr "role" = some "developer"

/-- The text of text parts, joined. -/
def partsText (ps : List Part) : String :=
  String.join (ps.filterMap fun x => match x.common with | .text s => some s | _ => none)

/-- The messages as the top system prompt and the turns, each with the index of the message it
starts at. The top system prompt is the first message, when it is a system or developer message, its
parts as they are; when the messages after it begin with more system or developer messages, all of
these leading messages are one text part, their texts joined with a blank line (`"\n\n"`), a cache
breakpoint when any of their parts has one. -/
def conversation (msgs : List Json) : R (List Part × List (Turn × Nat)) := do
  let (system, rest) ← match msgs with
    | m :: ms =>
      if isSystem m then do
        let ps ← contentParts (at' 0 ".content") (get m "content")
        let ps ← onlyText (at' 0 ".content") ps
        let more := ms.takeWhile isSystem
        if more.isEmpty then pure (ps, (indexed ms 1))
        else do
          let qs ← (indexed more 1).mapM fun (i, x) => do
            onlyText (at' i ".content") (← contentParts (at' i ".content") (get x "content"))
          let all := ps :: qs
          pure ([⟨.text ("\n\n".intercalate (all.map partsText)), none,
              all.any (·.any (·.cacheBreakpoint))⟩],
            indexed (ms.drop more.length) (more.length + 1))
      else pure ([], indexed msgs)
    | [] => bad "an empty message list" "messages"
  let ts ← rest.mapM fun (i, m) => (turnOf i m).map fun o => o.map fun (b, t) => (b, t, i)
  pure (system, (groupTools ts.reduceOption).map fun (_, t, i) => (t, i))

/-- Both tool dialects require a boolean when `strict` is present, including at the
Responses-to-chat boundary. Do not silently coerce a malformed flag to the default. -/
def toolStrict (path : String) (fn : Json) : R (Option Bool) :=
  match fn.field? "strict" with
  | none => pure none
  | some (.bool b) => pure (some b)
  | some _ => bad "a tool's strict that is not a boolean" (path ++ ".strict")

def tool (path : String) (j : Json) : R Tool :=
  let fn := (get j "function").getD .null
  match j.getStr "type", fn.getStr "name" with
  | some "function", some n => do
    let strict ← toolStrict (path ++ ".function") fn
    pure ⟨n, (fn.getStr "description").getD "",
          (get fn "parameters").getD (objOf [("type", .str "object"), ("properties", objOf [])]), strict⟩
  | _, _ => bad "a tool that is not a function with a name" path

def effortOf : String → Option Effort
  | "none" => some .none | "minimal" => some .minimal | "low" => some .low
  | "medium" => some .medium | "high" => some .high | "xhigh" => some .xhigh | "max" => some .max
  | _ => none

def choiceOf (j : Json) : Option ToolChoice :=
  match j with
  | .str "auto" => some .auto
  | .str "none" => some .none
  | .str "required" => some .required
  | _ => ((j.field? "function").bind (·.getStr "name")).map .named

def decimal? : Json → Option Decimal
  | .num m e => some ⟨m, e⟩
  | _ => none

/-- A number that is a whole number, whatever its spelling, of either sign. -/
def int? : Json → Option Int
  | .num m e => if m.natAbs % 10 ^ e = 0 then some (m / ((10 ^ e : Nat) : Int)) else none
  | _ => none

/-- The members a client request may have; any other is refused by name, never ignored
(`unsupported_for_target`). -/
def known : List String :=
  ["model", "messages", "tools", "tool_choice", "max_tokens", "max_completion_tokens",
   "reasoning_effort", "stream", "stream_options", "parallel_tool_calls", "temperature", "top_p",
   "stop", "user", "safety_identifier", "seed", "n", "response_format", "logprobs", "top_logprobs",
   "presence_penalty", "frequency_penalty", "logit_bias"]

/-- An optional member read by `f`; present but unreadable is an error naming it. -/
def opt {α : Type} (j : Json) (k : String) (f : Json → Option α) : R (Option α) :=
  match get j k with
  | none => pure none
  | some v => match f v with
    | some a => pure (some a)
    | none => bad ("an invalid " ++ k) k

/-- A chat message is not an open-ended bag of parameters. The only presentation fields
are name, annotations and refusal; null optional SDK fields carry no content. The role and
content codecs check the values. The test precedes grouping (including the leading system). -/
def historyKey (role : Option String) (k : String) (v : Json) : Bool :=
  ["role", "content", "name"].contains k ||
    (k == "provant" && [some "assistant", some "system", some "developer"].contains role) ||
    (role == some "assistant" && (["tool_calls", "reasoning_content", "reasoning", "annotations", "refusal"].contains k ||
      (["audio", "function_call"].contains k && v == .null))) ||
    (k == "tool_call_id" && role == some "tool")

def historyMessage (m : Json) : Bool :=
  match m with
  | .obj ms => ms.toList.all fun x => historyKey (m.getStr "role") x.1 x.2
  | _ => false

def historyPath (msgs : List Json) : String := Id.run do
  for (i, m) in indexed msgs do
    match m with
    | .obj ms =>
      if let some (k, _) := ms.toList.find? (fun x => !historyKey (m.getStr "role") x.1 x.2) then
        return at' i ("." ++ k)
    | _ => return at' i ""
  return "messages"

/-- A client request as the requested model name, the conversation, the effort it names (the
gateway defaults it to the profile's first level), the other settings, and for each turn the index
of its message. The tool choice defaults to auto, parallel tool calls to allowed; the limit is the
smaller of max_completion_tokens and max_tokens (one of them when only one is given); the end user
safety_identifier, else user, and two different ones are refused naming `user`. `seed` is a whole
number, `n` a whole number of at least 1, `response_format` and `logit_bias` objects, `logprobs` a
boolean, `top_logprobs` a whole number, `presence_penalty` and `frequency_penalty` numbers; an `n`
above 1 and a member it does not know are refused with `unsupported_for_target` naming them. -/
def requestBody (j : Json) : R (String × Conversation × Option Effort × Settings × List Nat) := do
  let ms ← match j with
    | .obj ms => pure ms
    | _ => bad "a request that is not a JSON object" ""
  match ms.toList.find? (fun (k, _) => !known.contains k) with
  | some (k, _) => bad unsupportedForTarget k
  | none => pure ()
  let model ← match j.getStr "model" with
    | some m => pure m
    | none => bad "a request without model" "model"
  let msgs ← match get j "messages" with
    | some (.arr is) => pure is.toList
    | _ => bad "a request without a messages array" "messages"
  let (system, turns) ← conversation msgs
  let tools ← match get j "tools" with
    | some (.arr is) => (indexed is.toList).mapM fun (n, x) => tool ("tools[" ++ toString n ++ "]") x
    | none => pure []
    | some _ => bad "tools that is not an array" "tools"
  let effort ← opt j "reasoning_effort" fun v => v.str?.bind effortOf
  let choice ← opt j "tool_choice" choiceOf
  let maxC ← opt j "max_completion_tokens" nat?
  let maxT ← opt j "max_tokens" nat?
  let stream ← opt j "stream" bool?
  let usage ← opt j "stream_options" fun v => some ((v.getBool "include_usage").getD false)
  let parallel ← opt j "parallel_tool_calls" bool?
  let temperature ← opt j "temperature" decimal?
  let topP ← opt j "top_p" decimal?
  let stop ← opt j "stop" fun v => match v with
    | .str s => some [s]
    | v => v.items?.bind fun l => l.mapM str?
  let user ← opt j "user" str?
  let safety ← opt j "safety_identifier" str?
  let seed ← opt j "seed" int?
  let n ← opt j "n" fun v => v.nat?.filter (· ≥ 1)
  let format ← opt j "response_format" fun v => v.members?.map Json.obj
  let logprobs ← opt j "logprobs" bool?
  let topLogprobs ← opt j "top_logprobs" nat?
  let presence ← opt j "presence_penalty" decimal?
  let frequency ← opt j "frequency_penalty" decimal?
  let bias ← opt j "logit_bias" fun v => v.members?.map Json.obj
  match user, safety with
  | some u, some s => if u ≠ s then bad "a user that differs from safety_identifier" "user" else pure ()
  | _, _ => pure ()
  match n with
  | some k => if k > 1 then bad unsupportedForTarget "n" else pure ()
  | none => pure ()
  let limit := match maxC, maxT with
    | some a, some b => some (min a b)
    | a, b => a.or b
  pure (model, ⟨system, tools, turns.map (·.1)⟩, effort,
    ⟨.none, choice.getD .auto, limit,
     stream.getD false, parallel.getD true, false, false, temperature, topP, stop.getD [],
     safety.or user, usage.getD false, seed, n, format, logprobs, topLogprobs, presence, frequency,
     bias⟩,
    turns.map (·.2))

/-- Fail closed for unrecognised history members, even when the target ignores them. -/
def request (j : Json) : R (String × Conversation × Option Effort × Settings × List Nat) :=
  let ms := (j.getArr "messages").getD []
  if ms.all historyMessage then requestBody j else bad unsupportedForTarget (historyPath ms)

/-! ## Rendering -/

def _root_.Spec.RetryAfter.json : RetryAfter → Json
  | .seconds n => nat n
  | .date d => .str d

def _root_.Spec.RetryAfter.text : RetryAfter → String
  | .seconds n => toString n
  | .date d => d

/-- An error for the client: `{"error":{message, type (our class), code (the provider's,
verbatim), param}}`, our details in `"provant"` (origin, the provider's status and type or the
gateway's rule, retryable, retry_after, size); with the class's HTTP status, and Retry-After when
known. With hideProvider the provider's type, code and message are already the class's own
(`providerError`). -/
def errorJson (e : NeutralError) : Json :=
  let (code, origin) : Json × List (String × Json) := match e.origin with
    | .provider d => (optStr d.code, [("origin", .str "provider"), ("status", nat d.status), ("type", optStr d.type)])
    | .gateway r => (.null, [("origin", .str "gateway"), ("rule", .str r)])
  objOf [("error", objOf [("message", .str e.message), ("type", .str e.cls.name), ("code", code),
    ("param", optStr e.param),
    ("provant", objOf (origin ++ [("retryable", .bool e.retryable)]
      ++ (match e.retryAfter with | some r => [("retry_after", r.json)] | none => [])
      ++ (match e.size with | some s => [("size", objOf [("limit", nat s.limit), ("size", nat s.size)])] | none => [])))])]

def json : List (String × String) := [("Content-Type", "application/json")]

def errorReply (e : NeutralError) : HttpReply :=
  ⟨e.status, json ++ (match e.retryAfter with | some r => [("Retry-After", r.text)] | none => []), errorJson e⟩

def finishReason : StopReason → String
  | .endTurn | .stopSequence | .other => "stop"
  | .maxTokens => "length"
  | .toolUse => "tool_calls"

def usageJson (u : Usage) : Json :=
  let i := u.inputTokens.getD 0
  let o := u.outputTokens.getD 0
  objOf ([("prompt_tokens", nat i), ("completion_tokens", nat o), ("total_tokens", nat (i + o))]
    ++ (match u.cachedInputTokens with
        | some n => [("prompt_tokens_details", objOf [("cached_tokens", nat n)])] | none => [])
    ++ (match u.reasoningTokens with
        | some n => [("completion_tokens_details", objOf [("reasoning_tokens", nat n)])] | none => []))

/-- What a reply is made of: the message (or the stream delta), the finish reason and the usage. -/
def ofReply : Reply → Json × String × Usage
  | .turn t r u => (message t, finishReason r, u)
  | .refused why code =>
    (objOf [("role", .str "assistant"), ("content", .str ""), ("provant", refusalJson why code)],
     "content_filter", Usage.none)

/-- The head of a reply or chunk: the glue's id and time and the requested model; never the
provider's id or model name. -/
def head (model : String) (st : ReplyMeta) (object : String) : List (String × Json) :=
  [("id", .str st.id), ("object", .str object), ("created", nat st.created), ("model", .str model)]

/-- The `logprobs` member of a choice: the provider's, when it gave some. -/
def logprobsMember (lp : Option Json) : List (String × Json) := (lp.map fun j => ("logprobs", j)).toList

/-- The client reply of a whole response; `lp`: the logprobs the provider gave. -/
def whole (model : String) (st : ReplyMeta) (lp : Option Json) (r : Reply) : HttpReply :=
  let (m, fr, u) := ofReply r
  ⟨200, json, objOf (head model st "chat.completion"
    ++ [("choices", arrOf [objOf ([("index", nat 0), ("message", m)] ++ logprobsMember lp ++ [("finish_reason", .str fr)])]),
        ("usage", usageJson u)])⟩

/-- An SSE event of a JSON value. -/
def event (j : Json) : String := "data: " ++ j.compact ++ "\n\n"

/-- The delta of the one content chunk: the whole message, each tool call with its index. -/
def delta (m : Json) : Json :=
  match m with
  | .obj ms => .obj (Json.Members.ofList (ms.toList.map fun (k, v) =>
      if k = "tool_calls" then (k, arrOf ((indexed (v.items?.getD [])).map fun (n, c) =>
        match c with
        | .obj cm => .obj (.cons "index" (nat n) cm)
        | c => c))
      else (k, v)))
  | m => m

/-- The SSE text of a reply: a chunk with the whole message as its delta (and the logprobs `lp` the
provider gave), a chunk with the finish reason, a usage chunk when the client asked for one,
`[DONE]`. -/
def streamText (model : String) (st : ReplyMeta) (usage : Bool) (lp : Option Json) (r : Reply) : String :=
  let (m, fr, u) := ofReply r
  let chunk := fun (rest : List (String × Json)) => event (objOf (head model st "chat.completion.chunk" ++ rest))
  chunk [("choices", arrOf [objOf ([("index", nat 0), ("delta", delta m)] ++ logprobsMember lp ++ [("finish_reason", .null)])])]
    ++ chunk [("choices", arrOf [objOf [("index", nat 0), ("delta", objOf []), ("finish_reason", .str fr)]])]
    ++ (if usage then chunk [("choices", arrOf []), ("usage", usageJson u)] else "")
    ++ "data: [DONE]\n\n"

/-- How many pieces a stream arrived in. -/
def _root_.Spec.StreamInput.count : StreamInput → Nat
  | .text cs => cs.length
  | .events fs => fs.length

/-- The client stream: one piece per arrived chunk or frame, then the final piece, which holds the
whole SSE text of the reply (or the error event). Each piece depends only on what arrived before
it, and the text does not depend on how the stream was cut. -/
def stream (n : Nat) (text : String) : List String := List.replicate n "" ++ [text]

end Spec.Client
