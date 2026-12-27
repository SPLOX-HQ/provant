import Spec.Routed
/-
The OpenAI Responses API to chat targets: a client's Responses request read into the core's client
chat request, and a client chat reply written as a Responses answer. In words: docs/SPEC.md,
section "Responses API to chat targets".
-/
namespace Spec.ResponsesApi
open Json

/-! ## Reading a Responses request -/

/-- A gateway error of status 400 at member `param` (no target is named: none is chosen yet). -/
def err (cls : ErrorClass) (rule param : String) : NeutralError :=
  { cls, status := 400, message := rule ++ " at " ++ param, origin := .gateway rule,
    retryable := false, retryAfter := none, param := some param, size := none }

abbrev E := Except NeutralError

/-- Malformed: invalid_request. -/
def invalid {α : Type} (rule param : String) : E α := .error (err .invalidRequest rule param)

/-- Well formed, but chat cannot carry it: unsupported_feature. -/
def cannot {α : Type} (rule param : String) : E α := .error (err .unsupportedFeature rule param)

def at' (p : String) (i : Nat) : String := p ++ "[" ++ toString i ++ "]"

def textPart (s : String) : Json := objOf [("type", .str "text"), ("text", .str s)]

/-- A content part as a chat content part: `input_text` / `output_text` a text part, `input_image`
by URL an image_url part, `input_file` by `file_data` a file part (with its `filename`). An image
or file by id or URL of the provider's storage, and any other type, chat cannot carry. -/
def part (path : String) (j : Json) : E Json :=
  match Client.get j "type" with
  | some (.str "input_text") | some (.str "output_text") =>
    match j.getStr "text" with
    | some s => pure (textPart s)
    | none => invalid "a text part without text" path
  | some (.str "input_image") =>
    match Client.get j "image_url" with
    | some (.str u) => pure (objOf [("type", .str "image_url"), ("image_url", objOf [("url", .str u)])])
    | some _ => invalid "an invalid image_url" path
    | none => cannot "an image by file id" path
  | some (.str "input_file") =>
    match Client.get j "file_data" with
    | some (.str d) =>
      pure (objOf [("type", .str "file"), ("file", objOf ([("file_data", .str d)]
        ++ ((j.getStr "filename").map fun n => ("filename", .str n)).toList))])
    | some _ => invalid "an invalid file_data" path
    | none => cannot "a file by id or URL" path
  | some (.str t) => cannot ("a content part of type " ++ t) path
  | _ => invalid "a content part without type" path

/-- A content: a string as it is; an array, each part as a chat part. -/
def content (path : String) : Option Json → E Json
  | some (.str s) => pure (.str s)
  | some (.arr is) => do
    let ps ← (indexed is.toList).mapM fun (n, x) => part (at' path n) x
    pure (arrOf ps)
  | some _ => invalid "a content that is neither a string nor an array" path
  | none => invalid "a message without content" path

/-- An input item read: a message (role, chat content, its `"provant"`), a function call (call id,
name, arguments text, its `"provant"`), a function call's output (call id, chat content), or a
reasoning item (the sealed block its `encrypted_content` carries, when the core wrote it, and its
text). -/
inductive Item where
  | msg (role : String) (content : Json) (provant : Option Json)
  | call (id name args : String) (provant : Option Json)
  | output (id : String) (content : Json)
  | reasoning (block : Option Json) (text : String)

/-! ### The sealed block as a reasoning item -/

/-- The `encrypted_content` of the reasoning item that carries an assistant turn's sealed block
(what the chat client gets as `"provant"`): `provant:` and the block's compact JSON text. Opaque to the
client; the glue may encrypt it as it does `"provant"`. -/
def sealBlock (b : Json) : String := "provant:" ++ b.compact

/-- The block an `encrypted_content` carries, when it is one `sealBlock` wrote: `provant:`, then the
text of a JSON object. Anything else (another provider's encrypted reasoning) carries none. -/
def openBlock (s : String) : Option Json :=
  match chars s with
  | 'p' :: 'r' :: 'o' :: 'v' :: 'a' :: 'n' :: 't' :: ':' :: rest =>
    match Stream.Lenient.readJson (strOf rest) with
    | some (.obj ms) => some (.obj ms)
    | _ => none
  | _ => none

/-- The texts of the parts of an array member that are objects with a string `text`. -/
def texts (j : Json) (k : String) : List String :=
  ((Client.get j k).bind Json.items?).getD [] |>.filterMap (·.getStr "text")

/-- A reasoning item's text: its summary texts, else its content texts, joined with a blank line. -/
def reasoningText (j : Json) : String :=
  "\n\n".intercalate (match texts j "summary" with
    | [] => texts j "content"
    | ts => ts)

def roles : List String := ["user", "assistant", "system", "developer"]

/-- One input item. A message (`"type": "message"` or no type) of role user, assistant, system or
developer; `function_call` with `call_id`, `name`, `arguments`; `function_call_output` with
`call_id` and `output` (a string or content parts); `reasoning`: its `encrypted_content`'s block
when the core wrote it (`openBlock`), and its text. Other members of an item (`id`, `status`,
`phase`) are not read. Any other type chat cannot carry. -/
def item (k : Nat) (j : Json) : E Item :=
  let path := at' "input" k
  let req := fun (f : String) =>
    match j.getStr f with
    | some s => pure s
    | none => (invalid ("an item without " ++ f) (path ++ "." ++ f) : E String)
  match j with
  | .obj _ =>
    match Client.get j "type" with
    | none | some (.str "message") =>
      match j.getStr "role" with
      | some r =>
        if roles.contains r then do
          let c ← content (path ++ ".content") (Client.get j "content")
          pure (.msg r c (Client.get j "provant"))
        else invalid "a message of unknown role" (path ++ ".role")
      | none => invalid "a message without role" (path ++ ".role")
    | some (.str "function_call") => do
      let id ← req "call_id"
      let n ← req "name"
      let a ← req "arguments"
      pure (.call id n a (Client.get j "provant"))
    | some (.str "function_call_output") => do
      let id ← req "call_id"
      let c ← content (path ++ ".output") (Client.get j "output")
      pure (.output id c)
    | some (.str "reasoning") =>
      pure (.reasoning ((j.getStr "encrypted_content").bind openBlock) (reasoningText j))
    | some (.str t) => cannot ("an input item of type " ++ t) path
    | some _ => invalid "an item type that is not a string" (path ++ ".type")
  | _ => invalid "an input item that is not an object" path

/-- Assistant messages, function calls and reasoning belong to the assistant's turn. -/
def Item.assistant : Item → Bool
  | .msg r _ _ => r == "assistant"
  | .call .. => true
  | .output .. => false
  | .reasoning .. => true

/-- Items in groups: each maximal run of assistant items is one group; every other item is a group
of its own. -/
def groups (items : List Item) : List (List Item) :=
  items.foldr (fun it acc =>
    match acc with
    | g :: gs => if it.assistant && g.all Item.assistant then (it :: g) :: gs else [it] :: acc
    | [] => [[it]]) []

/-- The chat parts of a content. -/
def partsOf : Json → List Json
  | .str s => [textPart s]
  | .arr is => is.toList
  | _ => []

/-- The text of a chat text part. -/
def textOf (p : Json) : Option String :=
  if p.getStr "type" = some "text" then p.getStr "text" else none

/-- A group as one chat message. A run of assistant items is one assistant message: its content the
messages' contents joined (a string when every part is text; null when the run has no message), its
`tool_calls` the calls in order, its `"provant"` the first an item carries (a reasoning item's
block); without one, the reasoning items' texts (those not empty, joined with a blank line) as
`reasoning_content` when there are any. A message of another role keeps its role and content; a
call's output is a tool message. -/
def message (g : List Item) : Json :=
  match g with
  | [.msg r c _] =>
    if r = "assistant" then assistant g else objOf [("role", .str r), ("content", c)]
  | [.output id c] => objOf [("role", .str "tool"), ("tool_call_id", .str id), ("content", c)]
  | _ => assistant g
where
  assistant (g : List Item) : Json :=
    let ps := g.flatMap fun it => match it with | .msg _ c _ => partsOf c | _ => []
    let calls := g.filterMap fun it => match it with
      | .call id n a _ => some (objOf [("id", .str id), ("type", .str "function"),
          ("function", objOf [("name", .str n), ("arguments", .str a)])])
      | _ => none
    let provant := g.findSome? fun it => match it with
      | .msg _ _ s | .call _ _ _ s => s
      | .reasoning b _ => b
      | _ => none
    let rs := g.filterMap fun it => match it with
      | .reasoning _ t => if t = "" then none else some t
      | _ => none
    let content : Json :=
      if !g.any (fun it => match it with | .msg .. => true | _ => false) then .null
      else match ps.mapM textOf with
        | some ts => .str (String.join ts)
        | none => arrOf ps
    objOf ([("role", .str "assistant"), ("content", content)]
      ++ (if calls.isEmpty then [] else [("tool_calls", arrOf calls)])
      ++ (match provant with
        | some s => [("provant", s)]
        | none => if rs.isEmpty then [] else [("reasoning_content", .str ("\n\n".intercalate rs))]))

/-- The messages of `input`: a string is one user message; an array, its items grouped. -/
def inputMessages (j : Json) : E (List Json) :=
  match Client.get j "input" with
  | some (.str s) => pure [objOf [("role", .str "user"), ("content", .str s)]]
  | some (.arr is) => do
    let items ← (indexed is.toList).mapM fun (k, x) => item k x
    pure ((groups items).map message)
  | some _ => invalid "an input that is neither a string nor an array" "input"
  | none => invalid "a request without input" "input"

/-- A function tool as a chat tool (`name`, and `description`, `parameters`, `strict` when given);
any other tool (web_search, file_search, ...) is built in, and chat cannot carry it. -/
def tool (k : Nat) (j : Json) : E Json :=
  let path := at' "tools" k
  match Client.get j "type" with
  | some (.str "function") =>
    match j.getStr "name" with
    | some n =>
      match Client.toolStrict path j with
      | .error (rule, param) => invalid rule param
      | .ok strict =>
        pure (objOf [("type", .str "function"), ("function", objOf ([("name", .str n)]
          ++ (["description", "parameters"].filterMap fun f => (Client.get j f).map fun v => (f, v))
          ++ strictMember strict))])
    | none => invalid "a function tool without name" (path ++ ".name")
  | some (.str t) => cannot ("a built-in tool " ++ t) path
  | _ => invalid "a tool without type" path

/-- `tool_choice`: auto, none, required as they are; a named function as chat names it; another
kind of choice chat cannot carry. -/
def toolChoice (v : Json) : E Json :=
  match v with
  | .str "auto" | .str "none" | .str "required" => pure v
  | .obj _ =>
    match v.getStr "type", v.getStr "name" with
    | some "function", some n => pure (objOf [("type", .str "function"), ("function", objOf [("name", .str n)])])
    | some "function", none => invalid "a function choice without name" "tool_choice.name"
    | some _, _ => cannot "a tool choice chat cannot carry" "tool_choice"
    | none, _ => invalid "a tool choice without type" "tool_choice"
  | _ => invalid "an invalid tool_choice" "tool_choice"

/-- The members of an object member, a null member absent. -/
def present (ms : Json.Members) : List (String × Json) := ms.toList.filter (·.2 != .null)

/-- `reasoning`: `effort` is `reasoning_effort`; `summary` and `generate_summary` change nothing (the
answer's reasoning item always carries the turn's reasoning text as its summary); any other member
chat cannot carry. -/
def reasoning (v : Json) : E (List (String × Json)) :=
  match v with
  | .obj ms => do
    let outs ← (present ms).mapM fun (k, x) =>
      if k = "effort" then pure [("reasoning_effort", x)]
      else if k == "summary" || k == "generate_summary" then pure []
      else (cannot "a reasoning option chat cannot carry" ("reasoning." ++ k) : E (List (String × Json)))
    pure outs.flatten
  | _ => invalid "a reasoning that is not an object" "reasoning"

/-- `text`: the plain text format (or none) changes nothing; a JSON format is the chat
`response_format`: `json_object` as `{"type": "json_object"}`, `json_schema` as
`{"type": "json_schema", "json_schema": {...}}` holding the format's other members (name, schema,
strict, description) as given; any other format or option chat cannot carry. -/
def text (v : Json) : E (List (String × Json)) :=
  match v with
  | .obj ms => do
    let outs ← (present ms).mapM fun (k, x) =>
      if k = "format" then
        match x.getStr "type" with
        | some "text" => pure []
        | some "json_object" => pure [("response_format", objOf [("type", .str "json_object")])]
        | some "json_schema" =>
          pure [("response_format", objOf [("type", .str "json_schema"),
            ("json_schema", objOf (((x.members?.map Json.Members.toList).getD []).filter (·.1 != "type")))])]
        | _ => (cannot "an output format chat cannot carry" "text.format" : E (List (String × Json)))
      else cannot "a text option chat cannot carry" ("text." ++ k)
    pure outs.flatten
  | _ => invalid "a text that is not an object" "text"

/-- Members copied under the same name. -/
def same : List String := ["stream", "parallel_tool_calls", "temperature", "top_p", "user", "safety_identifier"]

/-- `instructions`: a string. -/
def instructionsM (v : Json) : E (List (String × Json)) :=
  match v with
  | .str _ => pure []
  | _ => invalid "instructions that are not a string" "instructions"

/-- `tools`: an array, each a chat tool. -/
def toolsM (v : Json) : E (List (String × Json)) :=
  match v with
  | .arr is => ((indexed is.toList).mapM fun (n, x) => tool n x).map fun ts => [("tools", arrOf ts)]
  | _ => invalid "tools that are not an array" "tools"

/-- `store`: false changes nothing; true chat cannot carry. -/
def storeM (v : Json) : E (List (String × Json)) :=
  match v with
  | .bool false => pure []
  | .bool true => cannot "a stored response" "store"
  | _ => invalid "an invalid store" "store"

/-- `include`: empty, or only `reasoning.encrypted_content` (the answer's reasoning item always has
it), changes nothing; anything else included chat cannot carry. -/
def includeM (v : Json) : E (List (String × Json)) :=
  match v with
  | .arr is =>
    if (is.toList.all fun x => x == .str "reasoning.encrypted_content") then pure []
    else cannot "included output chat cannot carry" "include"
  | _ => invalid "an invalid include" "include"

/-- Members that change nothing: prompt cache hints. -/
def ignored : List String := ["prompt_cache_key", "prompt_cache_retention"]

/-- What one top-level member (not null) becomes in the chat request, or why it cannot. `model`,
`instructions` and `input` make the head of the request (`read`); `max_output_tokens` is
`max_tokens`; `store` false, an `include` of nothing but `reasoning.encrypted_content` and the
prompt cache hints (`ignored`) change nothing; anything else (`previous_response_id`, `metadata`,
`store` true, `include` of something else, `truncation`, `background`, ...) chat cannot carry. -/
def member (j : Json) (k : String) (v : Json) : E (List (String × Json)) :=
  if k = "model" then pure []
  else if k = "instructions" then instructionsM v
  else if k = "input" then (inputMessages j).map fun _ => []
  else if k = "max_output_tokens" then pure [("max_tokens", v)]
  else if same.contains k then pure [(k, v)]
  else if k = "tools" then toolsM v
  else if k = "tool_choice" then (toolChoice v).map fun c => [("tool_choice", c)]
  else if k = "reasoning" then reasoning v
  else if k = "text" then text v
  else if k = "store" then storeM v
  else if k = "include" then includeM v
  else if ignored.contains k then pure []
  else cannot ("a member chat cannot carry: " ++ k) k

/-- The client chat request of a Responses request: `model` (when given), `messages` (the
`instructions` as a system message, then the input's), then each other member as `member` makes
it, in the request's order; or the first member, in the request's order, that is malformed or that
chat cannot carry. -/
def read (j : Json) : E Json := do
  let ms ← match j with
    | .obj ms => pure ms
    | _ => invalid "a request that is not a JSON object" ""
  let outs ← (present ms).mapM fun (k, v) => member j k v
  let msgs ← inputMessages j
  let sys := match Client.get j "instructions" with
    | some (.str s) => [objOf [("role", .str "system"), ("content", .str s)]]
    | _ => []
  pure (objOf (((Client.get j "model").map fun m => ("model", m)).toList
    ++ [("messages", arrOf (sys ++ msgs))] ++ outs.flatten))

/-! ## Writing a Responses answer -/

/-- The id of output item `k` of reply `rid`. -/
def itemId (rid : String) (k : Nat) : String := rid ++ "_" ++ toString k

def outputText (s : String) : Json := objOf [("type", .str "output_text"), ("text", .str s), ("annotations", arrOf [])]

/-- A message output item with its content parts. -/
def msgItem (rid : String) (k : Nat) (status : String) (content : List Json) : Json :=
  objOf [("id", .str (itemId rid k)), ("type", .str "message"), ("status", .str status),
    ("role", .str "assistant"), ("content", arrOf content)]

/-- A function call output item. -/
def callItem (rid : String) (k : Nat) (status id name args : String) : Json :=
  objOf [("id", .str (itemId rid k)), ("type", .str "function_call"), ("status", .str status),
    ("call_id", .str id), ("name", .str name), ("arguments", .str args)]

/-- The reasoning texts of a sealed block (its parts of type `reasoning`), joined with a blank
line. -/
def blockText (b : Json) : String :=
  "\n\n".intercalate (((b.getArr "parts").getD []).filterMap fun x =>
    if x.getStr "type" = some "reasoning" then x.getStr "text" else none)

/-- The summary of a reasoning text: one `summary_text`, none when the text is empty. -/
def summaryOf (t : String) : List Json :=
  if t = "" then [] else [objOf [("type", .str "summary_text"), ("text", .str t)]]

/-- The reasoning output item `k` of reply `rid` that carries sealed block `b`: its reasoning text
as the summary, the block as `encrypted_content` (`sealBlock`). -/
def reasoningItem (rid : String) (k : Nat) (b : Json) : Json :=
  objOf [("id", .str (itemId rid k)), ("type", .str "reasoning"),
    ("summary", arrOf (summaryOf (blockText b))), ("encrypted_content", .str (sealBlock b))]

/-- Responses usage: input (with its cached part), output (with its reasoning part), total. -/
def usageJson (i c o r t : Nat) : Json :=
  objOf [("input_tokens", nat i), ("input_tokens_details", objOf [("cached_tokens", nat c)]),
    ("output_tokens", nat o), ("output_tokens_details", objOf [("reasoning_tokens", nat r)]),
    ("total_tokens", nat t)]

/-- Status (and why incomplete) of a chat finish reason: `length` is incomplete for
max_output_tokens, `content_filter` incomplete for content_filter, any other completed. -/
def statusOf (fr : Option String) : List (String × Json) :=
  match fr with
  | some "length" => [("status", .str "incomplete"), ("incomplete_details", objOf [("reason", .str "max_output_tokens")])]
  | some "content_filter" => [("status", .str "incomplete"), ("incomplete_details", objOf [("reason", .str "content_filter")])]
  | _ => [("status", .str "completed")]

/-- A Responses object: the reply's id and time, the status members, the model, the output, and
the usage members. -/
def response (rid : String) (created : Nat) (status : List (String × Json)) (model : String)
    (output : List Json) (usage : List (String × Json)) : Json :=
  objOf ([("id", .str rid), ("object", .str "response"), ("created_at", nat created)] ++ status
    ++ [("model", .str model), ("output", arrOf output)] ++ usage)

def count (u : Json) (path : List String) : Nat := ((u.path path).bind nat?).getD 0

/-- The `responsesReply` command. A chat completion (status 200, `id`, `created`, `model`, the first
choice's `message`) is written as a Responses answer with the same status and headers: the
message's `"provant"`, when it has one, as the first item, a reasoning item (`reasoningItem`); the
message's text as one message item (when it is not empty, or when there are no calls), each tool
call as a function_call item (its id as `call_id`), numbered on after it; the status of the finish
reason; the usage's counts under the Responses names (total: `total_tokens`). Any other reply (an
error reply) is passed as it is. -/
def reply (r : HttpReply) : HttpReply :=
  let b := r.body
  let choice := (b.getArr "choices").bind List.head?
  let msg := choice.bind (·.field? "message")
  if r.status ≠ 200 then r else
  match b.getStr "id", b.getNat "created", b.getStr "model", msg with
  | some rid, some created, some model, some m =>
    let text := (m.getStr "content").getD ""
    let calls := ((m.getArr "tool_calls").getD []).map fun c =>
      ((c.getStr "id").getD "", ((c.field? "function").bind (·.getStr "name")).getD "",
       ((c.field? "function").bind (·.getStr "arguments")).getD "")
    let first := if text ≠ "" ∨ calls.isEmpty then [text] else []
    let rs := ((Client.get m "provant").map fun x => reasoningItem rid 0 x).toList
    let items := rs ++ (first.map fun t => msgItem rid rs.length "completed" [outputText t])
      ++ (indexed calls (rs.length + first.length)).map fun (k, id, n, a) => callItem rid k "completed" id n a
    let u := (b.field? "usage").getD (objOf [])
    ⟨200, r.headers, response rid created (statusOf (choice.bind (·.getStr "finish_reason"))) model
      items
      [("usage", usageJson (count u ["prompt_tokens"]) (count u ["prompt_tokens_details", "cached_tokens"])
        (count u ["completion_tokens"]) (count u ["completion_tokens_details", "reasoning_tokens"])
        (count u ["total_tokens"]))]⟩
  | _, _, _, _ => r

end Spec.ResponsesApi
