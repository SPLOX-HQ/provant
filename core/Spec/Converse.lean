import Spec.Anthropic
/-
AWS Bedrock Converse / ConverseStream: `/model/{modelId}/converse` (`/converse-stream`).

Sources (trusted to be what the provider does, docs/DESIGN.md):
  https://docs.aws.amazon.com/bedrock/latest/APIReference/API_runtime_Converse.html
  https://docs.aws.amazon.com/bedrock/latest/APIReference/API_runtime_ConverseStream.html
  https://docs.aws.amazon.com/bedrock/latest/APIReference/API_runtime_ContentBlock.html
  https://docs.aws.amazon.com/bedrock/latest/APIReference/API_runtime_ReasoningContentBlock.html
  https://docs.aws.amazon.com/bedrock/latest/APIReference/API_runtime_ReasoningTextBlock.html
  https://docs.aws.amazon.com/bedrock/latest/APIReference/API_runtime_ReasoningContentBlockDelta.html
  https://docs.aws.amazon.com/bedrock/latest/APIReference/API_runtime_CachePointBlock.html

Seals: reasoningText (payload `s` and its signature; `s` alone when it came unsigned),
redactedContent (`r` and its data), any other block kept verbatim (`j` and its compact text).
Decisions: there are no mid-conversation system messages on Converse (unsupported_feature); how
reasoning is switched on is model-specific (additionalModelRequestFields, not confirmed for a
neutral effort), so an effort other than none is unsupported_feature; an image or document must be
bytes; a tool choice of none and a single-tool-call limit have no Converse form.
-/
namespace Spec.Converse
open Json

def imageFormats : List (String × String) :=
  [("image/png", "png"), ("image/jpeg", "jpeg"), ("image/gif", "gif"), ("image/webp", "webp")]

def documentFormats : List (String × String) :=
  [("application/pdf", "pdf"), ("text/csv", "csv"), ("application/msword", "doc"),
   ("application/vnd.openxmlformats-officedocument.wordprocessingml.document", "docx"),
   ("application/vnd.ms-excel", "xls"),
   ("application/vnd.openxmlformats-officedocument.spreadsheetml.sheet", "xlsx"),
   ("text/html", "html"), ("text/plain", "txt"), ("text/markdown", "md")]

def bytesSource (d : String) : Json := objOf [("bytes", .str d)]

def image (k j : Nat) : Media → Except Reject Json
  | .inline m d =>
    match imageFormats.lookup m with
    | some f => pure (objOf [("image", objOf [("format", .str f), ("source", bytesSource d)])])
    | none => unsupported ("an image of type " ++ m) (some (.part k j))
  | .url .. => unsupported "an image by URL" (some (.part k j))

def resultItem (k j : Nat) : ResultItem → Except Reject Json
  | .text s => pure (objOf [("text", .str s)])
  | .json v => pure (objOf [("json", v)])
  | .image m => image k j m

def cachePoint : Json := objOf [("cachePoint", objOf [("type", .str "default")])]

/-- Part `j` of prepared turn `k` as content blocks, a cachePoint block after it when it is a
cache breakpoint. -/
def blocks (x : Ctx) (k j : Nat) (y : Part) : Except Reject (List Json) := do
  let own := own y
  let b ← match y.common, own with
    | .text s, _ => pure (if blank s then none else some (objOf [("text", .str s)]))
    | .image m, _ => (image k j m).map some
    | .file (.inline m d) n, _ =>
      match documentFormats.lookup m with
      | some f => pure (some (objOf [("document", objOf [("format", .str f), ("name", .str (n.getD "document")),
          ("source", bytesSource d)])]))
      | none => unsupported ("a file of type " ++ m) (some (.part k j))
    | .file (.url ..) _, _ => unsupported "a file by URL" (some (.part k j))
    | .toolCall id n a, _ => pure (some (objOf [("toolUse", objOf [("toolUseId", .str id), ("name", .str n), ("input", .obj a)])]))
    | .toolResult id items e, _ => do
      let content ← items.mapM (resultItem k j)
      pure (some (objOf [("toolResult", objOf [("toolUseId", .str id), ("content", arrOf content),
        ("status", .str (if e then "error" else "success"))])]))
    | .reasoning s, some g =>
      match g.toList with
      | 's' :: sig => pure (some (objOf [("reasoningContent", objOf [("reasoningText", objOf
          ([("text", .str s)] ++ if sig = [] then [] else [("signature", .str (strOf sig))]))])]))
      | _ => pure none
    | .artifact, some g =>
      match g.toList with
      | 'r' :: d => pure (some (objOf [("reasoningContent", objOf [("redactedContent", .str (strOf d))])]))
      | 'j' :: t => pure (readChars t)
      | _ => pure none
    | _, _ => pure none
  pure (match b with
    | some b => b :: (if y.cacheBreakpoint then [cachePoint] else [])
    | none => [])

def roleName : Role → String
  | .assistant => "assistant"
  | _ => "user"

def toolChoice : ToolChoice → Option Json
  | .auto => some (objOf [("auto", objOf [])])
  | .required => some (objOf [("any", objOf [])])
  | .named n => some (objOf [("tool", objOf [("name", .str n)])])
  | .none => none

def toolJson (t : Tool) : Json :=
  objOf [("toolSpec", objOf ([("name", .str t.name)]
    ++ (if t.description = "" then [] else [("description", .str t.description)])
    ++ [("inputSchema", objOf [("json", t.inputSchema)])] ++ strictMember t.strict))]

/-- A message before the ones that follow it: the API takes only roles that alternate, so messages of
one role in a row are one message. -/
def join (m : String × List Json) : List (String × List Json) → List (String × List Json)
  | n :: ns => if m.1 = n.1 then (m.1, m.2 ++ n.2) :: ns else m :: n :: ns
  | [] => [m]

/-- The request. A text that says nothing is left out, as the API refuses it. -/
def encode (x : Ctx) : Except Reject NativeRequest := do
  if x.s.effort != .none then unsupported "a reasoning effort" (some (.setting "reasoning_effort"))
  let tools := x.tools
  if !tools.isEmpty && x.s.toolChoice == .none then unsupported "tool choice none" (some (.setting "tool_choice"))
  if !tools.isEmpty && !x.s.parallelToolCalls then
    unsupported "a limit of one tool call per turn" (some (.setting "parallel_tool_calls"))
  let system ← (indexed x.system).mapM fun (j, y) =>
    match y.common with
    | .text t => pure (if blank t then [] else
        [objOf [("text", .str t)]] ++ if y.cacheBreakpoint then [cachePoint] else [])
    | _ => unsupported "a top system prompt that is not text" (some (.system j))
  let messages ← x.turns.mapM fun (k, t) =>
    if t.role.isSystem then unsupported "a mid-conversation system message" (some (.turn k))
    else do
      let bs ← (indexed t.parts).mapM fun (j, y) => blocks x k j y
      pure (roleName t.role, bs.flatten)
  let messages := ((messages.filter (!·.2.isEmpty)).foldr join []).map fun (r, bs) =>
    objOf [("role", .str r), ("content", arrOf bs)]
  let inference := (match x.s.maxOutputTokens with | some n => [("maxTokens", nat n)] | none => [])
    ++ (match x.s.temperature with | some d => [("temperature", dec d)] | none => [])
    ++ (match x.s.topP with | some d => [("topP", dec d)] | none => [])
    ++ (if x.s.stopSequences.isEmpty then [] else [("stopSequences", arrOf (x.s.stopSequences.map Json.str))])
  pure ⟨"/model/" ++ x.p.model ++ (if x.s.stream then "/converse-stream" else "/converse"), [],
    objOf ((if system.flatten.isEmpty then [] else [("system", arrOf system.flatten)])
      ++ [("messages", arrOf messages)]
      ++ (if tools.isEmpty then [] else [("toolConfig", objOf ([("tools", arrOf (tools.map toolJson))]
            ++ ((toolChoice x.s.toolChoice).map fun j => ("toolChoice", j)).toList))])
      ++ (if inference.isEmpty then [] else [("inferenceConfig", objOf inference)]))⟩

/-! ## Decode -/

/-- A response content block as a neutral part (see the seals above). -/
def part (tag : Tag) (b : Json) : Option Part :=
  match b.getStr "text", b.getObj "toolUse", b.field? "reasoningContent" with
  | some s, _, _ => some ⟨.text s, none, false⟩
  | none, some _, _ => do
    let u ← b.field? "toolUse"
    pure ⟨.toolCall (← u.getStr "toolUseId") (← u.getStr "name") (← u.getObj "input"), none, false⟩
  | none, none, some rc =>
    match rc.field? "reasoningText", rc.getStr "redactedContent" with
    | some rt, _ => do
      let t ← rt.getStr "text"
      pure ⟨.reasoning t, some ⟨tag, "s" ++ (rt.getStr "signature").getD ""⟩, false⟩
    | none, some d => some ⟨.artifact, some ⟨tag, "r" ++ d⟩, false⟩
    | none, none => none
  | none, none, none => some ⟨.artifact, some ⟨tag, "j" ++ b.compact⟩, false⟩

def stopReason : String → StopReason
  | "end_turn" => .endTurn
  | "tool_use" => .toolUse
  | "max_tokens" => .maxTokens
  | "stop_sequence" => .stopSequence
  | _ => .other

def classify : NativeError → ErrorClass := classifyWith awsTable

def usage (r : Json) : Usage :=
  match r.field? "usage" with
  | some u => ⟨u.getNat "inputTokens", u.getNat "outputTokens", u.getNat "cacheReadInputTokens", none⟩
  | none => Usage.none

/-- A response: stopReason guardrail_intervened or content_filtered is a refusal (policy, the reason
as its code); else output.message.content in order with the stop reason and usage. -/
def decode (m : Module) (r : Json) : Except Fail Reply :=
  match r.getStr "stopReason" with
  | some "guardrail_intervened" => .ok (.refused .policy (some "guardrail_intervened"))
  | some "content_filtered" => .ok (.refused .policy (some "content_filtered"))
  | some sr =>
    match ((r.path ["output", "message", "content"]).bind items?).bind (·.mapM (part (sealTag m))) with
    | some ps => .ok (.turn ⟨.assistant, ps⟩ (stopReason sr) (usage r))
    | none => .error (.malformed "output.message.content")
  | none => .error (.malformed "a response without stopReason")

/-! ## Stream -/

/-- A block being streamed: text, a tool use with its input fragments, reasoning text with its
signature, redacted content. -/
inductive SBlock where
  | text (s : String)
  | tool (id name input : String)
  | reasoning (text signature : String)
  | redacted (data : String)

structure Acc where
  blocks : List SBlock
  stop : Option String
  usage : Option Json

def SBlock.json : SBlock → Json
  | .text s => objOf [("text", .str s)]
  | .tool i n x => objOf [("toolUse", objOf [("toolUseId", .str i), ("name", .str n), ("input", .obj (argsObject x))])]
  | .reasoning t g => objOf [("reasoningContent", objOf [("reasoningText", objOf
      ([("text", .str t)] ++ if g = "" then [] else [("signature", .str g)]))])]
  | .redacted d => objOf [("reasoningContent", objOf [("redactedContent", .str d)])]

/-- A delta on a block (none: of another kind). -/
def SBlock.add (d : Json) : Option SBlock → Option SBlock
  | none =>
    match d.getStr "text", (d.field? "reasoningContent") with
    | some t, _ => some (.text t)
    | none, some rc =>
      match rc.getStr "text", rc.getStr "signature", rc.getStr "redactedContent" with
      | some t, _, _ => some (.reasoning t "")
      | none, some g, _ => some (.reasoning "" g)
      | none, none, some r => some (.redacted r)
      | none, none, none => none
    | none, none => none
  | some (.text s) => (d.getStr "text").map fun t => .text (s ++ t)
  | some (.tool i n x) => ((d.field? "toolUse").bind (·.getStr "input")).map fun f => .tool i n (x ++ f)
  | some (.reasoning t g) => (d.field? "reasoningContent").bind fun rc =>
      match rc.getStr "text", rc.getStr "signature" with
      | some u, _ => some (.reasoning (t ++ u) g)
      | none, some g' => some (.reasoning t (g ++ g'))
      | none, none => none
  | some (.redacted r) => ((d.field? "reasoningContent").bind (·.getStr "redactedContent")).map fun r' => .redacted (r ++ r')

/-- One event, `{eventType: payload}`: contentBlockStart starts a tool use; contentBlockDelta adds
to the block at its index (starting it when it is the next one); messageStop gives the stop
reason; metadata the usage; anything else changes nothing. -/
def step (m : Module) (a : Acc) (e : Json) : Except Fail Acc :=
  match e.field? "contentBlockStart", e.field? "contentBlockDelta", e.field? "messageStop", e.field? "metadata" with
  | some s, _, _, _ =>
    match s.getNat "contentBlockIndex", (s.path ["start", "toolUse"]) with
    | some i, some u =>
      match u.getStr "toolUseId", u.getStr "name" with
      | some id, some n =>
        if i = a.blocks.length then .ok { a with blocks := a.blocks ++ [.tool id n ""] }
        else .error (.malformed "a content block out of order")
      | _, _ => .error (.malformed "contentBlockStart")
    | _, _ => .ok a
  | none, some d, _, _ =>
    match d.getNat "contentBlockIndex", d.field? "delta" with
    | some i, some dl =>
      if i < a.blocks.length then
        match Anthropic.updateAt (fun b => SBlock.add dl (some b)) a.blocks i with
        | some bs => .ok { a with blocks := bs }
        | none => .error (.malformed "contentBlockDelta")
      else if i = a.blocks.length then
        match SBlock.add dl none with
        | some b => .ok { a with blocks := a.blocks ++ [b] }
        | none => .error (.malformed "contentBlockDelta")
      else .error (.malformed "a content block out of order")
    | _, _ => .error (.malformed "contentBlockDelta")
  | none, none, some m, _ => .ok { a with stop := (m.getStr "stopReason").or (some "") }
  | none, none, none, some m => .ok { a with usage := (m.field? "usage").or a.usage }
  | none, none, none, none => .ok a

/-- The response a stream adds up to; one that ends before messageStop is interrupted. -/
def assemble (m : Module) (events : List Json) : Except Fail Json := do
  let a ← events.foldlM (step m) ⟨[], none, none⟩
  match a.stop with
  | none => .error .interrupted
  | some sr =>
    pure (objOf ([("output", objOf [("message", objOf [("role", .str "assistant"),
        ("content", arrOf (a.blocks.map SBlock.json))])]),
      ("stopReason", .str sr)] ++ (match a.usage with | some u => [("usage", u)] | none => [])))

/-- The events: AWS event-stream frames, each `{eventType: payload}` by its `:event-type`; an
exception frame is that error. -/
def events (m : Module) : StreamInput → Except Fail (List Json)
  | .events fs => fs.mapM fun f =>
    match frameError f with
    | some e => .error (.native (classify e) e)
    | none => .ok (objOf [((header f.headers ":event-type").getD "", f.payload)])
  | .text _ => .error (.malformed "a text stream where an AWS event-stream was expected")

/-- toolUseId: `^[a-zA-Z0-9_-]+$`, at most 64 characters. -/
def idOk (id : String) : Bool :=
  !id.isEmpty && id.length ≤ 64 && id.toList.all fun ch => ch.isAlphanum || ch == '_' || ch == '-'

def wire : Wire := { encode, decode, events, assemble, classify, idOk }

end Spec.Converse
