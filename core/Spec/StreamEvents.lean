import Spec.StreamCore
/-
Real streaming, part 2: each module's events, one at a time. Each reader does to the stream state
what the module's own `step` does to its accumulator (Spec/<Module>.lean, "Stream"), kept as the
neutral parts the module's `decode` would give, and says what the event shows. `conclude` is the
module's `assemble` and `decode` at the end: the reply the stream adds up to, or why it is none.
-/
namespace Spec.Stream
open Json

/-! ## Anthropic (SSE; Bedrock InvokeModel frames) -/

/-- The value of the last member named `k` of an object. -/
def lastValue (u : Json) (k : String) : Option Json :=
  ((u.members?.map Json.Members.toList).getD []).reverse.lookup k

/-- A count replaced when `u` names it (`Anthropic.addUsage`: a later value replaces an earlier). -/
def setNat (old : Option Nat) (u : Json) (k : String) : Option Nat :=
  match lastValue u k with
  | some v => v.nat?
  | none => old

def anthropicUsage (us : Usage) : Option Json → Usage
  | some u =>
    if u.members?.isSome then
      ⟨setNat us.inputTokens u "input_tokens", setNat us.outputTokens u "output_tokens",
       setNat us.cachedInputTokens u "cache_read_input_tokens", none⟩
    else us
  | none => us

/-- Anthropic's usage members of the body so far (`reported`) with those of `u` added as
`Anthropic.addUsage` adds them, once some came. -/
def anthropicMeter (st : St) (u : Option Json) : St :=
  match u.bind members? with
  | some _ => st.meter "usage" (Anthropic.addUsage ((st.reported.get? "usage").getD (objOf [])) u)
  | none => st

/-- A content_block_delta on block `key` (`Anthropic.delta`): text_delta on a text block,
thinking_delta and signature_delta on a thinking block, input_json_delta on a tool_use or verbatim
block; a delta of a known type on another block is malformed, one of an unknown type changes
nothing. -/
def anthropicDelta (st : St) (key : String) (b : OpenBlock) (x : Part) (d : Json) : Step :=
  let bad : Step := .error (.malformed "content_block_delta")
  let ty := (d.getStr "type").getD ""
  let want : String :=
    if b.toolIndex.isSome || b.sealed != "" then "input_json_delta"
    else match x.common with
      | .text _ => "text_delta"
      | .reasoning _ => "thinking_delta"
      | _ => ""
  if !["text_delta", "thinking_delta", "signature_delta", "input_json_delta"].contains ty then .ok (st, []) else
  if ty = "signature_delta" ∧ want = "thinking_delta" then
    match d.getStr "signature" with
    | some g => .ok (st.reseal key fun _ => g, [])
    | none => bad
  else if ty ≠ want then bad else
  match (d.getStr (if ty = "input_json_delta" then "partial_json" else if ty = "text_delta" then "text" else "thinking")) with
  | some s =>
    if ty = "text_delta" ∧ s ≠ "" ∧ st.textAfter b.position then .error (.malformed "a text delta out of order")
    else .ok (if ty = "input_json_delta" then st.args key s else st.grow key s)
  | none => bad

/-- One event (`Anthropic.step`). -/
def anthropic (st : St) (e : Json) : Step :=
  match e.getStr "type" with
  | some "error" => .error (Fail.inBand Anthropic.classify e)
  | some "message_start" =>
    .ok (anthropicMeter { st with usage := anthropicUsage st.usage (e.path ["message", "usage"]) } (e.path ["message", "usage"]), [])
  | some "content_block_start" =>
    match e.getNat "index", (e.field? "content_block").bind Anthropic.responseBlock with
    | some i, some b =>
      if i = st.opened then
        let x := Anthropic.part (tag st) b
        let native := match b with
          | .raw j => j.compact
          | _ => ""
        .ok (st.addCall (toString i) st.parts.size x "" native)
      else .error (.malformed "a content block out of order")
    | _, _ => .error (.malformed "content_block_start")
  | some "content_block_delta" =>
    match e.getNat "index", e.field? "delta" with
    | some i, some d =>
      match st.block (toString i) with
      | some b =>
        match st.part b.position with
        | some x => anthropicDelta st (toString i) b x d
        | none => .error (.malformed "content_block_delta")
      | none => .error (.malformed "content_block_delta")
    | _, _ => .error (.malformed "content_block_delta")
  | some "message_delta" =>
    let st := anthropicMeter { st with usage := anthropicUsage st.usage (e.field? "usage") } (e.field? "usage")
    match (e.field? "delta").bind (·.getStr "stop_reason") with
    | some r =>
      let code := match e.path ["delta", "stop_details"] with
        | some dt => (dt.field? "category").bind str?
        | none => st.refusal.bind (·.2)
      .ok ({ st with stop := some (Anthropic.stopReason r),
                     refusal := if r = "refusal" then some (.policy, code) else none }, [])
    | none => .ok (st, [])
  | some "content_block_stop" =>
    match e.getNat "index" with
    | some i => .ok (st.endBlock (toString i), [])
    | none => .ok (st, [])
  | some "message_stop" => .ok ({ st with finished := true }, [])
  | _ => .ok (st, [])

/-- `Anthropic.assemble` then `decode`: interrupted without message_stop; a refusal; malformed
without a stop reason. -/
def anthropicEnd (st : St) : Except Fail Reply :=
  if !st.finished then .error .interrupted else
  match st.refusal with
  | some (why, code) => .ok (.refused why code)
  | none =>
    match st.stop with
    | none => .error (.malformed "a message without content and stop_reason")
    | some sr => .ok (.turn ⟨.assistant, st.closeCalls.turnParts⟩ sr st.usage)

/-! ## Gemini (SSE of GenerateContentResponse chunks) -/

/-- An empty text that is not a thought and has no signature: `GPart.carriesNothing`, as a part. -/
def nothing (x : Part) : Bool := decide (x.common = .text "") && x.sealed.isNone

/-- Whether a part (the last so far) is joined by a text of kind `thought` (`Gemini.join`): a text
of the same kind without signature. -/
def joinable (x : Part) (thought : Bool) : Bool :=
  match x.common, x.sealed with
  | .text _, none => !thought
  | .reasoning _, some s => thought && s.payload == ""
  | _, _ => false

def textOf (x : Part) : String :=
  match x.common with
  | .text s | .reasoning s => s
  | _ => ""

/-- One part of a chunk; `first`: the chunk's first part, which may join the last part so far. -/
def geminiPart (st : St) (first : Bool) (g : Gemini.GPart) : St × List Delta :=
  let joined : Option (St × List Delta) :=
    match first, st.part (st.parts.size - 1), g with
    | true, some x, ⟨.text b, th, sig⟩ =>
      if joinable x th && st.parts.size > 0 then
        some (st.setPart (st.parts.size - 1) (Gemini.neutral (tag st) ⟨.text (textOf x ++ b), th, sig⟩),
              if th then [.reasoning b] else [.text b])
      else none
    | _, _, _ => none
  match joined with
  | some r => r
  | none =>
    let x := Gemini.neutral (tag st) g
    let args := match g.data with
      | .call _ a _ => (Json.obj a).compact
      | _ => ""
    st.addWhole (st.turnParts.filter (!nothing ·)).length x args

def geminiParts (st : St) (first : Bool) : List Gemini.GPart → St × List Delta
  | [] => (st, [])
  | g :: gs =>
    let (st, ds) := geminiPart st first g
    let (st, ds') := geminiParts st false gs
    (st, ds ++ ds')

/-- The images among a chunk's parts added to the metering members so far: each `inlineData` part of
an `image/` type, without its data, as `Billing.images` counts them in the body the stream adds up
to (`candidates[0].content.parts`). -/
def geminiImages (st : St) (ps : List Gemini.GPart) : St :=
  let new := ps.filterMap fun g => match g.data with
    | .inline m _ => if m.startsWith "image/" then some (objOf [("inlineData", objOf [("mimeType", .str m)])]) else none
    | _ => none
  if new.isEmpty then st else
  let old := (((st.reported.get? "candidates").bind items?).bind List.head?).bind (·.path ["content", "parts"])
  st.meter "candidates" (arrOf [objOf [("content", objOf [("parts", arrOf (((old.bind items?).getD []) ++ new))])]])

/-- One chunk (`Gemini.step`): an error; the first blockReason (a refusal, and the stream is
complete); the last usageMetadata; the first candidate's parts, its finishReason (the stop, a
refusal when it is one; the stream is then complete). The first refusal reported decides. -/
def gemini (st : St) (e : Json) : Step :=
  if (e.field? "error").isSome then .error (Fail.inBand Gemini.classify e) else
  let st := match Gemini.blockReason e with
    | some b => { st with refusal := st.refusal.or (some (Gemini.blockClass b, some b)), finished := true }
    | none => st
  let st := match Gemini.blockReason e with
    | some b => if (st.reported.get? "promptFeedback").isSome then st
                else st.meter "promptFeedback" (objOf [("blockReason", .str b)])
    | none => st
  let st := match e.field? "usageMetadata" with
    | some u => { st.meter "usageMetadata" u with usage := Gemini.usage (objOf [("usageMetadata", u)]) }
    | none => st
  match (e.field? "candidates").bind items? with
  | some (cand :: _) =>
    match Gemini.candidateParts cand with
    | some ps =>
      let (st, ds) := geminiParts (geminiImages st ps) true ps
      match cand.getStr "finishReason" with
      | some fr =>
        .ok ({ st with stop := some (Gemini.stopReason false fr), finished := true,
                       refusal := st.refusal.or ((Gemini.refusal fr).map (·, some fr)) }, ds)
      | none => .ok (st, ds)
    | none => .error (.malformed "a candidate's parts")
  | _ => .ok (st, [])

/-- `Gemini.assemble` then `decode`: parts that carry nothing left out; STOP with a call is
toolUse. -/
def geminiEnd (st : St) : Except Fail Reply :=
  if !st.finished then .error .interrupted else
  match st.refusal with
  | some (why, code) => .ok (.refused why code)
  | none =>
    let ps := st.turnParts.filter (!nothing ·)
    let sr := match st.stop with
      | some .endTurn => if ps.any Part.isCall then .toolUse else .endTurn
      | some s => s
      | none => .other
    .ok (.turn ⟨.assistant, ps⟩ sr st.usage)

/-! ## OpenAI Responses (SSE) -/

/-- The members of a whole Responses response that metering reads, without content: its usage, and
the type of each output item `charge` counts (images, server-side tool calls). -/
def responsesMeter (r : Json) : Json.Members :=
  let counted := ["image_generation_call", "web_search_call", "file_search_call", "code_interpreter_call"]
  let outs := ((r.getArr "output").getD []).filter fun o => counted.contains ((o.getStr "type").getD "")
  Json.Members.ofList (((r.field? "usage").map fun u => ("usage", u)).toList
    ++ (if outs.isEmpty then [] else [("output", arrOf (outs.map fun o => objOf [("type", (o.field? "type").getD .null)]))]))

/-- What the client was shown of output item `it` at output index `i` agrees with the item as
`response.output_item.done` repeats it whole: of a message, the text shown since the item was added
(the part of block `text`) is the start of the item's text; of a function_call, the call shown at
that index (block `i`) has the item's `call_id` and `name`, and the arguments shown, if any, fit the
item's arguments as a client reads them back (`Client.argsFit`). An item of another type, or one
nothing was shown of, agrees. -/
def itemAgrees (st : St) (i : Nat) (it : Json) : Bool :=
  match it.getStr "type" with
  | some "message" =>
    match st.block "text" with
    | some b =>
      match st.part b.position with
      | some ⟨.text t, _, _⟩ => (chars t).isPrefixOf (chars (Responses.texts "" (it.field? "content")))
      | _ => true
    | none => true
  | some "function_call" =>
    match st.block (toString i) with
    | some b =>
      match b.toolIndex with
      | some k =>
        match st.calls[k]? with
        | some sc =>
          (it.getStr "call_id").all (· == sc.id) && (it.getStr "name").all (· == sc.name) &&
            (b.arguments == "" ||
              (it.getStr "arguments").all fun a => Client.argsFit b.arguments (argsObject a))
        | none => true
      | none => true
    | none => true
  | _ => true

/-- One event. Before the first end event: a function_call item added starts a call (block: its
output index; a call still open at that index keeps its block under another key, `retire`), output
text is added to the turn's text, reasoning text and summary deltas are shown; the parts so far are
the parts shown. The first of response.completed, response.incomplete, response.failed is the whole
response, read as `decode` reads it: its parts follow those shown, from the position block
`response` names (`boundary`); an error event before it is an error of the same model; nothing after
it is read (`Responses.assemble`). -/
def responses (st : St) (e : Json) : Step :=
  if st.finished then .ok (st, []) else
  let i := (e.getNat "output_index").getD 0
  let delta := (e.getStr "delta").getD ""
  match e.getStr "type" with
  | some "response.output_item.added" =>
    let it := (e.field? "item").getD .null
    if it.getStr "type" = some "function_call" then
      .ok ((st.retire (toString i)).addCall (toString i) i ⟨.toolCall ((it.getStr "call_id").getD "") ((it.getStr "name").getD "") .nil, none, false⟩
        ((it.getStr "arguments").getD ""))
    else if it.getStr "type" = some "message" then .ok (st.dropBlock "text", [])
    else .ok (st, [])
  | some "response.output_item.done" =>
    if itemAgrees st i ((e.field? "item").getD .null) then .ok (st, [])
    else .error (.malformed "a stream whose events do not add up as they arrive")
  | some "response.function_call_arguments.delta" => .ok (st.args (toString i) delta)
  | some "response.output_text.delta" => .ok (st.text delta)
  | some "response.reasoning_text.delta" | some "response.reasoning_summary_text.delta" => .ok (st, [.reasoning delta])
  | some "response.completed" | some "response.incomplete" | some "response.failed" =>
    let r := (e.field? "response").getD .null
    let st := { st with reported := responsesMeter r }
    match Responses.decode st.setup.profile.module (stripEnvelope r) with
    | .ok (.turn t sr u) =>
      .ok ({ st.setBlock ⟨"response", st.parts.size, "", "", none⟩ with
               parts := st.parts ++ t.parts.toArray.map (keepPart st), stop := some sr, usage := u, finished := true }, [])
    | .ok (.refused why code) => .ok ({ st with refusal := some (why, code), finished := true }, [])
    | .error f => .error f
  | some "error" => .error (Fail.inBand Responses.classify e)
  | _ => .ok (st, [])

/-- What was shown agrees with turn `t`, the final response as read: no more calls were shown than
it has, the text shown is the start of its text, and each call shown is its call at that index: the
same id and name as the provider gave them, and arguments shown, if any, that fit its arguments as a
client reads them back (`Client.argsFit`). -/
def shownAgree (st : St) (t : Turn) : Bool :=
  let calls := Client.calls t
  let shown := chars (String.join (st.shownParts.filterMap fun x => match x.common with
    | .text s => some s
    | _ => none))
  decide (st.calls.size ≤ calls.length) && shown.isPrefixOf (chars (Client.content t)) &&
    (List.range st.calls.size).all fun i =>
      match st.calls[i]?, calls[i]? with
      | some sc, some (id, n, a) =>
        sc.id == id && sc.name == n &&
          (!sc.argsShown ||
            match st.blocks.find? (·.toolIndex == some i) with
            | some b => Client.argsFit b.arguments a
            | none => true)
      | _, _ => true

/-- The reply of a finished stream: its refusal, or the final response's parts (`turnParts` after
`boundary`); malformed when it contradicts what was shown (`shownAgree`). -/
def responsesEnd (st : St) : Except Fail Reply :=
  if !st.finished then .error .interrupted else
  match st.refusal with
  | some (why, code) => .ok (.refused why code)
  | none =>
    let t : Turn := ⟨.assistant, st.turnParts.drop st.boundary⟩
    if shownAgree st t then .ok (.turn t (st.stop.getD .endTurn) st.usage)
    else .error (.malformed "a stream whose events do not add up as they arrive")

/-! ## Bedrock Converse (AWS event-stream) -/

/-- A delta starting block `key` (`Converse.SBlock.add` on none). -/
def converseNew (st : St) (key : String) (dl : Json) : Step :=
  match dl.getStr "text", dl.field? "reasoningContent" with
  | some t, _ => .ok (st.add key ⟨.text t, none, false⟩)
  | none, some rc =>
    match rc.getStr "text", rc.getStr "signature", rc.getStr "redactedContent" with
    | some t, _, _ => .ok (st.add key ⟨.reasoning t, some ⟨tag st, "s"⟩, false⟩)
    | none, some g, _ => .ok (st.add key ⟨.reasoning "", some ⟨tag st, "s" ++ g⟩, false⟩)
    | none, none, some r => .ok (st.add key ⟨.artifact, some ⟨tag st, "r" ++ r⟩, false⟩)
    | none, none, none => .error (.malformed "contentBlockDelta")
  | none, none => .error (.malformed "contentBlockDelta")

/-- A delta on block `key` (`Converse.SBlock.add`): text to a text block, input to a tool use,
text or signature to reasoning, redacted content to redacted content; anything else malformed. -/
def converseAdd (st : St) (key : String) (dl : Json) : Step :=
  let bad : Step := .error (.malformed "contentBlockDelta")
  let rc := dl.field? "reasoningContent"
  match st.block key with
  | none => bad
  | some b =>
    match st.part b.position with
    | none => bad
    | some x =>
      match x.common with
      | .text _ => match dl.getStr "text" with
        | some t =>
          if t ≠ "" ∧ st.textAfter b.position then .error (.malformed "a text delta out of order")
          else .ok (st.grow key t)
        | none => bad
      | .toolCall .. => match (dl.field? "toolUse").bind (·.getStr "input") with
        | some f => .ok (st.args key f)
        | none => bad
      | .reasoning _ => match rc.bind (·.getStr "text"), rc.bind (·.getStr "signature") with
        | some t, _ => .ok (st.grow key t)
        | none, some g => .ok (st.reseal key (· ++ g), [])
        | none, none => bad
      | _ => match rc.bind (·.getStr "redactedContent") with
        | some r => .ok (st.reseal key (· ++ r), [])
        | none => bad

/-- One event `{eventType: payload}` (`Converse.step`); contentBlockStop closes its block
(`endBlock`). -/
def converse (st : St) (e : Json) : Step :=
  match e.field? "contentBlockStop" with
  | some s =>
    match s.getNat "contentBlockIndex" with
    | some i => .ok (st.endBlock (toString i), [])
    | none => .ok (st, [])
  | none =>
  match e.field? "contentBlockStart", e.field? "contentBlockDelta", e.field? "messageStop", e.field? "metadata" with
  | some s, _, _, _ =>
    match s.getNat "contentBlockIndex", s.path ["start", "toolUse"] with
    | some i, some u =>
      match u.getStr "toolUseId", u.getStr "name" with
      | some id, some n =>
        if i = st.opened then .ok (st.addCall (toString i) st.parts.size ⟨.toolCall id n .nil, none, false⟩ "")
        else .error (.malformed "a content block out of order")
      | _, _ => .error (.malformed "contentBlockStart")
    | _, _ => .ok (st, [])
  | none, some d, _, _ =>
    match d.getNat "contentBlockIndex", d.field? "delta" with
    | some i, some dl =>
      if i < st.opened then converseAdd st (toString i) dl
      else if i = st.opened then converseNew st (toString i) dl
      else .error (.malformed "a content block out of order")
    | _, _ => .error (.malformed "contentBlockDelta")
  | none, none, some m, _ =>
    let sr := (m.getStr "stopReason").getD ""
    .ok ({ st with stop := some (Converse.stopReason sr), finished := true,
                   refusal := if sr = "guardrail_intervened" ∨ sr = "content_filtered" then some (.policy, some sr) else none }, [])
  | none, none, none, some m =>
    match m.field? "usage" with
    | some u => .ok ({ st.meter "usage" u with usage := Converse.usage (objOf [("usage", u)]) }, [])
    | none => .ok (st, [])
  | none, none, none, none => .ok (st, [])

def converseEnd (st : St) : Except Fail Reply :=
  if !st.finished then .error .interrupted else
  match st.refusal with
  | some (why, code) => .ok (.refused why code)
  | none => .ok (.turn ⟨.assistant, st.closeCalls.turnParts⟩ (st.stop.getD .other) st.usage)

/-! ## Chat completions dialects and Mistral (SSE) -/

/-- A tool call fragment (`Chat.addCall`): the next index starts a call, shown with its id and name;
id and name are set when given again, argument fragments appended; any other index is malformed. -/
def chatCall (acc : St × List Delta) (d : Json) : Option (St × List Delta) := do
  let (st, ds) := acc
  let i ← d.getNat "index"
  let fn := (d.field? "function").getD (objOf [])
  let key := "call" ++ toString i
  let frag := (fn.getStr "arguments").getD ""
  match st.block key with
  | some b =>
    let st := match st.part b.position with
      | some x => st.setPart b.position (match x.common with
        | .toolCall id n a => { x with common := .toolCall ((d.getStr "id").getD id) ((fn.getStr "name").getD n) a }
        | _ => x)
      | none => st
    let (st, ds') := st.args key frag
    pure (st, ds ++ ds')
  | none =>
    if i = st.toolCalls then
      let (st, ds') := st.addCall key st.parts.size
        ⟨.toolCall ((d.getStr "id").getD "") ((fn.getStr "name").getD "") .nil, none, false⟩ frag
      pure (st, ds ++ ds')
    else none

/-- One chunk (`Chat.step`): `[DONE]` ends the stream; an error; the last usage; the first choice's
finish_reason (content_filter is a refusal) and delta: the dialect's reasoning (`Chat.reasoningAndText`:
reasoning_content, reasoning, reasoning with reasoning_details as the seal, reasoning_content with
encrypted_content as the seal, `<think>` in the content, Mistral thinking chunks), the content, a
refusal, tool call fragments; a chat dialect's choice `logprobs`. -/
def chat (st : St) (e : Json) : Step :=
  if e = .str "[DONE]" then .ok ({ st with finished := true }, []) else
  if (e.getObj "error").isSome then .error (Fail.inBand Chat.classify e) else
  let st := match e.getObj "usage" with
    | some u => { st.meter "usage" (.obj u) with usage := Chat.usage (objOf [("usage", .obj u)]) }
    | none => st
  match (e.getArr "choices").bind List.head? with
  | none => .ok (st, [])
  | some ch =>
    let st := match ch.getStr "finish_reason" with
      | some fr =>
        let why : Option (RefusalReason × Option String) :=
          if fr = "content_filter" then some (.policy, some "content_filter")
          else if (st.block "refusal").isSome then some (.policy, none) else none
        { st with stop := some (Chat.stopReason fr), refusal := why }
      | none => st
    match ch.field? "delta" with
    | none => .ok (st, [])
    | some d =>
      let (th, tx) := match d.getArr "content" with
        | some cs => Chat.chunks cs
        | none => ("", (d.getStr "content").getD "")
      let str := fun (k : String) => (d.getStr k).getD ""
      let details := String.join (((d.getArr "reasoning_details").getD []).map fun j => "," ++ j.compact)
      let (st, ds1) := match Chat.flavor st.setup.profile.module with
        | .dialect .reasoningContent _ => st.reason (str "reasoning_content") ""
        | .dialect .reasoning _ => st.reason (str "reasoning") ""
        | .dialect .reasoningDetails _ => st.reason (str "reasoning") details
        | .dialect .encryptedOnMessage _ => st.reason (str "reasoning_content") (str "encrypted_content")
        | .mistral => st.reason th ""
        | _ => (st, [])
      let (st, ds2) := match Chat.flavor st.setup.profile.module with
        | .dialect .think _ => st.thinkText tx
        | _ => st.text tx
      let st := if str "refusal" = "" then st else
        { st.setBlock ⟨"refusal", 0, "", "", none⟩ with refusal := st.refusal.or (some (.policy, none)) }
      let lp : List Delta := match st.setup.profile.module, ch.field? "logprobs" with
        | .chat _ _, some j => if j = .null then [] else [.logprobs j]
        | _, _ => []
      match ((d.getArr "tool_calls").getD []).foldlM chatCall (st, []) with
      | some (st, ds3) => .ok (st, ds1 ++ ds2 ++ ds3 ++ lp)
      | none => .error (.malformed "a tool call delta")

/-- The text parts of `ps` joined into the first of them, in its place: a chat dialect's or Ollama's
answer has one text, which a stream splits at a tool call (`grow`). -/
def joinTexts (ps : List Part) : List Part :=
  ps.foldl (fun acc x =>
    if x.isText && acc.any Part.isText then acc.map fun y => if y.isText then y.grow (textOf x) else y
    else acc ++ [x]) []

/-- `Chat.assemble` then `decode`: interrupted without `[DONE]`; a refusal; the reasoning
(reasoning_details: only when some came, as their JSON array), the text, the calls, in that order. -/
def chatEnd (st : St) : Except Fail Reply :=
  if !st.finished then .error .interrupted else
  match st.refusal with
  | some (why, code) => .ok (.refused why code)
  | none =>
    let st := st.closeCalls
    let ps := st.turnParts
    let rs := (ps.filter Part.isReasoning).filterMap fun x =>
      match Chat.flavor st.setup.profile.module with
      | .dialect .reasoningDetails _ =>
        if x.payload = "" then some x
        else some { x with sealed := x.sealed.map fun s => { s with payload := "[" ++ strOf (x.payload.toList.drop 1) ++ "]" } }
      | _ => some x
    let all := rs ++ joinTexts (ps.filter Part.isText) ++ ps.filter Part.isCall
    .ok (.turn ⟨.assistant, all⟩ (st.stop.getD (Chat.stopReason "")) st.usage)

/-! ## Cohere (SSE) -/

/-- One event (`Cohere.step`): content-start opens a thinking or text item (block `content`, the
last one), content-delta adds to it, tool-plan-delta to the plan, tool-call-start starts a call,
tool-call-delta adds to the last call; message-end gives the finish reason (ERROR_TOXIC a refusal)
and the usage, and completes the stream. -/
def cohere (st : St) (e : Json) : Step :=
  let c := (e.path ["delta", "message", "content"]).getD (objOf [])
  let tc := (e.path ["delta", "message", "tool_calls"]).getD (objOf [])
  let tcStr := fun (p : List String) => ((tc.path p).bind str?).getD ""
  match e.getStr "type" with
  | some "content-start" =>
    let x : Part := match c.getStr "thinking" with
      | some s => ⟨.reasoning s, some ⟨tag st, "t"⟩, false⟩
      | none => ⟨.text ((c.getStr "text").getD ""), none, false⟩
    .ok ((st.setBlock ⟨"content", st.parts.size, "", "", none⟩).push x, shown x (textOf x))
  | some "content-delta" =>
    match st.block "content" with
    | some b =>
      let kind := match st.part b.position with
        | some ⟨.reasoning _, _, _⟩ => "thinking"
        | _ => "text"
      let s := (c.getStr kind).getD ""
      if kind = "text" ∧ s ≠ "" ∧ st.textAfter b.position then .error (.malformed "a text delta out of order")
      else .ok (st.grow "content" s)
    | none => .error (.malformed "content-delta before content-start")
  | some "tool-plan-delta" =>
    let s := ((e.path ["delta", "message", "tool_plan"]).bind str?).getD ""
    if s = "" then .ok (st, []) else
    match st.block "plan" with
    | some _ => .ok (st.grow "plan" s)
    | none => .ok (st.add "plan" ⟨.reasoning s, some ⟨tag st, "p"⟩, false⟩)
  | some "tool-call-start" =>
    .ok (st.addCall ("call" ++ toString st.toolCalls) st.parts.size
      ⟨.toolCall ((tc.getStr "id").getD "") (tcStr ["function", "name"]) .nil, none, false⟩ (tcStr ["function", "arguments"]))
  | some "tool-call-delta" =>
    if st.toolCalls = 0 then .error (.malformed "tool-call-delta before tool-call-start")
    else .ok (st.args ("call" ++ toString (st.toolCalls - 1)) (tcStr ["function", "arguments"]))
  | some "message-end" =>
    let fr := ((e.path ["delta", "finish_reason"]).bind str?).getD ""
    .ok ({ st with stop := some (Cohere.stopReason false fr), finished := true,
                   refusal := if fr = "ERROR_TOXIC" then some (.policy, some fr) else none,
                   usage := match e.path ["delta", "usage"] with
                     | some u => Cohere.usage (objOf [("usage", u)])
                     | none => Usage.none,
                   reported := match e.path ["delta", "usage"] with
                     | some u => ((setMember "usage" u (.obj st.reported)).members?).getD .nil
                     | none => st.reported }, [])
  | _ => .ok (st, [])

/-- `Cohere.assemble` then `decode`: the content items in order, the plan, the calls. -/
def cohereEnd (st : St) : Except Fail Reply :=
  if !st.finished then .error .interrupted else
  match st.refusal with
  | some (why, code) => .ok (.refused why code)
  | none =>
    let st := st.closeCalls
    let ps := st.turnParts
    let all := ps.filter (fun x => x.isText || (x.isReasoning && x.payload == "t"))
      ++ ps.filter (fun x => x.isReasoning && x.payload == "p") ++ ps.filter Part.isCall
    let sr := match st.stop with
      | some .endTurn => if all.any Part.isCall then .toolUse else .endTurn
      | some s => s
      | none => .other
    .ok (.turn ⟨.assistant, all⟩ sr st.usage)

/-! ## Ollama (NDJSON) -/

/-- A complete tool call of a line, shown whole. -/
def ollamaCall (acc : St × List Delta) (tc : Json) : Option (St × List Delta) := do
  let (st, ds) := acc
  let fn ← tc.field? "function"
  let n ← fn.getStr "name"
  let a ← fn.getObj "arguments"
  let (st, ds') := st.addCall ("call" ++ toString st.toolCalls) st.parts.size ⟨.toolCall "" n a, none, false⟩ (Json.obj a).compact
  pure (st, ds ++ ds')

/-- One line (`Ollama.step`): an error; the message's thinking, content and tool calls; `done: true`
completes the stream with done_reason and the eval counts. -/
def ollama (st : St) (e : Json) : Step :=
  if (e.getStr "error").isSome then .error (Fail.inBand Ollama.classify e) else
  let m := (e.field? "message").getD (objOf [])
  let (st, ds1) := st.reason ((m.getStr "thinking").getD "") ""
  let (st, ds2) := st.text ((m.getStr "content").getD "")
  match ((m.getArr "tool_calls").getD []).foldlM ollamaCall (st, []) with
  | none => .error (.malformed "a tool call")
  | some (st, ds3) =>
    let st := if e.getBool "done" = some true then
        { st with finished := true,
                  stop := some (match e.getStr "done_reason" with
                    | some "length" => .maxTokens
                    | some "stop" => .endTurn
                    | _ => .other),
                  usage := ⟨e.getNat "prompt_eval_count", e.getNat "eval_count", none, none⟩,
                  reported := Json.Members.ofList (["prompt_eval_count", "eval_count"].filterMap fun k =>
                    (e.field? k).map fun v => (k, v)) }
      else st
    .ok (st, ds1 ++ ds2 ++ ds3)

def ollamaEnd (st : St) : Except Fail Reply :=
  if !st.finished then .error .interrupted else
  let all := joinTexts st.turnParts
  let sr := match st.stop with
    | some .maxTokens => .maxTokens
    | s => if all.any Part.isCall then .toolUse else s.getD .other
  .ok (.turn ⟨.assistant, all⟩ sr st.usage)

/-! ## Every module -/

/-- One event of the stream, by the module. -/
def event (st : St) (e : Json) : Step :=
  match st.setup.profile.module with
  | .anthropic _ => anthropic st e
  | .gemini _ => gemini st e
  | .geminiInteractions => .error (.malformed "Interactions streams are read whole")
  | .responses _ => responses st e
  | .bedrockConverse => converse st e
  | .chat _ _ | .mistral => chat st e
  | .cohere => cohere st e
  | .ollama => ollama st e

/-- The reply the stream adds up to (its parts as the module decodes them, not yet finished by
the gateway), or why it is none. -/
def conclude (st : St) : Except Fail Reply :=
  match st.setup.profile.module with
  | .anthropic _ => anthropicEnd st
  | .gemini _ => geminiEnd st
  | .geminiInteractions => .error (.malformed "Interactions streams are read whole")
  | .responses _ => responsesEnd st
  | .bedrockConverse => converseEnd st
  | .chat _ _ | .mistral => chatEnd st
  | .cohere => cohereEnd st
  | .ollama => ollamaEnd st

end Spec.Stream
