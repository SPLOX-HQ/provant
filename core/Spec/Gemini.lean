import Spec.Wire
/-
Gemini generateContent.

Sources (the provider specification; trusted to be what the provider does, docs/DESIGN.md):
  https://aistudio.google.com/docs/thought-signatures.md
  https://aistudio.google.com/docs/thinking.md
  https://aistudio.google.com/docs/function-calling.md
  https://cloud.google.com/vertex-ai/generative-ai/docs/thought-signatures
  https://aistudio.google.com/docs/api-errors.md
  https://cloud.google.com/vertex-ai/generative-ai/docs/thinking
AI Studio and Vertex are two envelopes of one proto (`GeminiHost`): the same body under the same
path `/models/{model}:generateContent` (`:streamGenerateContent?alt=sse`), relative to each one's
base URL, which is the glue's.
-/
namespace Spec.Gemini
open Json

/-- What a part holds. -/
inductive Data where
  | text (s : String)
  | inline (mimeType data : String)
  | file (mimeType uri : String)
  | call (name : String) (args : Json.Members) (id : Option String)
  | response (name : String) (response : Json.Members) (id : Option String)
  deriving DecidableEq

/-- A part: what it holds, whether it is a thought (`thought: true`, text only), and its
thoughtSignature. -/
structure GPart where
  data : Data
  thought : Bool
  signature : Option String
  deriving DecidableEq

/-- A content: role `user` or `model` (`assistant` here), and its parts. -/
structure Content where
  role : Role
  parts : List GPart
  deriving DecidableEq

/-- A request. `level` is generationConfig.thinkingConfig.thinking_level, which current models
require; `strict` asks for function-calling mode VALIDATED, `textOnly` for text answers only.
There is no system role: a mid-conversation system turn travels inside a user content. -/
structure Request where
  system : List String
  thoughts : Bool
  tools : List Tool
  contents : List Content
  toolChoice : ToolChoice
  strict : Bool
  maxTokens : Option Nat
  textOnly : Bool
  level : String
  /-- The client's settings, for the generationConfig members. -/
  settings : Settings
  deriving DecidableEq

def GPart.isCall (x : GPart) : Bool := match x.data with | .call .. => true | _ => false
def GPart.isResponse (x : GPart) : Bool := match x.data with | .response .. => true | _ => false
def GPart.isText (x : GPart) : Bool := match x.data with | .text _ => !x.thought | _ => false

/-! ## A valid request -/

/-- Roles are user and model only. functionResponse only in a user content; functionCall and
thoughts only in a model content. -/
def placed (m : Content) : Bool :=
  match m.role with
  | .user => m.parts.all fun x => !x.thought && !x.isCall
  | .assistant => m.parts.all fun x => !x.isResponse
  | .system _ => false

/-- The current turn: the contents after the last user content with text. -/
def currentTurn (cs : List Content) : List Content :=
  (cs.reverse.takeWhile fun m => !(m.role == .user && m.parts.any GPart.isText)).reverse

/-- The first functionCall of a step carries a signature. -/
def callSigned (parts : List GPart) : Bool :=
  match parts.find? GPart.isCall with
  | some x => x.signature.isSome
  | none => true

/-- A valid request: at least one content, none empty, every part where its role allows it, and
in the current turn the first functionCall of every model content signed (else 400). -/
def Valid (r : Request) : Bool :=
  !r.contents.isEmpty
    && r.contents.all (fun m => !m.parts.isEmpty && placed m)
    && (currentTurn r.contents).all (fun m => callSigned m.parts)

/-! ## The wire form -/

def idMember : Option String → List (String × Json)
  | some i => [("id", .str i)]
  | none => []

def dataMember : Data → String × Json
  | .text s => ("text", .str s)
  | .inline m d => ("inlineData", objOf [("mimeType", .str m), ("data", .str d)])
  | .file m u => ("fileData", objOf [("mimeType", .str m), ("fileUri", .str u)])
  | .call n a id => ("functionCall", objOf ([("name", .str n), ("args", .obj a)] ++ idMember id))
  | .response n r id => ("functionResponse", objOf ([("name", .str n), ("response", .obj r)] ++ idMember id))

def GPart.json (x : GPart) : Json :=
  objOf ([dataMember x.data]
    ++ (if x.thought then [("thought", .bool true)] else [])
    ++ (match x.signature with | some g => [("thoughtSignature", .str g)] | none => []))

def contentJson (m : Content) : Json :=
  objOf [("role", .str (if m.role == .assistant then "model" else "user")),
         ("parts", arrOf (m.parts.map GPart.json))]

/-- A function declaration, keys in snake_case and in this order. -/
def toolJson (t : Tool) : Json :=
  objOf [("description", .str t.description), ("name", .str t.name),
         ("parameters_json_schema", t.inputSchema)]

/-- Function-calling mode: auto is VALIDATED when strict, else AUTO. -/
def choiceJson (strict : Bool) : ToolChoice → Json
  | .auto => objOf [("mode", .str (if strict then "VALIDATED" else "AUTO"))]
  | .none => objOf [("mode", .str "NONE")]
  | .required => objOf [("mode", .str "ANY")]
  | .named n => objOf [("mode", .str "ANY"), ("allowedFunctionNames", arrOf [.str n])]

/-- The body. Members in cache prefix order first (systemInstruction, tools, contents), then the
settings. Streaming is chosen by the endpoint, not the body. systemInstruction carries
`"role":"user"` after its parts.

One rule for generationConfig: inside it and inside thinkingConfig, members in ascending key order
and only those that are set; generationConfig's own keys in camelCase (`maxOutputTokens`,
`responseModalities`, `thinkingConfig`), thinkingConfig's in snake_case (`include_thoughts`,
`thinking_level`). maxOutputTokens only when a limit is given; responseModalities `["TEXT"]` only
when text only is asked; thinkingConfig unless the level's name is empty, with
`include_thoughts: true` only when thoughts are asked for (effort other than none): at effort none
the profile's lowest level is sent alone, for models that cannot turn thinking off.

In the same ascending order, each only when the client gave it
(https://ai.google.dev/api/generate-content#generationconfig): `candidateCount` (`n`),
`frequencyPenalty`, `presencePenalty`, `responseJsonSchema` (the schema of a `json_schema`
response_format), `responseMimeType` `application/json` (a JSON response_format), `seed`,
`stopSequences` (`stop`), `temperature`, `topP`. -/
def Request.json (r : Request) : Json :=
  let s := r.settings
  let opt := fun (k : String) (v : Option Json) => (v.map fun j => (k, j)).toList
  objOf ((if r.system.isEmpty then [] else
            [("systemInstruction", objOf [("parts", arrOf (r.system.map fun s => objOf [("text", .str s)])),
                                           ("role", .str "user")])])
    ++ (if r.tools.isEmpty then [] else
          [("tools", arrOf [objOf [("functionDeclarations", arrOf (r.tools.map toolJson))]])])
    ++ [("contents", arrOf (r.contents.map contentJson))]
    ++ (if r.tools.isEmpty then [] else
          [("toolConfig", objOf [("functionCallingConfig", choiceJson r.strict r.toolChoice)])])
    ++ [("generationConfig", objOf (
          opt "candidateCount" (s.n.map nat)
          ++ opt "frequencyPenalty" (s.frequencyPenalty.map dec)
          ++ (match r.maxTokens with | some n => [("maxOutputTokens", nat n)] | none => [])
          ++ opt "presencePenalty" (s.presencePenalty.map dec)
          ++ opt "responseJsonSchema" (if jsonFormat s = some "json_schema" then formatSchema s else none)
          ++ opt "responseMimeType" ((jsonFormat s).map fun _ => .str "application/json")
          ++ (if r.textOnly then [("responseModalities", arrOf [.str "TEXT"])] else [])
          ++ opt "seed" (s.seed.map fun n => Json.num n 0)
          ++ (if s.stopSequences.isEmpty then [] else [("stopSequences", arrOf (s.stopSequences.map Json.str))])
          ++ opt "temperature" (s.temperature.map dec)
          ++ (if r.level = "" then [] else
                [("thinkingConfig", objOf ((if r.thoughts then [("include_thoughts", .bool true)] else [])
                                        ++ [("thinking_level", .str r.level)]))])
          ++ opt "topP" (s.topP.map dec)))])

/-! ## Seals

Every part of a response that has a signature, is a thought, or is a functionCall is sealed, so
that it goes back to its issuer exactly as it came. The payload is the thoughtSignature (empty when
the part had none); for a functionCall it is `i` or `n` (the call had a native id, or not) followed
by that. -/

/-- The documented signature for a functionCall that Gemini did not issue. -/
def dummySignature : String := "skip_thought_signature_validator"

def hadId (g : String) : Bool := g.toList.head? == some 'i'
def callSignature (g : String) : Option String := nonempty (strOf (g.toList.drop 1))

/-! ## Encode -/

def media : Media → Data
  | .url m u => .file m u
  | .inline m d => .inline m d

/-- The name of the call `id` answers, from the turns before `k` (the latest such call), and the
native id that call was sent with. -/
def callOf (x : Ctx) (k : Nat) (id : String) : Option (String × Option String) :=
  (x.turns.filter (·.1 < k)).reverse.findSome? fun (_, t) =>
    t.parts.reverse.findSome? fun part =>
      match part.common with
      | .toolCall id' n _ =>
        if id' = id then
          some (n, match own part with
            | some g => if hadId g then some id else none
            | none => none)
        else none
      | _ => none

/-- The text of a tool result item when several are joined: a JSON item by its compact text; an
image has none. -/
def itemText : ResultItem → Option String
  | .text s => some s
  | .json v => some v.compact
  | .image _ => none

/-- functionResponse.response of a tool result: the JSON object itself when the content is
exactly one JSON item holding an object (and it is no error); else one member, `return_value`
(`error` for an error result), holding the one text or JSON item, or the texts of several items
joined by newlines (none, an empty string). A result holding an image cannot be written. -/
def responseOf (err : Bool) (items : List ResultItem) : Option Json.Members :=
  let wrap := fun (v : Json) => Json.Members.ofList [(if err then "error" else "return_value", v)]
  match items with
  | [.json (.obj ms)] => some (if err then wrap (.obj ms) else ms)
  | [.json v] => some (wrap v)
  | [.text s] => some (wrap (.str s))
  | _ => (items.mapM itemText).map fun ts => wrap (.str ("\n".intercalate ts))

/-- Part `j` of prepared turn `k` as Gemini parts. A part whose seal may be sent here goes back as
it came: its signature on it, a thought as a thought, a functionCall with its native id if it had
one. Otherwise its common layer is sent (`prepare` already dropped foreign reasoning and artifacts,
or made them text). The first functionCall of the turn has the dummy signature when it has none of
its own: it came from another provider, or the model signed nothing. A tool result is a
functionResponse named after its call (`responseOf`); one holding an image cannot be written. -/
def part (x : Ctx) (k j : Nat) (first : Bool) (y : Part) : Except Reject (List GPart) :=
  let own := own y
  match y.common, own with
  | .text s, _ => pure [⟨.text s, false, own.bind nonempty⟩]
  | .image i, _ => pure [⟨media i, false, own.bind nonempty⟩]
  | .file f _, _ => pure [⟨media f, false, own.bind nonempty⟩]
  | .reasoning s, some g => pure [⟨.text s, true, nonempty g⟩]
  | .reasoning _, none => pure []
  | .artifact, some g => pure [⟨.text "", false, nonempty g⟩]
  | .artifact, none => pure []
  | .toolCall id n a, some g =>
    pure [⟨.call n a (if hadId g then some id else none), false,
      (callSignature g).or (if first then some dummySignature else none)⟩]
  | .toolCall _ n a, none =>
    pure [⟨.call n a none, false, if first then some dummySignature else none⟩]
  | .toolResult id items err, _ =>
    match callOf x k id with
    | none => invalid "a tool result that answers no earlier tool call" (some (.part k j))
    | some (name, nid) =>
      match responseOf err items with
      | some r => pure [⟨.response name r nid, false, none⟩]
      | none => unsupported "an image in a tool result" (some (.part k j))

def isCall (x : Part) : Bool := match x.common with | .toolCall .. => true | _ => false

/-- The parts of turn `k`, in order, one for each part sent; `seen`: a functionCall came before. -/
def parts (x : Ctx) (k : Nat) : Bool → List (Nat × Part) → Except Reject (List GPart)
  | _, [] => pure []
  | seen, (j, y) :: ys => do
    let a ← part x k j (!seen && isCall y) y
    let b ← parts x k (seen || isCall y) ys
    pure (a ++ b)

/-- A mid-conversation system turn, for which this API has no role: each of its text parts as one
part `<system>` ++ text ++ `</system>`. -/
def wrapped (t : Turn) : List GPart :=
  t.parts.filterMap fun x => match x.common with
    | .text s => some ⟨.text ("<system>" ++ s ++ "</system>"), false, none⟩
    | _ => none

/-- Wire only. Keep the last user open and accumulate a run of wrappers in reverse.
An assistant or an index gap (e.g. a dropped assistant) closes both sides. -/
structure Placement where
  nextIndex : Nat := 0
  outRev : List Content := []
  userRev : Option (List GPart) := none
  pendingRev : List GPart := []

def Placement.close (p : Placement) : Except Reject (List Content) :=
  match p.userRev with
  | some ps => pure (⟨.user, (p.pendingRev ++ ps).reverse⟩ :: p.outRev)
  | none => if p.pendingRev.isEmpty then pure p.outRev else
      unsupported "a mid-conversation system message without an adjacent user turn" none

/-- Prefer the existing suffix placement. Only a run with no left user prefixes the
next user. Tool responses pass the run first, so no wrapper splits a call and its
results or appears between parallel results. No other user crosses an instruction. -/
def Placement.push (p : Placement) (m : Content) : Except Reject Placement := do
  match m.role with
  | .system _ => pure { p with pendingRev := m.parts.reverse ++ p.pendingRev }
  | .assistant =>
    let out ← p.close
    pure { nextIndex := p.nextIndex, outRev := m :: out }
  | .user =>
    if m.parts.any GPart.isResponse then
      -- Restore a parallel response group split by a system insert, not unrelated users.
      let prev := p.userRev.getD []
      if !p.pendingRev.isEmpty && prev.head?.any GPart.isResponse then
        pure { p with userRev := some (m.parts.reverse ++ prev) }
      else
        let out ← ({ p with pendingRev := [] } : Placement).close
        pure { p with outRev := out, userRev := some m.parts.reverse }
    else if p.userRev.isNone then
      pure { p with userRev := some (m.parts.reverse ++ p.pendingRev), pendingRev := [] }
    else
      let out ← p.close
      pure { nextIndex := p.nextIndex, outRev := out, userRev := some m.parts.reverse }

/-- Convert parts at their original indices before placing wrappers. A clearing
instruction still requires its exact original left anchor, even when expired. -/
def project (look : Nat → Option Turn) (emit : Nat → List Part → Except Reject (List GPart))
    (ts : List (Nat × Turn)) : Except Reject (List Content) := do
  let lastUser := ts.foldl (fun n e => if e.2.role == .user then e.1 else n) 0
  let p ← ts.foldlM (fun (p : Placement) (k, t) => do
    let p ← if p.nextIndex == k then pure p else do
      let out ← p.close
      pure ({ outRev := out } : Placement)
    let ps ← match t.role with
      | .system ca => do
        if !t.parts.all (·.common.isText) then
          unsupported "a mid-conversation system message that is not text" (some (.turn k))
        if ca.isSome && (k == 0 || !(look (k - 1)).any (·.role == .user)) then
          unsupported "a clearing system message without its original user anchor" (some (.turn k))
        pure (if ca.isSome && k < lastUser then [] else wrapped t)
      | _ => emit k t.parts
    Placement.push { p with nextIndex := k + 1 } ⟨t.role, ps⟩) ({} : Placement)
  pure (← p.close).reverse

/-- The request: one content per user or assistant turn, with mid-conversation text wrapped by
`project`; a content left with no part is not sent. The top system prompt must be text. An output
limit of none sends no maxOutputTokens; Gemini has no switch for parallel tool calls, so
`parallel_tool_calls` false is refused (`uncarried`), as is a response_format other than text or
JSON. The request must be valid (`Valid`). -/
def encode (x : Ctx) : Except Reject NativeRequest := do
  let system ← (indexed x.system).mapM fun (j, y) =>
    match y.common with
    | .text t => pure t
    | _ => unsupported "a top system prompt that is not text" (some (.system j))
  let contents ← Spec.Gemini.project (fun n => x.turns.lookup n)
    (fun k ps => parts x k false (indexed ps)) x.turns
  if x.s.asks "response_format" && (jsonFormat x.s).isNone then refuse "response_format"
  let strict ← globalStrict x.tools true
  let r : Request := ⟨system, x.s.effort != .none, x.tools, contents.filter (!·.parts.isEmpty),
    x.s.toolChoice, strict.getD x.s.strictTools, x.s.maxOutputTokens, x.s.textOnly, x.level, x.s⟩
  if Valid r then
    pure ⟨"/models/" ++ x.p.model ++ (if x.s.stream then ":streamGenerateContent?alt=sse" else ":generateContent"),
          [], r.json⟩
  else invalid "the generateContent request rules (no content, a part its role does not allow, or an unsigned functionCall in the current turn)" none

/-! ## Decode -/

def responseData (j : Json) : Option Data :=
  match j.field? "text", j.field? "inlineData", j.field? "fileData", j.field? "functionCall" with
  | some t, _, _, _ => t.str?.map .text
  | none, some d, _, _ => do pure (.inline (← d.getStr "mimeType") (← d.getStr "data"))
  | none, none, some f, _ => do pure (.file (← f.getStr "mimeType") (← f.getStr "fileUri"))
  | none, none, none, some fc => do
    let args ← match fc.field? "args" with
      | none => some .nil
      | some a => a.members?
    let id ← match fc.field? "id" with
      | none => some none
      | some i => i.str?.map some
    pure (.call (← fc.getStr "name") args id)
  | _, _, _, _ => none

/-- A part of a response: text, a thought (text), inlineData, fileData or functionCall, with an
optional non-empty thoughtSignature (a proto bytes field: an empty one is never written). -/
def responsePart (j : Json) : Option GPart := do
  let thought ← match j.field? "thought" with
    | none => some false
    | some (.bool b) => some b
    | some _ => none
  let signature ← match j.field? "thoughtSignature" with
    | none => some none
    | some (.str g) => if g = "" then none else some (some g)
    | some _ => none
  let data ← responseData j
  match data with
  | .text _ => pure ⟨data, thought, signature⟩
  | _ => if thought then none else pure ⟨data, thought, signature⟩

/-- Media of an `image/` type is an image, any other a file. -/
def attachment (m : Media) : Common :=
  if "image/".toList.isPrefixOf m.mediaType.toList then .image m else .file m none

/-- Part `j` of the response appended as turn `k`, as a neutral part (see Seals). An empty
non-thought text with a signature is nothing but its seal: an artifact. -/
def neutral (tag : Tag) : GPart → Part
  | ⟨.call n a id, _, g⟩ =>
    ⟨.toolCall (id.getD "") n a,
     some ⟨tag, (if id.isSome then "i" else "n") ++ g.getD ""⟩, false⟩
  | ⟨.text s, true, g⟩ => ⟨.reasoning s, some ⟨tag, g.getD ""⟩, false⟩
  | ⟨.text s, false, g⟩ =>
    match g with
    | some g => if s = "" then ⟨.artifact, some ⟨tag, g⟩, false⟩ else ⟨.text s, some ⟨tag, g⟩, false⟩
    | none => ⟨.text s, none, false⟩
  | ⟨.inline m d, _, g⟩ => ⟨attachment (.inline m d), g.map (⟨tag, ·⟩), false⟩
  | ⟨.file m u, _, g⟩ => ⟨attachment (.url m u), g.map (⟨tag, ·⟩), false⟩
  -- never read from a response (`responseData` has no functionResponse); an unsealed artifact,
  -- which the gateway does not keep
  | ⟨.response .., _, _⟩ => ⟨.artifact, none, false⟩

/-- STOP is toolUse when the response calls functions. -/
def stopReason (calls : Bool) : String → StopReason
  | "STOP" => if calls then .toolUse else .endTurn
  | "MAX_TOKENS" => .maxTokens
  | _ => .other

/-- The finishReasons that are refusals, and their class. -/
def refusal : String → Option RefusalReason
  | "SAFETY" | "PROHIBITED_CONTENT" | "BLOCKLIST" | "SPII" => some .policy
  | "RECITATION" => some .recitation
  | _ => none

/-- The class of a promptFeedback.blockReason (a value that is not a string reads as ""). -/
def blockClass : String → RefusalReason
  | "SAFETY" | "BLOCKLIST" | "PROHIBITED_CONTENT" | "IMAGE_SAFETY" => .policy
  | _ => .other

def classify : NativeError → ErrorClass := classifyWith googleTable

def usage (r : Json) : Usage :=
  match r.field? "usageMetadata" with
  | some u => ⟨u.getNat "promptTokenCount", u.getNat "candidatesTokenCount",
               u.getNat "cachedContentTokenCount", u.getNat "thoughtsTokenCount"⟩
  | none => Usage.none

/-- The parts of a candidate; none when its content is malformed. -/
def candidateParts (cand : Json) : Option (List GPart) :=
  match cand.field? "content" with
  | none => some []
  | some ct =>
    match ct.field? "parts" with
    | none => some []
    | some ps => ps.items? >>= (·.mapM responsePart)

/-- promptFeedback.blockReason, if the prompt was blocked (a value that is not a string as ""). -/
def blockReason (r : Json) : Option String :=
  ((r.field? "promptFeedback").bind (·.field? "blockReason")).map fun b => b.str?.getD ""

/-- A part that carries nothing: empty text, not a thought, no signature. It is not kept. -/
def GPart.carriesNothing (x : GPart) : Bool :=
  x.data == .text "" && !x.thought && x.signature.isNone

/-- A response body: an error; or a blocked prompt (promptFeedback.blockReason), a refusal of its
class with the blockReason as its code; or the first candidate: a refusal when its finishReason is
one (its code), whatever its content (none of it is kept); else its parts without those that carry
nothing, with the stop reason and usage. A response with no candidate is malformed. -/
def decode (m : Module) (r : Json) : Except Fail Reply :=
  if (r.field? "error").isSome then .error (Fail.inBand classify r) else
  match blockReason r with
  | some b => .ok (.refused (blockClass b) (some b))
  | none =>
  match (r.field? "candidates").bind items? with
  | some (cand :: _) =>
    match cand.getStr "finishReason" with
    | none => .error (.malformed "a candidate without finishReason")
    | some fr =>
      match refusal fr with
      | some why => .ok (.refused why (some fr))
      | none =>
        match (candidateParts cand).map (·.filter (!·.carriesNothing)) with
        | some ps =>
          .ok (.turn ⟨.assistant, ps.map (neutral (sealTag m))⟩ (stopReason (ps.any GPart.isCall) fr) (usage r))
        | none => .error (.malformed "a candidate's parts")
  | _ => .error (.malformed "a response with no candidate")

/-! ## Stream -/

/-- A stream so far: the parts, whether a candidate came, the last finishReason, the first
blockReason, the last usageMetadata. -/
structure Acc where
  parts : List GPart
  candidate : Bool
  finish : Option String
  block : Option String
  usage : Option Json

/-- The parts of a chunk added to those before. A text split by the chunking is joined again: the
first part of the chunk is added to the last part before it when both are text of the same kind
(thought or not) and that last part has no signature. The joined part has the new part's
signature. A part with a signature is never added to. -/
def join (acc new : List GPart) : List GPart :=
  match acc.getLast?, new with
  | some ⟨.text a, th, none⟩, ⟨.text b, th', g⟩ :: rest =>
    if th = th' then acc.dropLast ++ ⟨.text (a ++ b), th, g⟩ :: rest else acc ++ new
  | _, _ => acc ++ new

/-- One chunk, a GenerateContentResponse: an error ends the stream as that error (of the same
model); else its first candidate's parts are added and its finishReason and usage kept. -/
def step (m : Module) (a : Acc) (e : Json) : Except Fail Acc :=
  if (e.field? "error").isSome then .error (Fail.inBand classify e) else
  let block := a.block.or (blockReason e)
  let usage := (e.field? "usageMetadata").or a.usage
  match (e.field? "candidates").bind items? with
  | some (cand :: _) =>
    match candidateParts cand with
    | some ps => .ok { parts := join a.parts ps, candidate := true,
                       finish := (cand.getStr "finishReason").or a.finish, block, usage }
    | none => .error (.malformed "a candidate's parts")
  | _ => .ok { a with block, usage }

/-- The response a stream adds up to. A blocked prompt is that block, as in a body. The signature
may come in a final empty-text part, so the stream is read until a finishReason; one that ends
before is interrupted, as is a stream with neither. -/
def assemble (m : Module) (events : List Json) : Except Fail Json := do
  let a ← events.foldlM (step m) ⟨[], false, none, none, none⟩
  match a.block with
  | some b => pure (objOf [("promptFeedback", objOf [("blockReason", .str b)])])
  | none =>
  if a.candidate then
    match a.finish with
    | some fr => pure (objOf ([("candidates", arrOf [objOf [
        ("content", objOf [("role", .str "model"), ("parts", arrOf (a.parts.map GPart.json))]),
        ("finishReason", .str fr)]])]
        ++ (match a.usage with | some u => [("usageMetadata", u)] | none => [])))
    | none => .error .interrupted
  else .error .interrupted

def wire : Wire := { encode, decode, events := fun _ => sseJson, assemble, classify, idOk := fun _ => true }

end Spec.Gemini
