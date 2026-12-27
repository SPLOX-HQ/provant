import Spec.StreamEvents
/-
Real streaming, part 3: the three steps of a stream, the client SSE pieces they send, and the
reading of a whole stream (`decodeStream`) by the same steps. In words: docs/SPEC.md, section
"Real streaming".

What a client gets, in order: one `chat.completion.chunk` per visible text, visible reasoning
(`reasoning_content` and `reasoning`, the same text), tool call start (index, id, name, empty
arguments) or argument fragment, as soon as the event carrying it is complete, the first with the
role. At the end of a stream that adds up to a reply: what of the reply's content and tool calls
was not shown yet (text held back as a possible `<think>` tag, calls whose arguments came whole at
the end), the final delta with the reply message's `"provant"` (every part with its seals, and the
signed route state of a routed request), the finish chunk, the usage chunk when the client asked
for it, `data: [DONE]`. A stream that fails before any piece is sent shows the error, `[DONE]`,
and offers the error to the router (`fallback`); after a piece was sent it shows the error with
class stream_interrupted, then `[DONE]`.
-/
namespace Spec.Stream
open Json

/-! ## The core: bytes to deltas, by the module alone -/

/-- The setup the core of a stream of module `m` runs with: nothing of the request. -/
def coreSetup (m : Module) : StreamSetup :=
  ⟨⟨m, "", "", "", "", false, .any, [], .drop, false, 0, none, false⟩, ⟨[], [], []⟩,
   ⟨.none, .auto, none, false, false, false, false, none, none, [], none, false,
    none, none, none, none, none, none, none, none⟩, "", ⟨"", 0⟩, none, sealTag m⟩

/-- The core state of a stream of module `m` before anything arrived. -/
def start (m : Module) : St :=
  ⟨coreSetup m, .empty, [], #[], [], "", .before, 0, false, Usage.none, none, none, false, .streaming, .chat,
   #[], .nil, 0⟩

/-- Whether a delta is shown: not empty; a call start only for the next call; a fragment only of a
call shown. The calls shown are `calls`; no record of the deltas is kept. -/
def accepts (st : St) : Delta → Bool
  | .text s | .reasoning s => s != ""
  | .call i .. => i == st.calls.size
  | .args i s => decide (i < st.calls.size) && s != ""
  | .finalCall .. => false
  | .logprobs j => j != .null

/-- The content bytes a delta shows: the UTF-8 bytes of its text, reasoning, tool name or argument
fragment; not the call's id, not the JSON or SSE around them. -/
def Delta.bytes : Delta → Nat
  | .text s | .reasoning s | .args _ s => s.utf8ByteSize
  | .call _ _ _ n | .finalCall _ _ n => n.utf8ByteSize
  | .logprobs _ => 0

/-- What showing delta `d` keeps: the stream has started; its bytes are forwarded; a call start is
kept as a `ShownCall` (its position, the provider's id, its name), a fragment marks its call's
arguments shown. -/
def shows (st : St) (d : Delta) : St :=
  let st := { st with started := true, forwarded := st.forwarded + d.bytes }
  match d with
  | .call _ j id n => { st with calls := st.calls.push ⟨j, id, n, false⟩ }
  | .args i _ => { st with calls := st.calls.modify i fun c => { c with argsShown := true } }
  | _ => st

/-- The deltas of an event that are shown (`accepts`), each kept as `shows` says. -/
def note (st : St) : List Delta → St × List Delta
  | [] => (st, [])
  | d :: ds =>
    if accepts st d then
      let (st', ds') := note (shows st d) ds
      (st', d :: ds')
    else note st ds

/-- The state a module's reader leaves, with what is not its own kept as it was before: the
setup, whether the stream started, its phase, the wire, the calls shown, the bytes forwarded. -/
def keep (before after : St) : St :=
  { after with setup := before.setup, started := before.started, phase := before.phase,
               wire := before.wire, calls := before.calls, forwarded := before.forwarded }

/-- The lenient event reader also takes `0429` and `429.`. Before trusting a numeric HTTP
status in SSE, check the original data with the strict JSON reader. Only such an error, never a
successful chunk, needs a second read. -/
def checkInBand (strict : String → Option Json) (lines : List String) (f : Fail) : Fail :=
  match f with
  | .native _ e =>
    if e.status != 0 && !lines.isEmpty && (strict ("\n".intercalate lines)).isNone then
      .malformed "stream event that is not JSON"
    else f
  | _ => f

/-- One unit: its event, if it completes one, read by the module. A failure ends the stream (its
phase `failed` here; `fail` says how it ended for the client). -/
def item (st : St) (i : Item) : St × List Delta × Option Fail :=
  match unit st i with
  | .error f => ({ st with phase := .failed }, [], some f)
  | .ok (s, none) => (keep st s, [], none)
  | .ok (s, some e) =>
    match event s e with
    | .error f => ({ st with phase := .failed }, [], some (checkInBand Spec.readJson st.lines f))
    | .ok (s, ds) => let (s, ds) := note (keep st s) ds; (s, ds, none)

/-- The wire as the core sees it: the chat wire, or the Responses wire with nothing of what the
client was sent (the core keeps every part whole on either Responses wire, `keepPart`, and reads
nothing else of the wire). -/
def coreWire : WireState → WireState
  | .chat => .chat
  | .responses _ _ => .responses 0 none

/-- One byte of a stream of module `m` (the core sees the module only, and of the wire only
`coreWire`). An ended stream reads nothing. -/
def byte (m : Module) (st : St) (b : UInt8) : St × List Delta × Option Fail :=
  let st := { st with setup := coreSetup m, wire := coreWire st.wire }
  if st.phase ≠ .streaming then (st, [], none) else
  match framing st.setup.profile.module with
  | .frames =>
    let (c, i) := frameByte st.carry.data.toList b
    let st := { st with carry := ⟨c.toArray⟩ }
    match i with
    | some i => item st i
    | none => (st, [], none)
  | _ =>
    let (c, l) := lineByte st.carry.data.toList b
    let st := { st with carry := ⟨c.toArray⟩ }
    match l with
    | some l => item st (.line (text l))
    | none => (st, [], none)

/-- The bytes, one at a time: the deltas shown, and the failure if the stream failed. -/
def bytes (m : Module) (st : St) : List UInt8 → St × List Delta × Option Fail
  | [] => (st, [], none)
  | b :: bs =>
    let (st, ds, f) := byte m st b
    let (st, ds', f') := bytes m st bs
    (st, ds ++ ds', f.or f')

/-- Frames given whole, one at a time. -/
def frames (m : Module) (st : St) : List EventFrame → St × List Delta × Option Fail
  | [] => (st, [], none)
  | f :: fs =>
    let st := { st with setup := coreSetup m }
    let (st, ds, x) := if st.phase ≠ .streaming then (st, [], none) else item st (.frame f)
    let (st, ds', x') := frames m st fs
    (st, ds ++ ds', x.or x')

/-- The reply the stream adds up to, before the gateway finishes it: what is left unread (an
unfinished line, event or frame) is not read; held `<think>` text is flushed; the module's
`conclude`. -/
def raw (st : St) : Except Fail Reply := conclude st.flushThink

/-! ## Adding up -/

/-- The id a client is shown for a call at position `j` with the provider's id `id`, after
conversation `c`: as `Spec.finish` gives it (`fillId`). -/
def clientId (p : Profile) (c : Conversation) (j : Nat) (id : String) : String :=
  match fillId (idMap c (wire p.module).idOk) c.turns.length j (.toolCall id "" .nil) with
  | .toolCall i _ _ => i
  | _ => id

/-- The arguments the client was shown of call `i` fit arguments `a` as a client reads them back
(`Client.argsFit`). Of an OpenAI Responses provider, whose closing event repeats every call whole,
what was shown of call `i` is the arguments text of its block (the item's `arguments`, then each
fragment); a call none of whose arguments were shown fits. Every other module builds a call's
arguments from what it showed, so nothing is compared. -/
def argsAgree (p : Profile) (st : St) (sc : ShownCall) (i : Nat) (a : Json.Members) : Bool :=
  match p.module with
  | .responses _ =>
    !sc.argsShown ||
      match st.blocks.find? (·.toolIndex == some i) with
      | some b => Client.argsFit b.arguments a
      | none => true
  | _ => true

/-- What the client has not been shown of calls `i, i+1, …` of the reply: for a call shown
(`calls`), its arguments when none were shown; a call not shown, whole. None when a call shown is
not the reply's call at its index: not the same id and name, or arguments shown that do not fit the
reply's (`argsAgree`). -/
def restCalls (p : Profile) (c : Conversation) (st : St) : Nat → List (String × String × Json.Members) →
    Option (List Delta)
  | _, [] => some []
  | i, (id, n, a) :: cs =>
    let here : Option (List Delta) :=
      match st.calls[i]? with
      | some sc =>
        if clientId p c sc.position sc.id = id ∧ sc.name = n ∧ argsAgree p st sc i a = true then
          some (if sc.argsShown then [] else [Delta.args i (Client.argsText a)])
        else none
      | none => some [Delta.finalCall i id n, Delta.args i (Client.argsText a)]
    match here, restCalls p c st (i + 1) cs with
    | some h, some m => some (h ++ m)
    | _, _ => none

/-- The text of reply content `content` the client has not been shown: of an OpenAI Responses
provider, what follows the text shown (none when that is not the start of it); of any other module,
`unshownText`. -/
def unshown (p : Profile) (st : St) (content : String) : Option String :=
  match p.module with
  | .responses _ =>
    let shown := chars (String.join (st.shownParts.filterMap fun x => match x.common with
      | .text s => some s
      | _ => none))
    if shown.isPrefixOf (chars content) then some (strOf ((chars content).drop shown.length)) else none
  | _ => some (unshownText st)

/-- What the client has not been shown of reply `r` (finished for conversation `c`), as deltas: the
text not shown (`unshown`), the arguments of each shown call that received none, each call not
shown. None when the stream does not add up to `r`: the text shown is not the start of its text,
more calls were shown than it has, or the calls shown are not its first calls. A refusal adds
nothing. -/
def rest (p : Profile) (c : Conversation) (st : St) (r : Reply) : Option (List Delta) :=
  match r with
  | .refused .. => some []
  | .turn t _ _ =>
    let calls := Client.calls t
    if st.calls.size > calls.length then none else
    match unshown p st (Client.content t), restCalls p c st 0 calls with
    | some text, some ds => some ((if text = "" then [] else [Delta.text text]) ++ ds)
    | _, _ => none

/-- The core of a stream of module `m` run over a whole stream: its text joined, or its frames.
The run keeps every part whole (as on the Responses wire), so the reply it adds up to has its text. -/
def coreRun (m : Module) : StreamInput → St × List Delta × Option Fail
  | .text cs => bytes m { start m with wire := .responses 0 none } (String.join cs).toUTF8.data.toList
  | .events fs => frames m { start m with wire := .responses 0 none } fs

/-- The stream steps agree with reply `y` the module's reader and assembler give for the whole
stream (finished for conversation `c` and end user `u`): read one unit at a time, the stream does
not fail, adds up to `y`, and what it showed is the start of `y`. -/
def agrees (p : Profile) (c : Conversation) (u : Option String) (x : StreamInput) (y : Reply) : Bool :=
  let (st, _, f) := coreRun p.module x
  f.isNone &&
    match raw st with
    | .ok r =>
      match finish p c u r with
      | .ok y' => decide (y'.withUsage (clientUsage p.module (.obj st.reported)) = y) && (rest p c st y).isSome
      | .error _ => false
    | .error _ => false

/-- The logprobs of a chat-dialect provider's chunks joined: for `content` and `refusal`, the
concatenation of the arrays the chunks give under it; none when no chunk gave any. -/
def joinLogprobs (js : List Json) : Option Json :=
  if js.isEmpty then none else
  some (objOf (["content", "refusal"].filterMap fun k =>
    let xs := js.filterMap (·.getArr k)
    if xs.isEmpty then none else some (k, arrOf xs.flatten)))

/-- The logprobs a whole stream of module `m` gave, joined (`joinLogprobs`): the chunks' as its core
read them. -/
def streamLogprobs (m : Module) (x : StreamInput) : Option Json :=
  joinLogprobs ((coreRun m x).2.1.filterMap fun d => match d with
    | .logprobs j => some j
    | _ => none)

/-! ## Client pieces -/

def done : String := "data: [DONE]\n\n"

/-- A chunk of the stream: the client's id, time and model, then `rest`. -/
def chunk (su : StreamSetup) (rest : List (String × Json)) : String :=
  Client.event (objOf (Client.head su.model su.stamp "chat.completion.chunk" ++ rest))

/-- A chunk with the delta `d`. -/
def deltaPiece (su : StreamSetup) (d : List (String × Json)) : String :=
  chunk su [("choices", arrOf [objOf [("index", nat 0), ("delta", objOf d), ("finish_reason", .null)]])]

def Delta.members (su : StreamSetup) : Delta → List (String × Json)
  | .text s => [("content", .str s)]
  | .reasoning s => [("reasoning_content", .str s), ("reasoning", .str s)]
  | .call i j id n => [("tool_calls", arrOf [objOf [("index", nat i),
      ("id", .str (clientId su.profile su.conversation j id)), ("type", .str "function"),
      ("function", objOf [("name", .str n), ("arguments", .str "")])]])]
  | .finalCall i id n => [("tool_calls", arrOf [objOf [("index", nat i), ("id", .str id), ("type", .str "function"),
      ("function", objOf [("name", .str n), ("arguments", .str "")])]])]
  | .args i s => [("tool_calls", arrOf [objOf [("index", nat i), ("function", objOf [("arguments", .str s)])]])]
  | .logprobs _ => []

/-- Each delta its own chunk; the first chunk of the stream (`started` false) carries the role.
`logprobs` are the choice's, beside an empty delta. -/
def pieces (su : StreamSetup) (started : Bool) : List Delta → List String
  | [] => []
  | d :: ds =>
    let role := if started then [] else [("role", .str "assistant")]
    (match d with
     | .logprobs j => chunk su [("choices", arrOf [objOf [("index", nat 0), ("delta", objOf role),
         ("logprobs", j), ("finish_reason", .null)]])]
     | _ => deltaPiece su (role ++ d.members su)) :: pieces su true ds

/-- An error after content: its class stream_interrupted (never a silent truncation). -/
def broken (e : NeutralError) : NeutralError :=
  if e.cls = .streamInterrupted then e
  else { e with cls := .streamInterrupted, status := ErrorClass.streamInterrupted.status,
                retryable := ErrorClass.streamInterrupted.retryable, retryAfter := none }

/-- The stream fails with `e`: before any piece, the error event and `[DONE]`, and `e` offered to
the router; after, the error as stream_interrupted and `[DONE]`. The stream has ended: `failed`
before any piece, `interrupted` after. -/
def fail (st : St) (e : NeutralError) : St × List String × Option NeutralError :=
  if st.started then ({ st with phase := .interrupted }, [Client.event (Client.errorJson (broken e)), done], none)
  else ({ st with phase := .failed }, [Client.event (Client.errorJson e), done], some e)

/-- The core state of a stream, and the stream with the core state `c`. -/
def core (st : St) : St := { st with setup := coreSetup st.setup.profile.module, wire := coreWire st.wire }
def back (st c : St) : St := { c with setup := st.setup }

/-! ## The three steps -/

/-- The state a stream starts in, for the client request read into model name `model`,
conversation `c` and settings `s`: nothing received, nothing shown. Seals are issued under the
issuer's tag for `c` and the end user. -/
def initial (p : Profile) (c : Conversation) (s : Settings) (model : String) (stamp : ReplyMeta)
    (route : Option String) : St :=
  { start p.module with setup := ⟨p, c, s, model, stamp, route, issuer p c s.endUser⟩ }

/-- `bytes` arrived: read one at a time; what they show is sent at once. An ended stream shows
nothing. -/
def feed (st : St) (b : ByteArray) : St × List String × Option NeutralError :=
  if st.phase ≠ .streaming then (st, [], none) else
  let (c, ds, f) := bytes st.setup.profile.module st b.data.toList
  let ps := pieces st.setup st.started ds
  match f with
  | none => (back st c, ps, none)
  | some f => let (st', ps', fb) := fail (back st c) (f.error st.setup.profile); (st', ps ++ ps', fb)

/-- The end of a stream that adds up to reply `r`: what was not shown (`rest`), the final delta
with the reply message's `"provant"` (with the route state of a routed request; with the role and
empty content when nothing was shown), the finish chunk, the usage chunk when asked for, `[DONE]`. -/
def final (st : St) (r : Reply) (ds : List Delta) : St × List String :=
  let su := st.setup
  let ps := pieces su st.started ds
  let started := st.started || !ds.isEmpty
  let (m, fr, u) := Client.ofReply r
  let m := match su.route with
    | some s => Routed.withRoute s m
    | none => m
  let first := if started then [] else [("role", .str "assistant"), ("content", .str "")]
  ({ st with started := true, phase := .completed, forwarded := st.forwarded + (ds.map Delta.bytes).sum },
   let last := first ++ ((m.field? "provant").map fun x => ("provant", x)).toList
   ps ++ (if last = [] then [] else [deltaPiece su last]) ++
         [
          chunk su [("choices", arrOf [objOf [("index", nat 0), ("delta", objOf []), ("finish_reason", .str fr)]])]]
     ++ (if su.settings.streamUsage then [chunk su [("choices", arrOf []), ("usage", Client.usageJson u)]] else [])
     ++ [done])

/-- The transport ended. A provider error instead of a stream is that error (`mapError`).
Otherwise the stream adds up to its reply, finished for the conversation and the end user, and
what was not shown is shown before the final pieces; or it fails: a stream that never gave the
module's end marker is interrupted, whether the transport ended clean or cut, and one whose reply
contradicts what was shown (`rest`: the text shown is not the start of its text, a call shown is not
its call, arguments shown do not fit its arguments) is malformed, with the error `decodeStream`
gives such a stream: the reply is not shown. An ended stream shows nothing. -/
def close (st : St) (o : StreamEnd) : St × List String × Option NeutralError :=
  let p := st.setup.profile
  let su := st.setup
  if st.phase ≠ .streaming then (st, [], none) else
  match o with
  | .providerError e => fail st (mapError p e)
  | _ =>
    match raw (core st) with
    | .error f => fail st (f.error p)
    | .ok r =>
      match finish p su.conversation su.settings.endUser r with
      | .error e => fail st e
      | .ok r =>
        let r := r.withUsage (clientUsage p.module (.obj st.reported))
        match rest p su.conversation st r with
        | none => fail st (malformed p "a stream whose events do not add up as they arrive")
        | some ds => let (st, ps) := final st r ds; (st, ps, none)

/-! ## Read back as a client reads it (ArgsReadbackStream)

The message a chat.completions client assembles from a stream's pieces, read back, is the turn the
whole stream gives. The client: every `data:` line of the pieces, read as JSON as the gateway reads
a client's (`Lenient.readJson`); of each chunk, the first choice's delta: its role, its content
appended, its reasoning appended, its tool calls by index (a new index opens a call with its id and
name, a known one appends its arguments fragment), its `"provant"`, the choice's finish reason, the
chunk's usage; the message: role, content (null when empty), the calls in the order they were
opened, `"provant"`. -/

namespace Readback

def itemList : Json.Items → List Json
  | .nil => []
  | .cons h t => h :: itemList t

def memberGet (k : String) : Json.Members → Option Json
  | .nil => none
  | .cons k' v t => if k' = k then some v else memberGet k t

def field (j : Json) (k : String) : Option Json :=
  match j with
  | .obj ms => memberGet k ms
  | _ => none

def get (j : Option Json) (k : String) : Option Json := j.bind (fun x => field x k)

def elems (j : Option Json) : List Json :=
  match j with
  | some (.arr is) => itemList is
  | _ => []

def nth (j : Option Json) (i : Nat) : Option Json := (elems j)[i]?

/-- The lines of a text, split at each newline (`cur`: the current line, reversed). -/
def lines : List Char → List Char → List (List Char)
  | cur, [] => [cur.reverse]
  | cur, c :: r => if c = '\n' then cur.reverse :: lines [] r else lines (c :: cur) r

/-- The payload of a `data:` line: what follows `data:`, without the spaces after it and the
carriage returns at its end; none for any other line. -/
def payload : List Char → Option (List Char)
  | 'd' :: 'a' :: 't' :: 'a' :: ':' :: r =>
    some ((r.dropWhile (fun c => c = ' ')).reverse.dropWhile (fun c => c = '\r')).reverse
  | _ => none

/-- A text read as one JSON value, as `Lenient.readJson` reads it. -/
def readChars (cs : List Char) : Option Json :=
  match Lenient.pVal (cs.length + 1) cs with
  | some (j, r) => if Lenient.skipWs r = [] then some j else none
  | none => none

/-- The JSON values of the `data:` lines of pieces. -/
def chunks (ps : List (List Char)) : List Json :=
  (ps.flatMap fun x => (lines [] x).filterMap payload).filterMap readChars

structure CallAcc where
  index : Nat
  id : Option Json
  name : Option Json
  arguments : String

structure Acc where
  role : Option Json
  content : String
  reasoningContent : String
  reasoning : String
  calls : List CallAcc
  provant : Option Json
  finish : Option Json
  usage : Option Json

def Acc.empty : Acc := ⟨none, "", "", "", [], none, none, none⟩

def text? : Option Json → String
  | some (.str s) => s
  | _ => ""

def natOf : Option Json → Option Nat
  | some (.num (.ofNat n) 0) => some n
  | _ => none

def addCall (cs : List CallAcc) (tc : Json) : List CallAcc :=
  match natOf (field tc "index") with
  | none => cs
  | some i =>
    let frag := text? (get (field tc "function") "arguments")
    if cs.any (fun c => c.index = i) then
      cs.map (fun c => if c.index = i then { c with arguments := c.arguments ++ frag } else c)
    else cs ++ [⟨i, field tc "id", get (field tc "function") "name", frag⟩]

def someNonNull : Option Json → Option Json
  | some .null => none
  | x => x

def foldChunk (a : Acc) (j : Json) : Acc :=
  let ch := nth (field j "choices") 0
  let d := get ch "delta"
  { role := match a.role with
      | some r => some r
      | none => someNonNull (get d "role"),
    content := a.content ++ text? (get d "content"),
    reasoningContent := a.reasoningContent ++ text? (get d "reasoning_content"),
    reasoning := a.reasoning ++ text? (get d "reasoning"),
    calls := (elems (get d "tool_calls")).foldl addCall a.calls,
    provant := match someNonNull (get d "provant") with
      | some s => some s
      | none => a.provant,
    finish := match someNonNull (get ch "finish_reason") with
      | some f => some f
      | none => a.finish,
    usage := match someNonNull (field j "usage") with
      | some u => some u
      | none => a.usage }

def accOf (ps : List (List Char)) : Acc := (chunks ps).foldl foldChunk Acc.empty

def callJson (c : CallAcc) : Json :=
  objOf [("id", c.id.getD .null), ("type", .str "function"),
         ("function", objOf [("name", c.name.getD .null), ("arguments", .str c.arguments)])]

def message (a : Acc) : Json :=
  objOf ([("role", .str "assistant"), ("content", if a.content = "" then .null else .str a.content)] ++
       (if a.calls = [] then [] else [("tool_calls", arrOf (a.calls.map callJson))]) ++
       (match a.provant with
        | some s => [("provant", s)]
        | none => []))

/-! The pieces of a stream, character by character, as `pieces`, `final` and `close` give them. -/

def eventC (j : Json) : List Char := ['d', 'a', 't', 'a', ':', ' '] ++ Json.text j ++ ['\n', '\n']

def chunkC (su : StreamSetup) (rest : List (String × Json)) : List Char :=
  eventC (objOf (Client.head su.model su.stamp "chat.completion.chunk" ++ rest))

def deltaPieceC (su : StreamSetup) (d : List (String × Json)) : List Char :=
  chunkC su [("choices", arrOf [objOf [("index", nat 0), ("delta", objOf d), ("finish_reason", .null)]])]

def piecesC (su : StreamSetup) (started : Bool) : List Delta → List (List Char)
  | [] => []
  | d :: ds =>
    let role := if started then [] else [("role", .str "assistant")]
    (match d with
     | .logprobs j => chunkC su [("choices", arrOf [objOf [("index", nat 0), ("delta", objOf role),
         ("logprobs", j), ("finish_reason", .null)]])]
     | _ => deltaPieceC su (role ++ d.members su)) :: piecesC su true ds

def finalC (st : St) (r : Reply) (ds : List Delta) : List (List Char) :=
  let su := st.setup
  let started := st.started || !ds.isEmpty
  let (m, fr, u) := Client.ofReply r
  let m := match su.route with
    | some s => Routed.withRoute s m
    | none => m
  let first := if started then [] else [("role", .str "assistant"), ("content", .str "")]
  let last := first ++ ((m.field? "provant").map fun x => ("provant", x)).toList
  piecesC su st.started ds ++ (if last = [] then [] else [deltaPieceC su last]) ++
    [chunkC su [("choices", arrOf [objOf [("index", nat 0), ("delta", objOf []), ("finish_reason", .str fr)]])]]
    ++ (if su.settings.streamUsage then [chunkC su [("choices", arrOf []), ("usage", Client.usageJson u)]] else [])
    ++ [['d', 'a', 't', 'a', ':', ' ', '[', 'D', 'O', 'N', 'E', ']', '\n', '\n']]

/-- The final pieces of a stream that ends clean and adds up (`close`); none when it fails. -/
def closeC (st : St) : Option (List (List Char)) :=
  let p := st.setup.profile
  let su := st.setup
  if st.phase ≠ .streaming then none else
  match raw (core st) with
  | .error _ => none
  | .ok r =>
    match finish p su.conversation su.settings.endUser r with
    | .error _ => none
    | .ok r =>
      let r := r.withUsage (clientUsage p.module (.obj st.reported))
      match rest p su.conversation st r with
      | none => none
      | some ds => some (finalC st r ds)

/-- The pieces a stream of profile `p` for conversation `c` and end user `u` shows when the whole
text `w` arrives at once and the transport then ends clean; none when it fails. -/
def session (p : Profile) (c : Conversation) (u : Option String) (w : String) : Option (List (List Char)) :=
  let s0 := initial p c { (coreSetup p.module).settings with endUser := u } "" ⟨"", 0⟩ none
  match bytes p.module (core s0) w.toUTF8.data.toList with
  | (st, ds, none) =>
    match closeC (back s0 st) with
    | some fin => some (piecesC s0.setup false ds ++ fin)
    | none => none
  | _ => none

/-- The whole text stream `x` that gives turn `t` reads back as `t` (a reply that is no turn, or
frames, are not read back): its pieces, as the client assembles them, carry `"provant"`, and the
assembled message read as a client message is the assistant turn `t`. -/
def readsBack (p : Profile) (c : Conversation) (u : Option String) (x : StreamInput) (y : Reply) : Bool :=
  match x, y with
  | .text cs, .turn t _ _ =>
    match session p c u (String.join cs) with
    | some ps =>
      (accOf ps).provant.isSome &&
        match Client.turnOf 1 (message (accOf ps)) with
        | .ok (some (false, t')) => decide (t' = t)
        | _ => false
    | none => false
  | _, _ => true

/-! ## How the session of a whole stream ends (SessionReadsBack)

The session of the whole text `w` for profile `p`, conversation `c` and end user `u` (fed at once,
from `initial`, as `session` above, then closed clean) either closes with its reply or fails, and
then shows an error event: `ended` is the error that event carries (as stream_interrupted once
content was shown, `fail`), none when it closes. The core reads the bytes one at a time and sees
the module only, so the session in any cut of `w`, for any client model name, stamp and route
state, fails with the same error at the same point; and every other piece a session shows is a
content chunk, which carries no `error` member. -/

/-- The error event `fail` shows for `e` in state `st`. -/
def shownError (st : St) (e : NeutralError) : NeutralError := if st.started then broken e else e

/-- The error `close` fails a stream with when the transport ended clean: the module's conclusion
failed, the reply could not be finished, or the reply contradicts what was shown (`rest`); none when
it closes with its reply. -/
def closeError (st : St) : Option NeutralError :=
  let p := st.setup.profile
  let su := st.setup
  match raw (core st) with
  | .error f => some (f.error p)
  | .ok r =>
    match finish p su.conversation su.settings.endUser r with
    | .error e => some e
    | .ok r =>
      match rest p su.conversation st (r.withUsage (clientUsage p.module (.obj st.reported))) with
      | none => some (malformed p "a stream whose events do not add up as they arrive")
      | some _ => none

def ended (p : Profile) (c : Conversation) (u : Option String) (w : String) : Option NeutralError :=
  let s0 := initial p c { (coreSetup p.module).settings with endUser := u } "" ⟨"", 0⟩ none
  match bytes p.module (core s0) w.toUTF8.data.toList with
  | (st, _, some f) => some (shownError (back s0 st) (f.error p))
  | (st, _, none) => (closeError (back s0 st)).map (shownError (back s0 st))

/-- `t` occurs in the characters `s`. -/
def occursIn (t : List Char) : List Char → Bool
  | [] => t.isEmpty
  | c :: cs => t.isPrefixOf (c :: cs) || occursIn t cs

mutual
/-- The text `t` is somewhere in `j`: in a string, or a number literal written `t`. -/
def mentions (t : String) : Json → Bool
  | .numLit s => s == t
  | .str s => occursIn t.toList s.toList
  | .arr xs => mentionsItems t xs
  | .obj ms => mentionsMembers t ms
  | _ => false
def mentionsItems (t : String) : Json.Items → Bool
  | .nil => false
  | .cons x rest => mentions t x || mentionsItems t rest
def mentionsMembers (t : String) : Json.Members → Bool
  | .nil => false
  | .cons _ v rest => mentions t v || mentionsMembers t rest
end

/-- The malformed error of a stream whose events contradict each other. -/
def contradiction : String := "a stream whose events do not add up as they arrive"

/-- The error event a session shows for `e` says `contradiction` (in its message, rule, code, type
or parameter). -/
def shownMal (e : NeutralError) : Bool :=
  match field (Client.errorJson e) "error" with
  | some v => mentions contradiction v
  | none => false

/-- The session of the whole text `w` ends with the error event of a contradiction. -/
def endsMal (p : Profile) (c : Conversation) (u : Option String) (w : String) : Bool :=
  match ended p c u w with
  | some e => shownMal e
  | none => false

/-- An error that says `contradiction` in its message or in the gateway rule it names. -/
def saysMal (e : NeutralError) : Bool :=
  occursIn contradiction.toList e.message.toList ||
    match e.origin with
    | .gateway r => occursIn contradiction.toList r.toList
    | .provider _ => false

end Readback

/-- A whole stream as the module's reader and assembler give it (`Spec.decodeStream`); the stream
steps must agree with what they give, and a text stream must read back as the client reads it
(`Readback.readsBack`); a stream on which they do not is malformed. Interactions streams, which no
client stream reaches, are the module's reader's and assembler's alone. -/
def decodeRead (p : Profile) (c : Conversation) (u : Option String) (x : StreamInput) :
    Except NeutralError Reply :=
  match Spec.decodeStream p c u x with
  | .error e => .error e
  | .ok y =>
    if p.module = .geminiInteractions then .ok y
    else if agrees p c u x y && Readback.readsBack p c u x y then .ok y
    else .error (malformed p "a stream whose events do not add up as they arrive")

/-- A whole stream: `decodeRead`, refusing a text stream as contradicting (`Readback.saysMal`)
exactly when the session of the whole stream ends with the error event of a contradiction
(`Readback.endsMal`). When the session ends so and `decodeRead` does not refuse so, the answer is
the malformed error of a contradiction; when the session does not and `decodeRead` refuses so, the
answer is the malformed error "a stream that does not add up to its reply" (naming no target, so
that it says nothing else). Frames and Interactions streams are `decodeRead`'s. -/
def decodeStream (p : Profile) (c : Conversation) (u : Option String) (x : StreamInput) :
    Except NeutralError Reply :=
  let old := decodeRead p c u x
  match x with
  | .events _ => old
  | .text cs =>
    if p.module = .geminiInteractions then old else
    let mal := match old with
      | .error e => Readback.saysMal e
      | .ok _ => false
    if Readback.endsMal p c u (String.join cs) then
      (if mal then old else .error (malformed p Readback.contradiction))
    else if mal then .error (malformed { p with hideProvider := true } "a stream that does not add up to its reply")
    else old

end Spec.Stream
