import Spec.Client
import Spec.Lenient
import Spec.Routed
/-
Real streaming, part 1: the provider's bytes read one at a time into units, the stream state's
parts, and the `<think>` carrier. In words: docs/SPEC.md, section "Real streaming".

The core of a stream sees the module only: its state's setup is `coreSetup m`, and what it shows
is a list of `Delta`s; the client's request, stamp and route state come in only where the deltas
are made into client pieces (Spec/Stream.lean). Bytes are read one at a time, so how they were cut
never matters: SSE and NDJSON by lines (LF, CR, CRLF), an AWS event-stream by frames. A line is
read from UTF-8 only once it is complete. A unit not complete when the stream ends is not read.
-/
namespace Spec.Stream
open Json

abbrev St := StreamState

/-! The lenient JSON reader is in Spec/Lenient.lean (the client's reading of tool-call
arguments uses it too). -/

/-! ## Units -/

/-- A unit of the provider's stream: a complete line, a complete AWS event-stream frame, or bytes
that cannot be framed. -/
inductive Item where
  | line (cs : List Char)
  | frame (f : EventFrame)
  | bad (rule : String)

inductive Framing where
  | sse
  | ndjson
  | frames

def framing : Module → Framing
  | .anthropic .bedrockInvoke | .bedrockConverse => .frames
  | .ollama => .ndjson
  | _ => .sse

/-- The characters of UTF-8 bytes. -/
def text (bs : List UInt8) : List Char := Utf8.go (bs.map UInt8.toNat) 0 0

/-- One byte of a line-framed stream. `carry` is the line so far, or `[13]` right after a CR (a
line never holds a CR, which ends it): an LF then is the second half of a CRLF. The line a byte
completes, if any. -/
def lineByte (carry : List UInt8) (b : UInt8) : List UInt8 × Option (List UInt8) :=
  let cur := if carry = [13] then [] else carry
  if b = 10 then ([], if carry = [13] then none else some cur)
  else if b = 13 then ([13], some cur)
  else (cur ++ [b], none)

/-- A big-endian unsigned number. -/
def be (bs : List UInt8) : Nat := bs.foldl (fun n b => 256 * n + b.toNat) 0

/-- The size of a header value of each fixed-size type (0 bool true, 1 bool false, 2 byte, 3 short,
4 int, 5 long, 8 timestamp, 9 uuid); 6 (bytes) and 7 (string) carry a 2-byte length. -/
def fixedSize : Nat → Option Nat
  | 0 => some 0 | 1 => some 0 | 2 => some 1 | 3 => some 2 | 4 => some 4 | 5 => some 8
  | 8 => some 8 | 9 => some 16 | _ => none

/-- The headers of an AWS event-stream message (name length, name, type, value), the string-valued
ones kept as (name, value); none when they do not parse. -/
def headers : (fuel : Nat) → List UInt8 → Option (List (String × String))
  | _, [] => some []
  | 0, _ => none
  | f + 1, n :: r =>
    let name := r.take n.toNat
    match r.drop n.toNat with
    | [] => none
    | t :: r =>
      if n.toNat > name.length then none
      else if t.toNat = 6 ∨ t.toNat = 7 then
        let len := be (r.take 2)
        if r.length < 2 + len then none
        else (headers f ((r.drop 2).drop len)).map fun hs =>
          if t.toNat = 7 then (strOf (text name), strOf (text ((r.drop 2).take len))) :: hs else hs
      else
        match fixedSize t.toNat with
        | some k => if r.length < k then none else headers f (r.drop k)
        | none => none

/-- One byte of an AWS event-stream. A frame: total length (4 bytes), headers length (4), prelude
CRC (4), headers, payload (JSON), message CRC (4). The two CRCs are skipped, not verified: the
transport is trusted to deliver the bytes as sent. The frame a byte completes, if any; a length that
cannot hold the frame's parts is a bad unit. -/
def frameByte (carry : List UInt8) (b : UInt8) : List UInt8 × Option Item :=
  let bs := carry ++ [b]
  if bs.length < 12 then (bs, none) else
  let total := be (bs.take 4)
  let hl := be ((bs.drop 4).take 4)
  if total < 16 + hl then ([], some (.bad "an event-stream frame whose length cannot hold its parts"))
  else if bs.length < total then (bs, none)
  else
    match headers (hl + 1) ((bs.drop 12).take hl), Lenient.readJson (strOf (text ((bs.drop (12 + hl)).take (total - 16 - hl)))) with
    | some hs, some j => ([], some (.frame ⟨hs, j⟩))
    | _, _ => ([], some (.bad "an event-stream frame that does not parse"))

/-- A frame as the event it carries, as the module's `events` reads it: an exception frame is that
error; Bedrock InvokeModel carries the Anthropic event as base64 in `bytes`; Converse is
`{eventType: payload}`. -/
def frameEvent (m : Module) (f : EventFrame) : Except Fail Json :=
  match frameError f with
  | some e => .error (.native ((wire m).classify e) e)
  | none =>
    match m with
    | .anthropic _ =>
      match ((f.payload.getStr "bytes").bind base64Text).bind readJson with
      | some j => .ok j
      | none => .error (.malformed "an event-stream frame without a base64 JSON event")
    | _ => .ok (objOf [((header f.headers ":event-type").getD "", f.payload)])

/-- One unit: the state with the SSE event so far (`lines`: the values of its data fields), and the
event it completes, if any. As `Sse.events`: a data field's value (after one optional space) is
added; a blank line dispatches the event if it had data, its values joined by LF; `[DONE]` is the
string `"[DONE]"`; other fields and comments change nothing. NDJSON: every non-empty line is an
event. -/
def unit (st : St) : Item → Except Fail (St × Option Json)
  | .bad r => .error (.malformed r)
  | .frame f => (frameEvent st.setup.profile.module f).map fun j => (st, some j)
  | .line l =>
    match framing st.setup.profile.module with
    | .ndjson =>
      if l = [] then .ok (st, none) else
      match Lenient.readJson (strOf l) with
      | some j => .ok (st, some j)
      | none => .error (.malformed "an NDJSON line that is not JSON")
    | _ =>
      if l = [] then
        if st.lines = [] then .ok (st, none) else
        let d := chars ("\n".intercalate st.lines)
        if d = "[DONE]".toList then .ok ({ st with lines := [] }, some (.str "[DONE]")) else
        match Lenient.readJson (strOf d) with
        | some j => .ok ({ st with lines := [] }, some j)
        | none => .error (.malformed "stream event that is not JSON")
      else
        let (name, rest) := l.span (fun c => c != ':')
        let v := match rest with
          | ':' :: ' ' :: v => v
          | ':' :: v => v
          | _ => []
        if name = "data".toList then .ok ({ st with lines := st.lines ++ [strOf v] }, none)
        else .ok (st, none)

/-! ## What a step shows, and the state's parts -/

/-- What an event shows of the reply: visible text, visible reasoning, a tool call's start (its
client index, its position `j` in the turn and the provider's id, from which the client's id is
made as `Spec.finish` makes it, its name), a tool call's start with the id as the client sees it
(at the end, from the finished reply), a fragment of its arguments, the `logprobs` of a chat-dialect
provider's chunk. -/
inductive Delta where
  | text (s : String)
  | reasoning (s : String)
  | call (index j : Nat) (id name : String)
  | finalCall (index : Nat) (id name : String)
  | args (index : Nat) (s : String)
  | logprobs (j : Json)
  deriving DecidableEq

/-- What an event does: the state it leads to and what it shows, or the failure the stream is. -/
abbrev Step := Except Fail (St × List Delta)

def tag (st : St) : Tag := sealTag st.setup.profile.module

def _root_.Spec.StreamState.block (st : St) (key : String) : Option OpenBlock := st.blocks.find? (·.key == key)

/-- Block `b` set (replacing the block of its key, or added last). -/
def _root_.Spec.StreamState.setBlock (st : St) (b : OpenBlock) : St :=
  if st.blocks.any (·.key == b.key) then { st with blocks := st.blocks.map fun o => if o.key == b.key then b else o }
  else { st with blocks := st.blocks ++ [b] }

/-- Block `key` closed: it leaves the open blocks. -/
def _root_.Spec.StreamState.dropBlock (st : St) (key : String) : St :=
  { st with blocks := st.blocks.filter (·.key != key) }

/-- Block `key`, if open, kept under a key no event names: a block that a new block of the same key
replaces keeps what it holds (the arguments its call was shown with), and no later event reaches
it. -/
def _root_.Spec.StreamState.retire (st : St) (key : String) : St :=
  { st with blocks := st.blocks.map fun o => if o.key == key then { o with key := "retired" } else o }

/-- The metering members of the body so far (`reported`) with member `k` set to `v`: in its place, or
added last. -/
def _root_.Spec.StreamState.meter (st : St) (k : String) (v : Json) : St :=
  { st with reported := ((setMember k v (.obj st.reported)).members?).getD .nil }

/-- How a stream keeps part `x`: on the chat wire a text part by its length (the client has its
characters, and the final `"provant"` names a text part by its length); any other part whole, and
every part on the Responses wire (whose final events repeat the text) and of an OpenAI Responses
provider (whose whole response, at its end, is checked against the text shown). -/
def keepPart (st : St) (x : Part) : StreamPart :=
  match st.wire, st.setup.profile.module, x.common with
  | .chat, .responses _, _ => .whole x
  | .chat, _, .text s => .text s.length x.sealed x.cacheBreakpoint
  | _, _, _ => .whole x

/-- A kept part read back. A text kept by its length reads as that many spaces: nothing a chat-wire
stream shows depends on the characters of a text it already showed, only on its length (the text a
stream shows at its end is taken from `held` and the `<think>` carrier, `Stream.unshownText`). -/
def _root_.Spec.StreamPart.part : StreamPart → Part
  | .text n s cb => ⟨.text (strOf (List.replicate n ' ')), s, cb⟩
  | .whole x => x

/-- Part `j` of the turn so far. -/
def _root_.Spec.StreamState.part (st : St) (j : Nat) : Option Part := st.parts[j]?.map (·.part)

/-- The turn so far, as parts. -/
def _root_.Spec.StreamState.turnParts (st : St) : List Part := st.parts.toList.map (·.part)

/-- Where the parts of an OpenAI Responses provider's whole response start, after the parts shown
(block `response`, set when it arrives); the end of the parts on every other stream. -/
def _root_.Spec.StreamState.boundary (st : St) : Nat :=
  match st.blocks.find? (·.key == "response") with
  | some b => b.position
  | none => st.parts.size

/-- The parts the client was shown, in order: what tells the Responses wire's items and the text a
Responses provider showed. -/
def _root_.Spec.StreamState.shownParts (st : St) : List Part := st.turnParts.take st.boundary

/-- Part `x` added last. -/
def _root_.Spec.StreamState.push (st : St) (x : Part) : St :=
  { st with parts := st.parts.push (keepPart st x) }

/-- Part `j` replaced by `x`. -/
def _root_.Spec.StreamState.setPart (st : St) (j : Nat) (x : Part) : St :=
  { st with parts := st.parts.set! j (keepPart st x) }

/-- The provider's blocks opened so far: each opened block added one part. -/
def _root_.Spec.StreamState.opened (st : St) : Nat := st.parts.size

/-- What a text or reasoning part shows of `s`. -/
def shown (x : Part) (s : String) : List Delta :=
  match x.common with
  | .text _ => [.text s]
  | .reasoning _ => [.reasoning s]
  | _ => []

/-- Part `x` added last to the turn as block `key` (`native`: the native block, where it is kept). -/
def _root_.Spec.StreamState.add (st : St) (key : String) (x : Part) (native : String := "") : St × List Delta :=
  ((st.setBlock ⟨key, st.parts.size, "", native, none⟩).push x,
   match x.common with
   | .text s | .reasoning s => shown x s
   | _ => [])

def _root_.Spec.Part.grow (s : String) (x : Part) : Part :=
  match x.common with
  | .text t => { x with common := .text (t ++ s) }
  | .reasoning t => { x with common := .reasoning (t ++ s) }
  | _ => x

def _root_.Spec.Part.isText (x : Part) : Bool := match x.common with | .text _ => true | _ => false
def _root_.Spec.Part.isReasoning (x : Part) : Bool := match x.common with | .reasoning _ => true | _ => false
def _root_.Spec.Part.isCall (x : Part) : Bool := x.common.isToolCall
def _root_.Spec.Part.payload (x : Part) : String := (x.sealed.map (·.payload)).getD ""

/-- A part added last that no later event refers to (no block is kept for it): a text or reasoning
shows itself, a tool call is given the next client index and shown whole, with `args`, its
arguments. -/
def _root_.Spec.StreamState.addWhole (st : St) (j : Nat) (x : Part) (args : String) : St × List Delta :=
  match x.common with
  | .toolCall id n _ => ({ st.push x with toolCalls := st.toolCalls + 1 }, [.call st.toolCalls j id n, .args st.toolCalls args])
  | .text s | .reasoning s => (st.push x, shown x s)
  | _ => (st.push x, [])

/-- Block `key` closed by the provider (Anthropic's content_block_stop, Converse's
contentBlockStop): a block that is not a call leaves the open blocks; a call's block (a tool call,
an Anthropic verbatim block) stays, its arguments read at the end (`closeCalls`). -/
def _root_.Spec.StreamState.endBlock (st : St) (key : String) : St :=
  match st.block key with
  | some b => if b.toolIndex.isSome || b.sealed != "" then st else st.dropBlock key
  | none => st

/-- Whether text added to part `j` would be out of the order the client is shown it: a tool call, or
a text that is not empty, comes after it. -/
def _root_.Spec.StreamState.textAfter (st : St) (j : Nat) : Bool :=
  (st.turnParts.drop (j + 1)).any fun x => match x.common with
    | .toolCall .. => true
    | .text s => s != ""
    | _ => false

/-- The modules whose reply has one text, which their streams may split at tool calls: chat
dialects, Ollama, an OpenAI Responses provider (whose message items may come on both sides of a
call). -/
def splits : Module → Bool
  | .chat _ _ | .mistral | .ollama | .responses _ => true
  | _ => false

/-- `s` added to the text or reasoning of the part of block `key`. On a module that `splits`, text
for a text part that a tool call or a text already follows starts a new text part, block `key` its
block: the turn's parts stay in the order the client is shown them (the other modules refuse such
text, `textAfter`, before they add it). -/
def _root_.Spec.StreamState.grow (st : St) (key s : String) : St × List Delta :=
  if s = "" then (st, []) else
  match st.block key with
  | some b =>
    match st.part b.position with
    | some x =>
      if x.isText && splits st.setup.profile.module && st.textAfter b.position then st.add key ⟨.text s, none, false⟩
      else (st.setPart b.position (x.grow s), shown x s)
    | none => (st, [])
  | none => (st, [])

/-- The seal payload of the part of block `key` changed by `f`. -/
def _root_.Spec.StreamState.reseal (st : St) (key : String) (f : String → String) : St :=
  match st.block key with
  | some b =>
    match st.part b.position with
    | some x => st.setPart b.position { x with sealed := x.sealed.map fun s => { s with payload := f s.payload } }
    | none => st
  | none => st

/-- A tool call starts as block `key`, at position `j` of the turn as `Spec.finish` counts it: it is
given the next client index and shown with its id and name, then `args` (its arguments when they
came whole, else the first fragment). -/
def _root_.Spec.StreamState.startCall (st : St) (key : String) (j : Nat) (id name args : String) (native : String := "") :
    St × List Delta :=
  ({ st.setBlock ⟨key, j, args, native, some st.toolCalls⟩ with toolCalls := st.toolCalls + 1 },
   [.call st.toolCalls j id name, .args st.toolCalls args])

/-- A tool call part added last to the turn as block `key` (`j`: its position as `Spec.finish`
counts it). -/
def _root_.Spec.StreamState.addCall (st : St) (key : String) (j : Nat) (x : Part) (args : String) (native : String := "") :
    St × List Delta :=
  match x.common with
  | .toolCall id n _ =>
    let (st', ds) := (st.push x).startCall key j id n args native
    ({ st' with blocks := st'.blocks.map fun b => if b.key == key then { b with position := st.parts.size } else b }, ds)
  | _ => st.add key x native

/-- A fragment of the arguments of the call of block `key`. -/
def _root_.Spec.StreamState.args (st : St) (key s : String) : St × List Delta :=
  match st.block key with
  | some b => (st.setBlock { b with arguments := b.arguments ++ s },
               match b.toolIndex with
               | some i => [.args i s]
               | none => [])
  | none => (st, [])

/-- A block that received argument fragments: they become its part's arguments (`argsRead`); an
Anthropic verbatim block (kept in `sealed`) gets them as its `input`. A block that received none keeps
the arguments it started with. -/
def _root_.Spec.StreamState.closeBlock (st : St) (b : OpenBlock) : St :=
  if b.arguments = "" then st else
  match st.part b.position with
  | none => st
  | some x =>
    let a := argsRead b.arguments ((Lenient.readJson b.arguments).bind members?)
    st.setPart b.position (match readJson b.sealed, x.common with
      | some j, _ => Anthropic.part (tag st) (.raw (setMember "input" (.obj a) j))
      | none, .toolCall i n _ => { x with common := .toolCall i n a }
      | none, _ => x)

/-- Every open block closed (`closeBlock`). -/
def _root_.Spec.StreamState.closeCalls (st : St) : St :=
  st.blocks.foldl (fun st b => st.closeBlock b) st

/-- Visible text of a turn with one text part (block `text`). -/
def _root_.Spec.StreamState.text (st : St) (s : String) : St × List Delta :=
  if s = "" then (st, []) else
  match st.block "text" with
  | some _ => st.grow "text" s
  | none => st.add "text" ⟨.text s, none, false⟩

/-- Reasoning of a turn with one reasoning part (block `reasoning`): `s` added to its text, `sl`
to its seal payload; the part starts with the first of them that is not empty. -/
def _root_.Spec.StreamState.reason (st : St) (s sl : String) : St × List Delta :=
  if s = "" ∧ sl = "" then (st, []) else
  match st.block "reasoning" with
  | some _ => let (st, ds) := st.grow "reasoning" s; (st.reseal "reasoning" (· ++ sl), ds)
  | none => st.add "reasoning" ⟨.reasoning s, some ⟨tag st, sl⟩, false⟩

/-! ## The `<think>` carrier

The visible text of a chat dialect that carries reasoning as `<think>…</think>` at the start of the
content. Before any tag: text that is a proper prefix of `<think>` is held; `<think>` itself opens
the reasoning; anything else is text (the content does not start with the tag). Inside: reasoning,
holding back the longest end that is a proper prefix of `</think>` (at most 7 characters); the
first `</think>` closes it, and everything after is text. -/

def openTag : List Char := "<think>".toList
def closeTag : List Char := "</think>".toList

/-- How many characters at the end of `cs` are a proper prefix of `tag` (the most). -/
def holdBack (tag cs : List Char) : Nat :=
  ((List.range tag.length).reverse.find? fun k => k ≤ cs.length && (cs.drop (cs.length - k)).isPrefixOf tag).getD 0

/-- Text `s` of the `<think>` carrier arriving. -/
def _root_.Spec.StreamState.thinkText (st : St) (s : String) : St × List Delta :=
  let buf := chars (st.held ++ s)
  match st.think with
  | .after => st.text s
  | .before =>
    if openTag.isPrefixOf buf then
      let (st, ds) := { st with think := .inside, held := "" }.add "reasoning" ⟨.reasoning "", some ⟨tag st, ""⟩, false⟩
      let rest := buf.drop openTag.length
      match Chat.splitOn closeTag rest with
      | some (a, b) =>
        let (st, ds1) := st.grow "reasoning" (strOf a)
        let (st, ds2) := { st with think := .after }.text (strOf b)
        (st, ds ++ ds1 ++ ds2)
      | none =>
        let k := holdBack closeTag rest
        let (st, ds1) := st.grow "reasoning" (strOf (rest.take (rest.length - k)))
        ({ st with held := strOf (rest.drop (rest.length - k)) }, ds ++ ds1)
    else if buf.isPrefixOf openTag then ({ st with held := strOf buf }, [])
    else { st with think := .after, held := "" }.text (strOf buf)
  | .inside =>
    match Chat.splitOn closeTag buf with
    | some (a, b) =>
      let (st, ds1) := { st with held := "" }.grow "reasoning" (strOf a)
      let (st, ds2) := { st with think := .after }.text (strOf b)
      (st, ds1 ++ ds2)
    | none =>
      let k := holdBack closeTag buf
      let (st, ds) := st.grow "reasoning" (strOf (buf.take (buf.length - k)))
      ({ st with held := strOf (buf.drop (buf.length - k)) }, ds)

/-- At the end of the stream: held text is text; a `<think>` never closed was no tag at all, so the
whole content (the tag, what followed, what was held) is the text. -/
def _root_.Spec.StreamState.flushThink (st : St) : St :=
  match st.think with
  | .before => ({ st with think := .after, held := "" }.text st.held).1
  | .after => st
  | .inside =>
    match st.block "reasoning" with
    | some b =>
      match st.part b.position with
      | some ⟨.reasoning r, _, _⟩ =>
        { st.setPart b.position ⟨.text ("<think>" ++ r ++ st.held), none, false⟩ with think := .after, held := "" }
      | _ => st
    | none => st

/-- The text a stream of a module other than OpenAI Responses shows only at its end, as
`flushThink` makes it text: text held back as a possible `<think>` tag, or the whole content of a
`<think>` never closed. Every other text was shown as it arrived, and is the reply's. -/
def unshownText (st : St) : String :=
  match st.think with
  | .before => st.held
  | .after => ""
  | .inside =>
    match st.block "reasoning" with
    | some b =>
      match st.part b.position with
      | some ⟨.reasoning r, _, _⟩ => "<think>" ++ r ++ st.held
      | _ => ""
    | none => ""

end Spec.Stream
