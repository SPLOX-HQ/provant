import Impl.Edge.Event
import Impl.Edge.Turn
/-
Impl.Edge.Stream: a provider's stream as the client reads it. The core's session reads the
provider; this is the public side of it: what is written, when the answer begins, what ends it. The
client's events are the pieces the session translates, or (`passes`) the provider's own.

Until the first content nothing is written, so a stream that fails before it is a failed attempt
(`lost`) the router may still go on from. An error event is a stream's last. The event the provider's
protocol ends an answer with ends the stream, however long the provider keeps the connection after it.
The closing event is kept until the charge is booked (`settled`): a client that reads it can rely on
the charge.
-/
namespace Impl.Edge
open Spec Spec.Edge

/-- What one step of the core's session answered: its pieces, the error of a stream that failed
before any content, the content bytes it has forwarded so far. -/
structure Fed where
  pieces : List String := []
  error : Option Members := none
  forwarded : Nat := 0

/-- The core's session, whatever its state is. -/
structure Session (σ : Type) where
  feed : σ → ByteArray → σ × Fed
  /-- The end of the transport: clean, or cut. -/
  finish : σ → Bool → σ × Fed
  /-- The provider has sent the event its protocol ends an answer with. -/
  whole : σ → Bool

/-- The public side of a stream. -/
structure Stream where
  call : Call
  /-- The provider's own events are passed on. -/
  passes : Bool := false
  /-- (`passes`) The answer ends with the gateway's block, for a conversation its client keeps. -/
  keeps : Bool := false
  /-- The conversation is kept: the client reads its turn without the private state. -/
  turn : Option (Keep × Turn) := none
  /-- The most content forwarded, in bytes; 0: no cap. -/
  cap : Nat := 0
  /-- The longest line, and the longest event, that is read. -/
  lineCap : Nat := 0
  told : Told := {}
  started : Bool := false
  over : Option End := none
  /-- The connection broke, also after the closing event. -/
  torn : Bool := false
  lost : Option Failure := none
  /-- (`passes`) The events before the first content, and their size. -/
  pending : Array Piece := #[]
  waiting : Nat := 0
  /-- The closing events as they were read, and their size. -/
  held : Array String := #[]
  holding : Nat := 0
  /-- The closing events as the client will read them. -/
  last : List Piece := []
  block : String := ""
  outputs : Nat := 0
  /-- The bytes of the event being read (`passes`); whether the line being read is blank so far. -/
  tail : ByteArray := .empty
  blank : Bool := true
  /-- The length of the line being read. -/
  line : Nat := 0
  /-- What this step writes. -/
  out : Array Piece := #[]

namespace Stream

def done (s : Stream) : Bool := s.over.isSome || s.lost.isSome

/-! ## The endings -/

def lose (s : Stream) (read : String → Option Json) (f : Fault) : Stream :=
  { s with lost := some (attempt s.call read 200 f), pending := #[], held := #[] }

/-- The first content: what waited for it goes out. -/
def begin_ (s : Stream) : Stream :=
  { s with started := true, out := s.out ++ s.pending, pending := #[], waiting := 0 }

/-- The stream ends with the event `last`; nothing of the provider follows it. -/
def stop (s : Stream) (why : End) (last : List Piece) : Stream :=
  { s with over := some why, out := s.out ++ last.toArray, held := #[], pending := #[], started := true }

def refuse (s : Stream) (read : String → Option Json) : Stream :=
  if s.started then
    s.stop .refused [.text (stopEvent s.call s.told.next "gateway" "upstream_malformed" "The response could not be delivered.")]
  else s.lose read .malformed

def contradict (s : Stream) (read : String → Option Json) : Stream :=
  if s.started then
    s.stop .malformed [.text (stopEvent s.call s.told.next "gateway" "upstream_malformed"
      ("the provider's stream does not add up (for example its closing event contradicts what was forwarded), "
        ++ "so the answer is not complete; what was sent is charged; request " ++ s.call.request))]
  else s.lose read .malformed

def interrupt (s : Stream) (read : String → Option Json) (cause : Option Fault) : Stream :=
  if s.started then
    s.stop .cut [.text (stopEvent s.call s.told.next "provider" "stream_interrupted"
      ("the provider's stream ended before the answer was complete; what was sent is charged; request "
        ++ s.call.request))]
  else s.lose read (cause.getD .malformed)

def overflow (s : Stream) : Stream :=
  s.begin_.stop .tooLarge [.text (errorEvent s.call.kind "gateway" "stream_too_large"
    ("the provider's answer is longer than the gateway forwards in one stream, so it was cut; "
      ++ "what was sent is charged; request " ++ s.call.request))]

/-! ## The events -/

def sizeOf (ps : List Piece) : Nat :=
  ps.foldl (fun n p => n + (match p with | .text s => s.utf8ByteSize | .seal _ _ s => s.utf8ByteSize)) 0

def hold (s : Stream) (read : String → Option Json) (ev : String) : Stream :=
  if s.holding + ev.utf8ByteSize ≤ s.lineCap then
    { s with held := s.held.push ev, holding := s.holding + ev.utf8ByteSize }
  else if s.turn.isSome then s.contradict read
  else s

/-- An event of a conversation that is kept, as its client may read it. -/
def kept (s : Stream) (read : String → Option Json) (ev : String) : Option (Stream × Option String) :=
  match s.turn with
  | none => some (s, some ev)
  | some (k, t) => do
    let e ← readLines ev
    let (t, ev) ← t.event k s.call.kind read (String.intercalate "\n" e.data.toList).trimAscii.toString
    pure ({ s with turn := some (k, t) }, ev)

/-- The answer's own end came in the turn that is kept. -/
def finishing (s : Stream) : Bool := (s.turn.map (·.2.finish)).getD false

/-- One event for the client. `content`: the answer has content by now; `error`: the core's reading
of an event that says the provider failed. -/
def take (s : Stream) (read : String → Option Json) (content : Bool) (error : Option Members) (ev : String) : Stream :=
  if s.done then s else
  match s.kept read ev with
  | none => s.contradict read
  | some (s, none) => s
  | some (s, some ev) =>
  let next := s.told.next
  let (told, shown) := event s.call read s.told ev
  let s := { s with told }
  match shown with
  | .nothing => s
  | .refused => s.refuse read
  | .failure ps =>
    if s.started then s.stop .failed ps
    else s.lose read (match error with | some e => .core e | none => .malformed)
  | .event ps last =>
    -- An event that is kept has not been given a number yet.
    if last || s.finishing then { s with told := { told with next } }.hold read ev
    else
      let s := { s with pending := s.pending ++ ps.toArray, waiting := s.waiting + sizeOf ps }
      if s.started || content || s.lineCap < s.waiting then s.begin_ else s

/-- The content forwarded so far, against the cap. -/
def measure (s : Stream) (forwarded : Nat) : Stream :=
  if !s.done && s.cap ≠ 0 && s.cap < forwarded then s.overflow else s

/-- The text of server-sent events, cut into events, each with its blank line. -/
def events (text : String) : List String := Scan.eventsOf text

/-- The object in an event's data. -/
def dataOf (read : String → Option Json) (ev : String) : Option Members := do
  let e ← readLines ev
  (read (String.intercalate "\n" e.data.toList).trimAscii.toString).bind members

/-- The session's error event for a stream whose events contradict each other. -/
def contradicts (read : String → Option Json) (piece : String) : Bool :=
  Scan.has 'm' "alformed response".toList piece && (events piece).any fun ev =>
    match dataOf read ev with
    | some ms => match within "error" ms with
      | some e => (getStr "rule" ((within "provant" e).getD [])).startsWith "malformed response"
      | none => getStr "type" ms = "error" && (getStr "message" ms).startsWith "malformed response"
    | none => false

/-- What the core has given up is read no further. -/
def giveUp (s : Stream) (read : String → Option Json) (error : Option Members) : Stream :=
  match error with
  | some e => if s.done then s else if s.started then s.contradict read else s.lose read (.core e)
  | none => s

/-- The pieces the session translated. Before the first content its error says more than they do. -/
def translated (s : Stream) (read : String → Option Json) (r : Fed) : Stream :=
  let s := if s.started then s else s.giveUp read r.error
  ((r.pieces.foldl (fun s p =>
    if s.done then s
    else if contradicts read p then s.contradict read
    else (events p).foldl (fun s ev => s.take read true none ev) s) s).measure r.forwarded).giveUp read r.error

/-! ## The gateway's block at the end of an answer that is passed on -/

/-- The block the session made of the answer: the sealed content of its own reasoning item. -/
def blockOf (read : String → Option Json) (pieces : List String) : String :=
  ((pieces.filter fun p => p.contains ("\"" ++ blockHead)).flatMap events).findSome? (fun ev => do
    let item ← within "item" (← dataOf read ev)
    let s := getStr "encrypted_content" item
    if getStr "type" item = "reasoning" && s.startsWith blockHead then some s else none) |>.getD ""

/-- The reasoning item that carries a block: the answer shows its reasoning itself, so the item has
no summary. -/
def blockItem (request sealed : String) : Json :=
  object [("type", .str "reasoning"), ("id", .str ("rs_" ++ request)), ("summary", .arr .nil),
    ("encrypted_content", .str sealed)]

def eventText (type : String) (ms : Members) : String :=
  (Impl.Json.run ("event: " ++ type ++ "\ndata: ") [.val (object ms)]) ++ "\n\n"

/-- The closing event with the block's item at the end of the answer, after the item's own two
events. Any other event stays as it is. -/
def withBlock (read : String → Option Json) (item : Json) (outputs : Nat) (ev : String) : List String :=
  match dataOf read ev with
  | none => [ev]
  | some ms =>
    let type := getStr "type" ms
    match within "response" ms with
    | none => [ev]
    | some r =>
      if type ≠ "response.completed" ∧ type ≠ "response.incomplete" then [ev] else
      let out := ((get "output" r).map items).getD []
      let at_ := max outputs out.length
      let seq := (get "sequence_number" ms).bind Json.nat?
      let num := fun (i : Nat) => match seq with | some n => [("sequence_number", Json.nat (n + i))] | none => []
      let own := fun (t : String) (i : Nat) =>
        eventText t ([("type", .str t), ("output_index", .nat at_), ("item", item)] ++ num i)
      let r := (r.filter (·.1 ≠ "output")) ++ [("output", array (out ++ [item]))]
      let ms := (ms.filter fun m => m.1 ≠ "response" ∧ m.1 ≠ "sequence_number") ++ [("response", object r)] ++ num 2
      [own "response.output_item.added" 0, own "response.output_item.done" 1, eventText type ms]

/-- How many output items the stream has had by event `ev`. -/
def count (read : String → Option Json) (n : Nat) (ev : String) : Nat :=
  match dataOf read ev with
  | some ms => if getStr "type" ms = "response.output_item.added" then
      max n ((((get "output_index" ms).bind Json.nat?).getD 0) + 1) else n
  | none => n

/-- One event of the provider, which the session has read (`r`). -/
def passed (s : Stream) (read : String → Option Json) (r : Fed) (ev : String) : Stream :=
  if s.done then s else
  let s := if s.keeps then { s with
      block := if s.block = "" then blockOf read r.pieces else s.block, outputs := count read s.outputs ev } else s
  if r.pieces.any (contradicts read) then s.contradict read else
  ((s.take read (!r.pieces.isEmpty || (s.cap ≠ 0 && s.cap < r.forwarded)) r.error ev).measure r.forwarded).giveUp
    read r.error

/-! ## The end -/

/-- The closing events as the client will read them; none: one of them may not be shown. -/
def closed (c : Call) (read : String → Option Json) (t : Told) : List String → Option (List Piece)
  | [] => some []
  | ev :: r => match event c read t ev with
    | (t, .event ps _) => (closed c read t r).map (ps ++ ·)
    | (t, .nothing) => closed c read t r
    | _ => none

def close (s : Stream) (read : String → Option Json) : Stream :=
  let evs := if s.block = "" then s.held.toList
    else s.held.toList.flatMap (withBlock read (blockItem s.call.request s.block) s.outputs)
  match closed s.call read s.told evs with
  | none => s.refuse read
  | some ps =>
    let s := if s.pending.isEmpty then s else s.begin_
    { s with over := some .clean, last := ps, held := #[] }

/-- The end of a stream that is still open. The closing event decides whether the client has a whole
answer. -/
def ending (s : Stream) (read : String → Option Json) (r : Fed) (cause : Option Fault) : Stream :=
  let s := if s.passes then
      if r.pieces.any (contradicts read) then s.contradict read
      else if s.keeps && s.block = "" then { s with block := blockOf read r.pieces } else s
    else match cause, r.error with
      | some f, some _ => if s.started then s.translated read r else s.lose read f
      | _, _ => s.translated read r
  if s.done then s
  else if s.turn.any (fun t => !t.2.done || cause.isSome) then s.contradict read
  else if s.held.isEmpty then s.interrupt read cause
  else s.close read

/-- The provider's stream ended (`cause`: how, when it did not end as a stream ends), and so has the
session (`r`). Nothing is read from a stream whose client left before the answer began. -/
def ended (s : Stream) (read : String → Option Json) (r : Fed) (cause : Option Fault) : Stream :=
  if s.done then s else
  let s := match cause, s.started with
    | some .gone, false => s.lose read .gone
    | _, _ => s.ending read r cause
  { s with torn := cause.isSome }

/-- The answer came whole, by a connection that held: nothing about its charge is open. -/
def complete (s : Stream) : Bool := s.over = some .clean && !s.torn

/-- The charge is known: the closing event goes out only when nothing is left to charge. A turn that
is kept is stored with its charge, so it has one. -/
def settled (s : Stream) (c : Charge) : Stream :=
  let s := { s with out := #[] }
  match s.over, (if c = .nothing ∧ s.turn.isSome then .failed else c) with
  | some .clean, .failed =>
    if s.started then { s with last := [], out := #[.text (errorEvent s.call.kind "gateway" "charge_failed"
      ("the answer could not be charged, so it is not complete; request " ++ s.call.request))] }
    else { s with last := [] }
  | some .clean, _ => { s with started := true, last := [], out := s.last.toArray }
  | _, _ => s

/-! ## The bytes -/

/-- The bytes of `b` from `i` on, cut into events. `tail`, and then what stands from `at_` to `i`: the
event being read; `blank`: its line is blank so far. -/
def cut (b : ByteArray) (i at_ : Nat) (evs : Array ByteArray) (tail : ByteArray) (blank : Bool) :
    Array ByteArray × ByteArray × Bool :=
  if h : i < b.size then
    let c := b[i]
    if c = 10 then
      if blank then cut b (i + 1) (i + 1) (evs.push (tail ++ b.extract at_ (i + 1))) .empty true
      else cut b (i + 1) at_ evs tail true
    else cut b (i + 1) at_ evs tail (blank && (c = 32 || c = 13 || c = 9))
  else (evs, tail ++ b.extract at_ i, blank)
termination_by b.size - i

/-- Cuts bytes into events, each with its blank line; the event left open, and whether its line is
blank so far. -/
def split (b tail : ByteArray) (blank : Bool) : Array ByteArray × ByteArray × Bool := cut b 0 0 #[] tail blank

/-- The length of the line `b` leaves open after `n` bytes of it; none: a line is over the cap. -/
def lines (cap : Nat) (b : ByteArray) (i n : Nat) : Option Nat :=
  if cap < n then none
  else if h : i < b.size then lines cap b (i + 1) (if b[i] = 10 then 0 else n + 1)
  else some n
termination_by b.size - i

/-- What the host stores of a turn that is kept. -/
def saved (s : Stream) : Option Saved := if s.over = some .clean then s.turn.bind (·.2.saved) else none

end Stream

/-- A stream: the core's session and its public side. -/
structure Live (σ : Type) where
  core : σ
  pub : Stream

namespace Live
variable {σ : Type}

/-- A stream read no further is cut in the session too, so that its report is final. -/
def rest (x : Session σ) : Live σ → Live σ
  | ⟨core, s⟩ => if s.over.isSome then ⟨(x.finish core false).1, s⟩ else ⟨core, s⟩

/-- `s` with the text of `b` from `i` on: a byte that begins no character reads as U+FFFD. -/
def lossy (b : ByteArray) (i : Nat) (s : String) : String :=
  if h : i < b.size then
    match b.utf8DecodeChar? i with
    | some c => lossy b (i + c.utf8Size) (s.push c)
    | none => lossy b (i + 1) (s.push '\ufffd')
  else s
termination_by b.size - i
decreasing_by
  · have := c.utf8Size_pos; omega
  · omega

def textOf (b : ByteArray) : String := (String.fromUTF8? b).getD (lossy b 0 "")

/-- The provider has said its last word. What it still writes, and when it closes the connection, is no
part of the answer. -/
def whole (x : Session σ) (v : Live σ) : Bool :=
  !v.pub.done && x.whole v.core && (!v.pub.passes || !v.pub.held.isEmpty)

/-- One event of the provider's, or a part of one that is translated. After the last there is none: what
came with it in the same bytes is not read either. -/
def one (x : Session σ) (read : String → Option Json) : Live σ → ByteArray → Live σ
  | ⟨core, s⟩, ev =>
    if s.done || whole x ⟨core, s⟩ then ⟨core, s⟩ else
    match x.feed core ev with
    | (core, r) => ⟨core, if s.passes then s.passed read r (textOf ev) else s.translated read r⟩

/-- The end of the provider's answer, after what this step has written. -/
def close (x : Session σ) (read : String → Option Json) (cause : Option Fault) : Live σ → Live σ
  | ⟨core, s⟩ =>
    if s.done then ⟨core, s⟩ else
    -- A last event may lack its blank line.
    let v := if s.passes && cause.isNone && s.tail.size ≠ 0 then
        one x read ⟨core, { s with tail := .empty }⟩ (s.tail ++ "\n\n".toUTF8)
      else ⟨core, s⟩
    match v with
    | ⟨core, s⟩ =>
      if s.done then rest x ⟨core, s⟩ else
      match x.finish core (if s.passes then !s.held.isEmpty else cause.isNone) with
      | (core, r) => ⟨core, s.ended read r cause⟩

def fed (x : Session σ) (read : String → Option Json) : Live σ → ByteArray → Live σ
  | ⟨core, s⟩, b =>
    let s := { s with out := #[] }
    if s.done then ⟨core, s⟩ else
    match Stream.lines s.lineCap b 0 s.line with
    | none => rest x ⟨core, s.interrupt read (some .tooLarge)⟩
    | some n =>
      let (evs, tail, blank) := Stream.split b s.tail s.blank
      let v := evs.foldl (one x read) ⟨core, { s with line := n, tail := .empty, blank }⟩
      -- An event left open waits here to be passed on, or in the core's session to be translated.
      if s.passes then
        match v with
        | ⟨core, s⟩ =>
          let s := { s with tail }
          rest x ⟨core, if !s.done && s.lineCap < s.tail.size then s.interrupt read (some .tooLarge) else s⟩
      else rest x (if tail.size = 0 then v else one x read v tail)

/-- Bytes of the provider's stream. -/
def bytes (x : Session σ) (read : String → Option Json) (v : Live σ) (b : ByteArray) : Live σ :=
  let v := v.fed x read b
  if v.whole x then v.close x read none else v

/-- The end of the provider's stream. -/
def finish (x : Session σ) (read : String → Option Json) (cause : Option Fault) : Live σ → Live σ
  | ⟨core, s⟩ => close x read cause ⟨core, { s with out := #[] }⟩

def settled (c : Charge) : Live σ → Live σ
  | ⟨core, s⟩ => ⟨core, s.settled c⟩

end Live

end Impl.Edge
