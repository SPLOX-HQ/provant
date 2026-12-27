import Spec
import Impl.Lines
/-
Impl.Stream: real streaming -- the reader and assembler of a whole stream, the logprobs it gave, and
the three stream steps (start, feed, finish), on the chat wire and on the Responses wire. These are
the specification's functions with the bytes of a feed and of a whole stream read by `Impl.Lines`
(the unfinished line kept as a reversed list instead of the state's `ByteArray` converted to a list
and back at every byte).

Contract: `streamRead_eq` (a whole stream read and assembled into its reply, `decodeRead`),
`streamDecode_eq` (the same, refused as contradicting exactly when its session ends so),
`streamLogprobs_eq` (the logprobs it gave), `streamInitial_eq` (the first state of a stream),
`streamFeed_eq` (bytes that arrived: the next state, the client pieces to send now, the fallback
error), `streamClose_eq` (the transport ended), `streamRefusal_eq` (the unsupported_feature error of
a module whose streams are not read as they arrive), `respFeed_eq` and `respClose_eq` (the same two
steps on the Responses wire): each returns what the specification returns for every argument.
-/
namespace Impl

/-- `Spec.Stream.coreRun` with the bytes read by `Lines.bytes`. -/
def coreRunL (m : Spec.Module) : Spec.StreamInput → Spec.Stream.St × List Spec.Stream.Delta × Option Spec.Fail
  | .text cs => Lines.bytes m { Spec.Stream.start m with wire := .responses 0 none } (String.join cs).toUTF8.data.toList
  | .events fs => Spec.Stream.frames m { Spec.Stream.start m with wire := .responses 0 none } fs

theorem coreRunL_eq (m : Spec.Module) (x : Spec.StreamInput) : coreRunL m x = Spec.Stream.coreRun m x := by
  cases x <;> simp only [coreRunL, Spec.Stream.coreRun, Lines.bytes_eq]

/-- `Spec.Stream.agrees` on `coreRunL`. -/
def agreesL (p : Spec.Profile) (c : Spec.Conversation) (u : Option String) (x : Spec.StreamInput)
    (y : Spec.Reply) : Bool :=
  let (st, _, f) := coreRunL p.module x
  f.isNone &&
    match Spec.Stream.raw st with
    | .ok r =>
      match Spec.finish p c u r with
      | .ok y' => decide (y'.withUsage (Spec.clientUsage p.module (.obj st.reported)) = y)
          && (Spec.Stream.rest p c st y).isSome
      | .error _ => false
    | .error _ => false

theorem agreesL_eq (p : Spec.Profile) (c : Spec.Conversation) (u : Option String) (x : Spec.StreamInput)
    (y : Spec.Reply) : agreesL p c u x y = Spec.Stream.agrees p c u x y := by
  simp only [agreesL, Spec.Stream.agrees, coreRunL_eq]
  rfl

/-- `Spec.Stream.decodeRead` on `agreesL`. -/
def streamRead (p : Spec.Profile) (c : Spec.Conversation) (u : Option String)
    (x : Spec.StreamInput) : Except Spec.NeutralError Spec.Reply :=
  match Spec.decodeStream p c u x with
  | .error e => .error e
  | .ok y =>
    if p.module = .geminiInteractions then .ok y
    else if agreesL p c u x y && Spec.Stream.Readback.readsBack p c u x y then .ok y
    else .error (Spec.malformed p "a stream whose events do not add up as they arrive")

/-- `Spec.Stream.decodeStream` on `streamRead`. -/
def streamDecode (p : Spec.Profile) (c : Spec.Conversation) (u : Option String)
    (x : Spec.StreamInput) : Except Spec.NeutralError Spec.Reply :=
  let old := streamRead p c u x
  match x with
  | .events _ => old
  | .text cs =>
    if p.module = .geminiInteractions then old else
    let mal := match old with
      | .error e => Spec.Stream.Readback.saysMal e
      | .ok _ => false
    if Spec.Stream.Readback.endsMal p c u (String.join cs) then
      (if mal then old else .error (Spec.malformed p Spec.Stream.Readback.contradiction))
    else if mal then .error (Spec.malformed { p with hideProvider := true } "a stream that does not add up to its reply")
    else old

/-- `Spec.Stream.streamLogprobs` on `coreRunL`. -/
def streamLogprobs (m : Spec.Module) (x : Spec.StreamInput) : Option Spec.Json :=
  Spec.Stream.joinLogprobs ((coreRunL m x).2.1.filterMap fun d => match d with
    | .logprobs j => some j
    | _ => none)

def streamInitial (p : Spec.Profile) (c : Spec.Conversation) (s : Spec.Settings) (model : String)
    (stamp : Spec.ReplyMeta) (route : Option String) : Spec.StreamState :=
  Spec.Stream.initial p c s model stamp route

/-- `Spec.Stream.feed` with the bytes read by `Lines.bytes`. -/
def streamFeed (st : Spec.StreamState) (b : ByteArray) :
    Spec.StreamState × List String × Option Spec.NeutralError :=
  if st.phase ≠ .streaming then (st, [], none) else
  let (c, ds, f) := Lines.bytes st.setup.profile.module st b.data.toList
  let ps := Spec.Stream.pieces st.setup st.started ds
  match f with
  | none => (Spec.Stream.back st c, ps, none)
  | some f =>
    let (st', ps', fb) := Spec.Stream.fail (Spec.Stream.back st c) (f.error st.setup.profile)
    (st', ps ++ ps', fb)

def streamClose (st : Spec.StreamState) (o : Spec.StreamEnd) :
    Spec.StreamState × List String × Option Spec.NeutralError :=
  Spec.Stream.close st o

def streamRefusal (p : Spec.Profile) : Spec.NeutralError :=
  Spec.gatewayError p .unsupportedFeature Spec.ErrorClass.unsupportedFeature.status
    "Interactions streams are not read as they arrive" (some "stream") none

/-- `Spec.Stream.Resp.feed` with the bytes read by `Lines.bytes`. -/
def respFeed (st : Spec.StreamState) (b : ByteArray) :
    Spec.StreamState × List String × Option Spec.NeutralError :=
  if st.phase ≠ .streaming then (st, [], none) else
  let (c, ds, f) := Lines.bytes st.setup.profile.module st b.data.toList
  let os := Spec.Stream.Resp.itemsOf st
  let evs := Spec.Stream.Resp.render st.setup os ds
  let os' := ds.foldl (Spec.Stream.Resp.step st.setup) os
  let st' := { Spec.Stream.back st c with wire := st.wire }
  match f with
  | none =>
    let (st'', ps) := Spec.Stream.Resp.emit st' evs (Spec.Stream.Resp.openMsg os')
    (st'', ps, none)
  | some f => Spec.Stream.Resp.fail st' os' evs (f.error st.setup.profile)

def respClose (st : Spec.StreamState) (o : Spec.StreamEnd) :
    Spec.StreamState × List String × Option Spec.NeutralError :=
  Spec.Stream.Resp.close st o

theorem streamRead_eq (p : Spec.Profile) (c : Spec.Conversation) (u : Option String)
    (x : Spec.StreamInput) : streamRead p c u x = Spec.Stream.decodeRead p c u x := by
  simp only [streamRead, Spec.Stream.decodeRead, agreesL_eq]
  rfl

theorem streamDecode_eq (p : Spec.Profile) (c : Spec.Conversation) (u : Option String)
    (x : Spec.StreamInput) : streamDecode p c u x = Spec.Stream.decodeStream p c u x := by
  simp only [streamDecode, Spec.Stream.decodeStream, streamRead_eq]
  rfl

theorem streamLogprobs_eq (m : Spec.Module) (x : Spec.StreamInput) :
    streamLogprobs m x = Spec.Stream.streamLogprobs m x := by
  simp only [streamLogprobs, Spec.Stream.streamLogprobs, coreRunL_eq]
  rfl

theorem streamInitial_eq (p : Spec.Profile) (c : Spec.Conversation) (s : Spec.Settings) (model : String)
    (stamp : Spec.ReplyMeta) (route : Option String) :
    streamInitial p c s model stamp route = Spec.Stream.initial p c s model stamp route := rfl

theorem streamFeed_eq (st : Spec.StreamState) (b : ByteArray) :
    streamFeed st b = Spec.Stream.feed st b := by
  simp only [streamFeed, Spec.Stream.feed, Lines.bytes_eq]
  rfl

theorem streamClose_eq (st : Spec.StreamState) (o : Spec.StreamEnd) :
    streamClose st o = Spec.Stream.close st o := rfl

theorem streamRefusal_eq (p : Spec.Profile) :
    streamRefusal p = Spec.gatewayError p .unsupportedFeature Spec.ErrorClass.unsupportedFeature.status
      "Interactions streams are not read as they arrive" (some "stream") none := rfl

theorem respFeed_eq (st : Spec.StreamState) (b : ByteArray) : respFeed st b = Spec.Stream.Resp.feed st b := by
  simp only [respFeed, Spec.Stream.Resp.feed, Lines.bytes_eq]
  rfl

theorem respClose_eq (st : Spec.StreamState) (o : Spec.StreamEnd) :
    respClose st o = Spec.Stream.Resp.close st o := rfl

end Impl
