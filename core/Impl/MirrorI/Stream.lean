import Impl.Core
import Impl.Prim.Types
import Impl.Prim.Json
import Impl.Mirror.JsonB
import Impl.Prim.Sha256
import Impl.Mirror.Sha256B
import Impl.Prim.Seal
import Impl.Mirror.SealB
import Impl.Mirror.Errors
import Impl.Prim.Errors
import Impl.Mirror.ErrorsB
import Impl.Mirror.Wire
import Impl.Prim.Wire
import Impl.Mirror.WireB
import Impl.Mirror.Anthropic
import Impl.Prim.Anthropic
import Impl.Mirror.AnthropicB
import Impl.Mirror.Gemini
import Impl.Prim.Gemini
import Impl.Mirror.GeminiB
import Impl.Mirror.Responses
import Impl.Prim.Responses
import Impl.Mirror.ResponsesB
import Impl.Mirror.Converse
import Impl.Mirror.Interactions
import Impl.Prim.Interactions
import Impl.Mirror.InteractionsB
import Impl.Mirror.Chat
import Impl.Prim.Chat
import Impl.Mirror.ChatB
import Impl.Mirror.Cohere
import Impl.Prim.Cohere
import Impl.Mirror.CohereB
import Impl.Mirror.Ollama
import Impl.Prim.Ollama
import Impl.Mirror.OllamaB
import Impl.Mirror.Gateway
import Impl.Mirror.Client
import Impl.Prim.Client
import Impl.Mirror.ClientB
import Impl.Prim.Routed
import Impl.Mirror.RoutedB
import Impl.Mirror.Config
import Impl.Prim.Config
import Impl.Mirror.ConfigB
import Impl.Mirror.Router
import Impl.Mirror.Usage
import Impl.Mirror.Explain
import Impl.Mirror.StreamCore
import Impl.Prim.StreamCore
import Impl.Mirror.StreamCoreB
import Impl.Mirror.StreamEvents
import Impl.Prim.StreamEvents
import Impl.Mirror.StreamEventsB
import Impl.Mirror.Stream
import Impl.Prim.Stream
import Impl.Mirror.StreamB
import Impl.Mirror.Billing
import Impl.Prim.Billing
import Impl.Mirror.BillingB
import Impl.Prim.Ledger
import Impl.Mirror.LedgerB
import Impl.Prim.Handle
import Impl.Mirror.HandleB
import Impl.Prim.Report
import Impl.Mirror.ReportB
import Impl.Mirror.ReportMerge
import Impl.Mirror.Embeddings
import Impl.Mirror.ResponsesApi
import Impl.Mirror.ResponsesStream
import Impl.Prim.ResponsesStream
import Impl.Mirror.ResponsesStreamB
import Impl.Mirror.Answer
import Impl.Mirror.Top
import Impl.Prim.Lenient
import Impl.PrimI.Lines
import Impl.MirrorI.LinesB
import Impl.MirrorI.Readback

/-
Impl.MirrorI.Stream: the definitions of Impl.Stream that reach a recursion whose depth grows with
the input, written again on loops. Each `f` is here as `fR`, which calls the R versions (the loops
themselves are in Impl/Prim and Impl/PrimI), and `fR_eq : @fR = @f` proves the two equal. Maintained
by hand: a change of `f` needs the same change here, and the proof fails until it is made.

Some are more than copies. `coreRunLR`, `streamFeedR` and `respFeedR` hand the feed's `ByteArray` to
`Lines.bytesB` (read by index, Impl/PrimI/Lines.lean) instead of its list of bytes to
`Lines.bytesR`; their `_eq` theorems are proved through `Lines.bytesB_eq`. `streamInitialR`,
`streamCloseR` and `respCloseR` take the prefix hash of the issuer tag from the incremental SHA-256
of Impl/Seal.lean (`Impl.fast_hash`) instead of `Spec.Sha256` (`StreamS.issuerS_eq`,
`StreamS.closeS_eq`, `StreamS.respCloseS_eq`).

`streamFeedR` reads the setup and `started` of the state before it hands the state to
`Lines.bytesB`, and puts the setup back itself (`Stream.back`), so that the state of a feed is not
kept alive while its events update it in place.
-/

namespace Impl.StreamS
open Spec Spec.Stream

/-- `Spec.issuerR`, the prefix hash by the incremental SHA-256 of Impl/Seal.lean. -/
def issuerS (p : Profile) (c : Conversation) (u : Option String) : Tag :=
  Impl.issuerWith Impl.Seal.hashDigest p c u

theorem issuerS_eq : issuerS = Spec.issuerR := by
  funext p c u
  rw [Spec.issuerR_eq, issuerS, Impl.fast_hash]
  rfl

/-- `Spec.finishR` on `issuerS`. -/
def finishS (p : Profile) (c : Conversation) (u : Option String) : Reply → Except NeutralError Reply
  | .turn t r us =>
    let ps := (indexedR t.parts).filterMap
      (finishPart (issuerS p c u) c.turns.length (idMapR c (wireR p.module).idOk))
    if ps = [] ∧ (r = .other ∨ r = .toolUse) then .error (malformed p "a turn with no part")
    else .ok (.turn ⟨.assistant, ps⟩ r us)
  | .refused why code => .ok (.refused why (if p.hideProvider then none else code))

theorem finishS_eq : finishS = Spec.finishR := by
  funext p c u r
  cases r <;> simp only [finishS, Spec.finishR, issuerS_eq]

/-- `Spec.Stream.closeR` on `finishS`. -/
def closeS (st : St) (o : StreamEnd) : St × List String × Option NeutralError :=
  let p := st.setup.profile
  let su := st.setup
  if st.phase ≠ .streaming then (st, [], none) else
  match o with
  | .providerError e => failR st (mapErrorR p e)
  | _ =>
    match rawR (core st) with
    | .error f => failR st (f.errorR p)
    | .ok r =>
      match finishS p su.conversation su.settings.endUser r with
      | .error e => failR st e
      | .ok r =>
        let r := r.withUsage (clientUsageR p.module (.obj st.reported))
        match restR p su.conversation st r with
        | none => failR st (malformed p "a stream whose events do not add up as they arrive")
        | some ds => let (st, ps) := finalR st r ds; (st, ps, none)

theorem closeS_eq : closeS = Spec.Stream.closeR := by
  funext st o
  simp only [closeS, Spec.Stream.closeR, finishS_eq]
  rfl

/-- `Spec.Stream.Resp.closeR` on `finishS`. -/
def respCloseS (st : St) (o : StreamEnd) : St × List String × Option NeutralError :=
  let p := st.setup.profile
  let su := st.setup
  if st.phase ≠ .streaming then (st, [], none) else
  match o with
  | .providerError e => Resp.failR st (Resp.itemsOfR st) [] (mapErrorR p e)
  | _ =>
    match rawR (core st) with
    | .error f => Resp.failR st (Resp.itemsOfR st) [] (f.errorR p)
    | .ok r =>
      match finishS p su.conversation su.settings.endUser r with
      | .error e => Resp.failR st (Resp.itemsOfR st) [] e
      | .ok r =>
        let r := r.withUsage (clientUsageR p.module (.obj st.reported))
        match restR p su.conversation st r with
        | none => Resp.failR st (Resp.itemsOfR st) [] (malformed p "a stream whose events do not add up as they arrive")
        | some ds => let (st, ps) := Resp.finalR st r ds; (st, ps, none)

theorem respCloseS_eq : respCloseS = Spec.Stream.Resp.closeR := by
  funext st o
  simp only [respCloseS, Spec.Stream.Resp.closeR, finishS_eq]
  rfl

end Impl.StreamS

namespace Impl

def coreRunLR (m : Spec.Module) : Spec.StreamInput → Spec.Stream.St × List Spec.Stream.Delta × Option Spec.Fail
  | .text cs => Lines.bytesB m { Spec.Stream.start m with wire := .responses 0 none } (String.join cs).toUTF8
  | .events fs => Spec.Stream.framesR m { Spec.Stream.start m with wire := .responses 0 none } fs

theorem coreRunLR_eq : @_root_.Impl.coreRunLR = @_root_.Impl.coreRunL := by
  first
  | (delta _root_.Impl.coreRunLR; (try simp only [Impl.Lines.bytesB_eq, Impl.Lines.bytesR_eq, Spec.Stream.framesR_eq]); (try rfl); done)
  | (delta _root_.Impl.coreRunLR _root_.Impl.coreRunL; (try simp only [Impl.Lines.bytesB_eq, Impl.Lines.bytesR_eq, Spec.Stream.framesR_eq]); (try rfl); done)
  | (delta _root_.Impl.coreRunLR _root_.Impl.coreRunLR._f _root_.Impl.coreRunL _root_.Impl.coreRunL._f; (try simp only [Impl.Lines.bytesB_eq, Impl.Lines.bytesR_eq, Spec.Stream.framesR_eq]); (try rfl); done)
  | (delta _root_.Impl.coreRunLR _root_.Impl.coreRunLR._unary _root_.Impl.coreRunL _root_.Impl.coreRunL._unary; (try simp only [Impl.Lines.bytesB_eq, Impl.Lines.bytesR_eq, Spec.Stream.framesR_eq]); (try rfl); done)

def agreesLR (p : Spec.Profile) (c : Spec.Conversation) (u : Option String) (x : Spec.StreamInput)
    (y : Spec.Reply) : Bool :=
  let (st, _, f) := coreRunLR p.module x
  f.isNone &&
    match Spec.Stream.rawR st with
    | .ok r =>
      match Spec.finishR p c u r with
      | .ok y' => decide (y'.withUsage (Spec.clientUsageR p.module (.obj st.reported)) = y)
          && (Spec.Stream.restR p c st y).isSome
      | .error _ => false
    | .error _ => false

theorem agreesLR_eq : @_root_.Impl.agreesLR = @_root_.Impl.agreesL := by
  first
  | (delta _root_.Impl.agreesLR; (try simp only [Impl.coreRunLR_eq, Spec.Stream.rawR_eq, Spec.Stream.restR_eq, Spec.clientUsageR_eq, Spec.finishR_eq]); (try rfl); done)
  | (delta _root_.Impl.agreesLR _root_.Impl.agreesL; (try simp only [Impl.coreRunLR_eq, Spec.Stream.rawR_eq, Spec.Stream.restR_eq, Spec.clientUsageR_eq, Spec.finishR_eq]); (try rfl); done)
  | (delta _root_.Impl.agreesLR _root_.Impl.agreesLR._f _root_.Impl.agreesL _root_.Impl.agreesL._f; (try simp only [Impl.coreRunLR_eq, Spec.Stream.rawR_eq, Spec.Stream.restR_eq, Spec.clientUsageR_eq, Spec.finishR_eq]); (try rfl); done)
  | (delta _root_.Impl.agreesLR _root_.Impl.agreesLR._unary _root_.Impl.agreesL _root_.Impl.agreesL._unary; (try simp only [Impl.coreRunLR_eq, Spec.Stream.rawR_eq, Spec.Stream.restR_eq, Spec.clientUsageR_eq, Spec.finishR_eq]); (try rfl); done)

def streamReadR (p : Spec.Profile) (c : Spec.Conversation) (u : Option String)
    (x : Spec.StreamInput) : Except Spec.NeutralError Spec.Reply :=
  match Spec.decodeStreamR p c u x with
  | .error e => .error e
  | .ok y =>
    if p.module = .geminiInteractions then .ok y
    else if agreesLR p c u x y && Spec.Stream.Readback.readsBackR p c u x y then .ok y
    else .error (Spec.malformed p "a stream whose events do not add up as they arrive")

theorem streamReadR_eq : @_root_.Impl.streamReadR = @_root_.Impl.streamRead := by
  funext p c u x
  simp only [streamReadR, streamRead, Impl.agreesLR_eq, Spec.Stream.Readback.readsBackR_eq,
    Spec.decodeStreamR_eq]
  rfl

def streamDecodeR (p : Spec.Profile) (c : Spec.Conversation) (u : Option String)
    (x : Spec.StreamInput) : Except Spec.NeutralError Spec.Reply :=
  let old := streamReadR p c u x
  match x with
  | .events _ => old
  | .text cs =>
    if p.module = .geminiInteractions then old else
    let mal := match old with
      | .error e => Spec.Stream.Readback.saysMal e
      | .ok _ => false
    if Spec.Stream.Readback.endsMalR p c u (String.join cs) then
      (if mal then old else .error (Spec.malformed p Spec.Stream.Readback.contradiction))
    else if mal then .error (Spec.malformed { p with hideProvider := true } "a stream that does not add up to its reply")
    else old

theorem streamDecodeR_eq : @_root_.Impl.streamDecodeR = @_root_.Impl.streamDecode := by
  funext p c u x
  simp only [streamDecodeR, streamDecode, streamReadR_eq, Spec.Stream.Readback.endsMalR_eq]
  rfl

def streamLogprobsR (m : Spec.Module) (x : Spec.StreamInput) : Option Spec.Json :=
  Spec.Stream.joinLogprobsR ((coreRunLR m x).2.1.filterMap fun d => match d with
    | .logprobs j => some j
    | _ => none)

theorem streamLogprobsR_eq : @_root_.Impl.streamLogprobsR = @_root_.Impl.streamLogprobs := by
  first
  | (delta _root_.Impl.streamLogprobsR; (try simp only [Impl.coreRunLR_eq, Spec.Stream.joinLogprobsR_eq]); (try rfl); done)
  | (delta _root_.Impl.streamLogprobsR _root_.Impl.streamLogprobs; (try simp only [Impl.coreRunLR_eq, Spec.Stream.joinLogprobsR_eq]); (try rfl); done)
  | (delta _root_.Impl.streamLogprobsR _root_.Impl.streamLogprobsR._f _root_.Impl.streamLogprobs _root_.Impl.streamLogprobs._f; (try simp only [Impl.coreRunLR_eq, Spec.Stream.joinLogprobsR_eq]); (try rfl); done)
  | (delta _root_.Impl.streamLogprobsR _root_.Impl.streamLogprobsR._unary _root_.Impl.streamLogprobs _root_.Impl.streamLogprobs._unary; (try simp only [Impl.coreRunLR_eq, Spec.Stream.joinLogprobsR_eq]); (try rfl); done)

def streamInitialR (p : Spec.Profile) (c : Spec.Conversation) (s : Spec.Settings) (model : String)
    (stamp : Spec.ReplyMeta) (route : Option String) : Spec.StreamState :=
  { Spec.Stream.start p.module with setup := ⟨p, c, s, model, stamp, route, StreamS.issuerS p c s.endUser⟩ }

theorem streamInitialR_eq : @_root_.Impl.streamInitialR = @_root_.Impl.streamInitial := by
  funext p c s model stamp route
  simp only [streamInitialR, streamInitial, Spec.Stream.initial, StreamS.issuerS_eq, Spec.issuerR_eq]

def streamFeedR (st : Spec.StreamState) (b : ByteArray) :
    Spec.StreamState × List String × Option Spec.NeutralError :=
  if st.phase ≠ .streaming then (st, [], none) else
  let setup := st.setup
  let started := st.started
  let (c, ds, f) := Lines.bytesB setup.profile.module st b
  let ps := Spec.Stream.piecesR setup started ds
  match f with
  | none => ({ c with setup := setup }, ps, none)
  | some f =>
    let (st', ps', fb) := Spec.Stream.failR { c with setup := setup } (f.errorR setup.profile)
    (st', ps ++ ps', fb)

theorem streamFeedR_eq : @_root_.Impl.streamFeedR = @_root_.Impl.streamFeed := by
  first
  | (delta _root_.Impl.streamFeedR; (try simp only [Impl.Lines.bytesB_eq, Impl.Lines.bytesR_eq, Spec.Fail.errorR_eq, Spec.Stream.failR_eq, Spec.Stream.piecesR_eq]); (try rfl); done)
  | (delta _root_.Impl.streamFeedR _root_.Impl.streamFeed; (try simp only [Impl.Lines.bytesB_eq, Impl.Lines.bytesR_eq, Spec.Fail.errorR_eq, Spec.Stream.failR_eq, Spec.Stream.piecesR_eq]); (try rfl); done)
  | (delta _root_.Impl.streamFeedR _root_.Impl.streamFeedR._f _root_.Impl.streamFeed _root_.Impl.streamFeed._f; (try simp only [Impl.Lines.bytesB_eq, Impl.Lines.bytesR_eq, Spec.Fail.errorR_eq, Spec.Stream.failR_eq, Spec.Stream.piecesR_eq]); (try rfl); done)
  | (delta _root_.Impl.streamFeedR _root_.Impl.streamFeedR._unary _root_.Impl.streamFeed _root_.Impl.streamFeed._unary; (try simp only [Impl.Lines.bytesB_eq, Impl.Lines.bytesR_eq, Spec.Fail.errorR_eq, Spec.Stream.failR_eq, Spec.Stream.piecesR_eq]); (try rfl); done)

def streamCloseR (st : Spec.StreamState) (o : Spec.StreamEnd) :
    Spec.StreamState × List String × Option Spec.NeutralError :=
  StreamS.closeS st o

theorem streamCloseR_eq : @_root_.Impl.streamCloseR = @_root_.Impl.streamClose := by
  funext st o
  rw [streamCloseR, streamClose, StreamS.closeS_eq, Spec.Stream.closeR_eq]

def respFeedR (st : Spec.StreamState) (b : ByteArray) :
    Spec.StreamState × List String × Option Spec.NeutralError :=
  if st.phase ≠ .streaming then (st, [], none) else
  let (c, ds, f) := Lines.bytesB st.setup.profile.module st b
  let os := Spec.Stream.Resp.itemsOfR st
  let evs := Spec.Stream.Resp.renderR st.setup os ds
  let os' := ds.foldl (Spec.Stream.Resp.stepR st.setup) os
  let st' := { Spec.Stream.back st c with wire := st.wire }
  match f with
  | none =>
    let (st'', ps) := Spec.Stream.Resp.emitR st' evs (Spec.Stream.Resp.openMsg os')
    (st'', ps, none)
  | some f => Spec.Stream.Resp.failR st' os' evs (f.errorR st.setup.profile)

theorem respFeedR_eq : @_root_.Impl.respFeedR = @_root_.Impl.respFeed := by
  first
  | (delta _root_.Impl.respFeedR; (try simp only [Impl.Lines.bytesB_eq, Impl.Lines.bytesR_eq, Spec.Fail.errorR_eq, Spec.Stream.Resp.emitR_eq, Spec.Stream.Resp.failR_eq, Spec.Stream.Resp.itemsOfR_eq, Spec.Stream.Resp.renderR_eq, Spec.Stream.Resp.stepR_eq]); (try rfl); done)
  | (delta _root_.Impl.respFeedR _root_.Impl.respFeed; (try simp only [Impl.Lines.bytesB_eq, Impl.Lines.bytesR_eq, Spec.Fail.errorR_eq, Spec.Stream.Resp.emitR_eq, Spec.Stream.Resp.failR_eq, Spec.Stream.Resp.itemsOfR_eq, Spec.Stream.Resp.renderR_eq, Spec.Stream.Resp.stepR_eq]); (try rfl); done)
  | (delta _root_.Impl.respFeedR _root_.Impl.respFeedR._f _root_.Impl.respFeed _root_.Impl.respFeed._f; (try simp only [Impl.Lines.bytesB_eq, Impl.Lines.bytesR_eq, Spec.Fail.errorR_eq, Spec.Stream.Resp.emitR_eq, Spec.Stream.Resp.failR_eq, Spec.Stream.Resp.itemsOfR_eq, Spec.Stream.Resp.renderR_eq, Spec.Stream.Resp.stepR_eq]); (try rfl); done)
  | (delta _root_.Impl.respFeedR _root_.Impl.respFeedR._unary _root_.Impl.respFeed _root_.Impl.respFeed._unary; (try simp only [Impl.Lines.bytesB_eq, Impl.Lines.bytesR_eq, Spec.Fail.errorR_eq, Spec.Stream.Resp.emitR_eq, Spec.Stream.Resp.failR_eq, Spec.Stream.Resp.itemsOfR_eq, Spec.Stream.Resp.renderR_eq, Spec.Stream.Resp.stepR_eq]); (try rfl); done)

def respCloseR (st : Spec.StreamState) (o : Spec.StreamEnd) :
    Spec.StreamState × List String × Option Spec.NeutralError :=
  StreamS.respCloseS st o

theorem respCloseR_eq : @_root_.Impl.respCloseR = @_root_.Impl.respClose := by
  funext st o
  rw [respCloseR, respClose, StreamS.respCloseS_eq, Spec.Stream.Resp.closeR_eq]

end Impl
