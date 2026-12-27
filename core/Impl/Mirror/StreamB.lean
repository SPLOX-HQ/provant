import Spec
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
import Impl.Prim.Lenient
import Impl.Mirror.Client
import Impl.Prim.Client
import Impl.Mirror.ClientB
import Impl.Prim.Routed
import Impl.Mirror.RoutedB
import Impl.Mirror.StreamCore
import Impl.Prim.StreamCore
import Impl.Mirror.StreamCoreB
import Impl.Mirror.StreamEvents
import Impl.Prim.StreamEvents
import Impl.Mirror.StreamEventsB
import Impl.Prim.Stream
import Impl.Mirror.Stream

/-
Impl.Mirror.StreamB: the definitions of Spec.Stream that reach a recursion whose depth grows with
the input, written again on loops. Each `f` is here as `fR`, which calls the R versions (the loops
themselves are in Impl/Prim and Impl/PrimI), and `fR_eq : @fR = @f` proves the two equal. Maintained
by hand: a change of `f` needs the same change here, and the proof fails until it is made.
-/

namespace Spec.Stream

open Json

def restR (p : Profile) (c : Conversation) (st : St) (r : Reply) : Option (List Delta) :=
  match r with
  | .refused .. => some []
  | .turn t _ _ =>
    let calls := Client.calls t
    if st.calls.size > calls.length then none else
    match unshownR p st (Client.content t), restCallsR p c st 0 calls with
    | some text, some ds => some ((if text = "" then [] else [Delta.text text]) ++ ds)
    | _, _ => none

theorem restR_eq : @_root_.Spec.Stream.restR = @_root_.Spec.Stream.rest := by
  first
  | (delta _root_.Spec.Stream.restR; (try simp only [Spec.Stream.restCallsR_eq, Spec.Stream.unshownR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.restR _root_.Spec.Stream.rest; (try simp only [Spec.Stream.restCallsR_eq, Spec.Stream.unshownR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.restR _root_.Spec.Stream.restR._f _root_.Spec.Stream.rest _root_.Spec.Stream.rest._f; (try simp only [Spec.Stream.restCallsR_eq, Spec.Stream.unshownR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.restR _root_.Spec.Stream.restR._unary _root_.Spec.Stream.rest _root_.Spec.Stream.rest._unary; (try simp only [Spec.Stream.restCallsR_eq, Spec.Stream.unshownR_eq]); (try rfl); done)

def coreRunR (m : Module) : StreamInput → St × List Delta × Option Fail
  | .text cs => bytesR m { start m with wire := .responses 0 none } (String.join cs).toUTF8.data.toList
  | .events fs => framesR m { start m with wire := .responses 0 none } fs

theorem coreRunR_eq : @_root_.Spec.Stream.coreRunR = @_root_.Spec.Stream.coreRun := by
  first
  | (delta _root_.Spec.Stream.coreRunR; (try simp only [Spec.Stream.bytesR_eq, Spec.Stream.framesR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.coreRunR _root_.Spec.Stream.coreRun; (try simp only [Spec.Stream.bytesR_eq, Spec.Stream.framesR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.coreRunR _root_.Spec.Stream.coreRunR._f _root_.Spec.Stream.coreRun _root_.Spec.Stream.coreRun._f; (try simp only [Spec.Stream.bytesR_eq, Spec.Stream.framesR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.coreRunR _root_.Spec.Stream.coreRunR._unary _root_.Spec.Stream.coreRun _root_.Spec.Stream.coreRun._unary; (try simp only [Spec.Stream.bytesR_eq, Spec.Stream.framesR_eq]); (try rfl); done)

def agreesR (p : Profile) (c : Conversation) (u : Option String) (x : StreamInput) (y : Reply) : Bool :=
  let (st, _, f) := coreRunR p.module x
  f.isNone &&
    match rawR st with
    | .ok r =>
      match finishR p c u r with
      | .ok y' => _root_.Decidable.decide (y'.withUsage (clientUsageR p.module (.obj st.reported)) = y) && (restR p c st y).isSome
      | .error _ => false
    | .error _ => false

theorem agreesR_eq : @_root_.Spec.Stream.agreesR = @_root_.Spec.Stream.agrees := by
  first
  | (delta _root_.Spec.Stream.agreesR; (try simp only [Spec.Stream.coreRunR_eq, Spec.Stream.rawR_eq, Spec.Stream.restR_eq, Spec.clientUsageR_eq, Spec.finishR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.agreesR _root_.Spec.Stream.agrees; (try simp only [Spec.Stream.coreRunR_eq, Spec.Stream.rawR_eq, Spec.Stream.restR_eq, Spec.clientUsageR_eq, Spec.finishR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.agreesR _root_.Spec.Stream.agreesR._f _root_.Spec.Stream.agrees _root_.Spec.Stream.agrees._f; (try simp only [Spec.Stream.coreRunR_eq, Spec.Stream.rawR_eq, Spec.Stream.restR_eq, Spec.clientUsageR_eq, Spec.finishR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.agreesR _root_.Spec.Stream.agreesR._unary _root_.Spec.Stream.agrees _root_.Spec.Stream.agrees._unary; (try simp only [Spec.Stream.coreRunR_eq, Spec.Stream.rawR_eq, Spec.Stream.restR_eq, Spec.clientUsageR_eq, Spec.finishR_eq]); (try rfl); done)

def decodeReadR (p : Profile) (c : Conversation) (u : Option String) (x : StreamInput) :
    Except NeutralError Reply :=
  match Spec.decodeStreamR p c u x with
  | .error e => .error e
  | .ok y =>
    if p.module = .geminiInteractions then .ok y
    else if agreesR p c u x y && Readback.readsBack p c u x y then .ok y
    else .error (malformed p "a stream whose events do not add up as they arrive")

theorem decodeReadR_eq : @_root_.Spec.Stream.decodeReadR = @_root_.Spec.Stream.decodeRead := by
  funext p c u x
  simp only [decodeReadR, decodeRead, Spec.Stream.agreesR_eq, Spec.decodeStreamR_eq]
  rfl

def decodeStreamR (p : Profile) (c : Conversation) (u : Option String) (x : StreamInput) :
    Except NeutralError Reply :=
  let old := decodeReadR p c u x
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

theorem decodeStreamR_eq : @_root_.Spec.Stream.decodeStreamR = @_root_.Spec.Stream.decodeStream := by
  funext p c u x
  simp only [decodeStreamR, decodeStream, decodeReadR_eq]
  rfl

def streamLogprobsR (m : Module) (x : StreamInput) : Option Json :=
  joinLogprobsR ((coreRunR m x).2.1.filterMap fun d => match d with
    | .logprobs j => some j
    | _ => none)

theorem streamLogprobsR_eq : @_root_.Spec.Stream.streamLogprobsR = @_root_.Spec.Stream.streamLogprobs := by
  first
  | (delta _root_.Spec.Stream.streamLogprobsR; (try simp only [Spec.Stream.coreRunR_eq, Spec.Stream.joinLogprobsR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.streamLogprobsR _root_.Spec.Stream.streamLogprobs; (try simp only [Spec.Stream.coreRunR_eq, Spec.Stream.joinLogprobsR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.streamLogprobsR _root_.Spec.Stream.streamLogprobsR._f _root_.Spec.Stream.streamLogprobs _root_.Spec.Stream.streamLogprobs._f; (try simp only [Spec.Stream.coreRunR_eq, Spec.Stream.joinLogprobsR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.streamLogprobsR _root_.Spec.Stream.streamLogprobsR._unary _root_.Spec.Stream.streamLogprobs _root_.Spec.Stream.streamLogprobs._unary; (try simp only [Spec.Stream.coreRunR_eq, Spec.Stream.joinLogprobsR_eq]); (try rfl); done)

def feedR (st : St) (b : ByteArray) : St × List String × Option NeutralError :=
  if st.phase ≠ .streaming then (st, [], none) else
  let (c, ds, f) := bytesR st.setup.profile.module st b.data.toList
  let ps := piecesR st.setup st.started ds
  match f with
  | none => (back st c, ps, none)
  | some f => let (st', ps', fb) := failR (back st c) (f.errorR st.setup.profile); (st', ps ++ ps', fb)

theorem feedR_eq : @_root_.Spec.Stream.feedR = @_root_.Spec.Stream.feed := by
  first
  | (delta _root_.Spec.Stream.feedR; (try simp only [Spec.Fail.errorR_eq, Spec.Stream.bytesR_eq, Spec.Stream.failR_eq, Spec.Stream.piecesR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.feedR _root_.Spec.Stream.feed; (try simp only [Spec.Fail.errorR_eq, Spec.Stream.bytesR_eq, Spec.Stream.failR_eq, Spec.Stream.piecesR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.feedR _root_.Spec.Stream.feedR._f _root_.Spec.Stream.feed _root_.Spec.Stream.feed._f; (try simp only [Spec.Fail.errorR_eq, Spec.Stream.bytesR_eq, Spec.Stream.failR_eq, Spec.Stream.piecesR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.feedR _root_.Spec.Stream.feedR._unary _root_.Spec.Stream.feed _root_.Spec.Stream.feed._unary; (try simp only [Spec.Fail.errorR_eq, Spec.Stream.bytesR_eq, Spec.Stream.failR_eq, Spec.Stream.piecesR_eq]); (try rfl); done)

def finalR (st : St) (r : Reply) (ds : List Delta) : St × List String :=
  let su := st.setup
  let ps := piecesR su st.started ds
  let started := st.started || !ds.isEmpty
  let (m, fr, u) := Client.ofReplyR r
  let m := match su.route with
    | some s => Routed.withRouteR s m
    | none => m
  let first := if started then [] else [("role", .str "assistant"), ("content", .str "")]
  ({ st with started := true, phase := .completed, forwarded := st.forwarded + (ds.map Delta.bytes).sumR },
   let last := first ++ ((m.field? "provant").map fun x => ("provant", x)).toList
   ps ++ (if last = [] then [] else [deltaPieceR su last]) ++
         [
          chunkR su [("choices", arrOfR [objOfR [("index", nat 0), ("delta", objOfR []), ("finish_reason", .str fr)]])]]
     ++ (if su.settings.streamUsage then [chunkR su [("choices", arrOfR []), ("usage", Client.usageJsonR u)]] else [])
     ++ [done])

theorem finalR_eq : @_root_.Spec.Stream.finalR = @_root_.Spec.Stream.final := by
  first
  | (delta _root_.Spec.Stream.finalR; (try simp only [List.sumR_eq, Spec.Client.ofReplyR_eq, Spec.Client.usageJsonR_eq, Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq, Spec.Routed.withRouteR_eq, Spec.Stream.chunkR_eq, Spec.Stream.deltaPieceR_eq, Spec.Stream.piecesR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.finalR _root_.Spec.Stream.final; (try simp only [List.sumR_eq, Spec.Client.ofReplyR_eq, Spec.Client.usageJsonR_eq, Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq, Spec.Routed.withRouteR_eq, Spec.Stream.chunkR_eq, Spec.Stream.deltaPieceR_eq, Spec.Stream.piecesR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.finalR _root_.Spec.Stream.finalR._f _root_.Spec.Stream.final _root_.Spec.Stream.final._f; (try simp only [List.sumR_eq, Spec.Client.ofReplyR_eq, Spec.Client.usageJsonR_eq, Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq, Spec.Routed.withRouteR_eq, Spec.Stream.chunkR_eq, Spec.Stream.deltaPieceR_eq, Spec.Stream.piecesR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.finalR _root_.Spec.Stream.finalR._unary _root_.Spec.Stream.final _root_.Spec.Stream.final._unary; (try simp only [List.sumR_eq, Spec.Client.ofReplyR_eq, Spec.Client.usageJsonR_eq, Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq, Spec.Routed.withRouteR_eq, Spec.Stream.chunkR_eq, Spec.Stream.deltaPieceR_eq, Spec.Stream.piecesR_eq]); (try rfl); done)

def closeR (st : St) (o : StreamEnd) : St × List String × Option NeutralError :=
  let p := st.setup.profile
  let su := st.setup
  if st.phase ≠ .streaming then (st, [], none) else
  match o with
  | .providerError e => failR st (mapErrorR p e)
  | _ =>
    match rawR (core st) with
    | .error f => failR st (f.errorR p)
    | .ok r =>
      match finishR p su.conversation su.settings.endUser r with
      | .error e => failR st e
      | .ok r =>
        let r := r.withUsage (clientUsageR p.module (.obj st.reported))
        match restR p su.conversation st r with
        | none => failR st (malformed p "a stream whose events do not add up as they arrive")
        | some ds => let (st, ps) := finalR st r ds; (st, ps, none)

theorem closeR_eq : @_root_.Spec.Stream.closeR = @_root_.Spec.Stream.close := by
  first
  | (delta _root_.Spec.Stream.closeR; (try simp only [Spec.Fail.errorR_eq, Spec.Stream.failR_eq, Spec.Stream.finalR_eq, Spec.Stream.rawR_eq, Spec.Stream.restR_eq, Spec.clientUsageR_eq, Spec.finishR_eq, Spec.mapErrorR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.closeR _root_.Spec.Stream.close; (try simp only [Spec.Fail.errorR_eq, Spec.Stream.failR_eq, Spec.Stream.finalR_eq, Spec.Stream.rawR_eq, Spec.Stream.restR_eq, Spec.clientUsageR_eq, Spec.finishR_eq, Spec.mapErrorR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.closeR _root_.Spec.Stream.closeR._f _root_.Spec.Stream.close _root_.Spec.Stream.close._f; (try simp only [Spec.Fail.errorR_eq, Spec.Stream.failR_eq, Spec.Stream.finalR_eq, Spec.Stream.rawR_eq, Spec.Stream.restR_eq, Spec.clientUsageR_eq, Spec.finishR_eq, Spec.mapErrorR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.closeR _root_.Spec.Stream.closeR._unary _root_.Spec.Stream.close _root_.Spec.Stream.close._unary; (try simp only [Spec.Fail.errorR_eq, Spec.Stream.failR_eq, Spec.Stream.finalR_eq, Spec.Stream.rawR_eq, Spec.Stream.restR_eq, Spec.clientUsageR_eq, Spec.finishR_eq, Spec.mapErrorR_eq]); (try rfl); done)

end Spec.Stream
