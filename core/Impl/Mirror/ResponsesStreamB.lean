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
import Impl.Mirror.Stream
import Impl.Prim.Stream
import Impl.Mirror.StreamB
import Impl.Mirror.ResponsesApi
import Impl.Prim.ResponsesStream
import Impl.Mirror.ResponsesStream

/-
Impl.Mirror.ResponsesStreamB: the definitions of Spec.ResponsesStream that reach a recursion whose
depth grows with the input, written again on loops. Each `f` is here as `fR`, which calls the R
versions (the loops themselves are in Impl/Prim and Impl/PrimI), and `fR_eq : @fR = @f` proves the
two equal. Maintained by hand: a change of `f` needs the same change here, and the proof fails until
it is made.
-/

namespace Spec.Stream.Resp

open Json

def feedR (st : St) (b : ByteArray) : St × List String × Option NeutralError :=
  if st.phase ≠ .streaming then (st, [], none) else
  let (c, ds, f) := bytesR st.setup.profile.module st b.data.toList
  let os := itemsOfR st
  let evs := renderR st.setup os ds
  let os' := ds.foldl (stepR st.setup) os
  let st' := { back st c with wire := st.wire }
  match f with
  | none => let (st'', ps) := emitR st' evs (openMsg os'); (st'', ps, none)
  | some f => _root_.Spec.Stream.Resp.failR st' os' evs (f.errorR st.setup.profile)

theorem feedR_eq : @_root_.Spec.Stream.Resp.feedR = @_root_.Spec.Stream.Resp.feed := by
  first
  | (delta _root_.Spec.Stream.Resp.feedR; (try simp only [Spec.Fail.errorR_eq, Spec.Stream.Resp.emitR_eq, Spec.Stream.Resp.failR_eq, Spec.Stream.Resp.itemsOfR_eq, Spec.Stream.Resp.renderR_eq, Spec.Stream.Resp.stepR_eq, Spec.Stream.bytesR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.Resp.feedR _root_.Spec.Stream.Resp.feed; (try simp only [Spec.Fail.errorR_eq, Spec.Stream.Resp.emitR_eq, Spec.Stream.Resp.failR_eq, Spec.Stream.Resp.itemsOfR_eq, Spec.Stream.Resp.renderR_eq, Spec.Stream.Resp.stepR_eq, Spec.Stream.bytesR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.Resp.feedR _root_.Spec.Stream.Resp.feedR._f _root_.Spec.Stream.Resp.feed _root_.Spec.Stream.Resp.feed._f; (try simp only [Spec.Fail.errorR_eq, Spec.Stream.Resp.emitR_eq, Spec.Stream.Resp.failR_eq, Spec.Stream.Resp.itemsOfR_eq, Spec.Stream.Resp.renderR_eq, Spec.Stream.Resp.stepR_eq, Spec.Stream.bytesR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.Resp.feedR _root_.Spec.Stream.Resp.feedR._unary _root_.Spec.Stream.Resp.feed _root_.Spec.Stream.Resp.feed._unary; (try simp only [Spec.Fail.errorR_eq, Spec.Stream.Resp.emitR_eq, Spec.Stream.Resp.failR_eq, Spec.Stream.Resp.itemsOfR_eq, Spec.Stream.Resp.renderR_eq, Spec.Stream.Resp.stepR_eq, Spec.Stream.bytesR_eq]); (try rfl); done)

def reasoningEventsR (su : StreamSetup) (k : Nat) (b : Json) : List Ev :=
  let t := ResponsesApi.blockTextR b
  let part := fun (x : String) => objOfR [("type", .str "summary_text"), ("text", .str x)]
  [("response.output_item.added", [("output_index", nat k), ("item", objOfR [
      ("id", .str (ResponsesApi.itemId su.stamp.id k)), ("type", .str "reasoning"), ("summary", arrOfR [])])])]
  ++ (if t = "" then [] else
    [("response.reasoning_summary_part.added", itemAt su k ++ [("summary_index", nat 0), ("part", part "")]),
     ("response.reasoning_summary_text.delta", itemAt su k ++ [("summary_index", nat 0), ("delta", .str t)]),
     ("response.reasoning_summary_text.done", itemAt su k ++ [("summary_index", nat 0), ("text", .str t)]),
     ("response.reasoning_summary_part.done", itemAt su k ++ [("summary_index", nat 0), ("part", part t)])])
  ++ [("response.output_item.done", [("output_index", nat k), ("item", ResponsesApi.reasoningItemR su.stamp.id k b)])]

theorem reasoningEventsR_eq : @_root_.Spec.Stream.Resp.reasoningEventsR = @_root_.Spec.Stream.Resp.reasoningEvents := by
  first
  | (delta _root_.Spec.Stream.Resp.reasoningEventsR; (try simp only [Spec.Json.objOfR_eq, Spec.Json.arrOfR_eq, Spec.ResponsesApi.blockTextR_eq, Spec.ResponsesApi.reasoningItemR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.Resp.reasoningEventsR _root_.Spec.Stream.Resp.reasoningEvents; (try simp only [Spec.Json.objOfR_eq, Spec.Json.arrOfR_eq, Spec.ResponsesApi.blockTextR_eq, Spec.ResponsesApi.reasoningItemR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.Resp.reasoningEventsR _root_.Spec.Stream.Resp.reasoningEventsR._f _root_.Spec.Stream.Resp.reasoningEvents _root_.Spec.Stream.Resp.reasoningEvents._f; (try simp only [Spec.Json.objOfR_eq, Spec.Json.arrOfR_eq, Spec.ResponsesApi.blockTextR_eq, Spec.ResponsesApi.reasoningItemR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.Resp.reasoningEventsR _root_.Spec.Stream.Resp.reasoningEventsR._unary _root_.Spec.Stream.Resp.reasoningEvents _root_.Spec.Stream.Resp.reasoningEvents._unary; (try simp only [Spec.Json.objOfR_eq, Spec.Json.arrOfR_eq, Spec.ResponsesApi.blockTextR_eq, Spec.ResponsesApi.reasoningItemR_eq]); (try rfl); done)

def finalR (st : St) (r : Reply) (ds : List Delta) : St × List String :=
  let su := st.setup
  let os0 := itemsOfR st
  let os := ds.foldl (stepR su) os0
  let (m, fr, u) := Client.ofReplyR r
  let m := match su.route with
    | some s => Routed.withRouteR s m
    | none => m
  let rs := ((m.field? "provant").map fun b => (os.length, b)).toList
  let items := (indexedR os).map (fun (k, o) => match o with
    | .msg t => ResponsesApi.msgItemR su.stamp.id k "completed" [ResponsesApi.outputTextR t]
    | .call _ id n a => ResponsesApi.callItemR su.stamp.id k "completed" id n a)
    ++ rs.map fun (k, b) => ResponsesApi.reasoningItemR su.stamp.id k b
  let i := u.inputTokens.getD 0
  let o := u.outputTokens.getD 0
  let completed : Ev := ("response.completed", [("response", ResponsesApi.responseR su.stamp.id su.stamp.created
    (ResponsesApi.statusOfR (some fr)) su.model items
    [("usage", ResponsesApi.usageJsonR i (u.cachedInputTokens.getD 0) o (u.reasoningTokens.getD 0) (i + o))])])
  let calls := (indexedR os).flatMap fun (k, o) => match o with
    | .call .. => finishedR su k o
    | .msg _ => []
  emitR { st with started := true, phase := .completed, forwarded := st.forwarded + (ds.map Delta.bytes).sumR }
    (renderR su os0 ds ++ closeOpenR su os ++ calls ++ rs.flatMap (fun (k, b) => reasoningEventsR su k b)
      ++ [completed]) none

theorem finalR_eq : @_root_.Spec.Stream.Resp.finalR = @_root_.Spec.Stream.Resp.final := by
  first
  | (delta _root_.Spec.Stream.Resp.finalR; (try simp only [List.sumR_eq, Spec.Client.ofReplyR_eq, Spec.ResponsesApi.callItemR_eq, Spec.ResponsesApi.msgItemR_eq, Spec.ResponsesApi.outputTextR_eq, Spec.ResponsesApi.responseR_eq, Spec.ResponsesApi.statusOfR_eq, Spec.ResponsesApi.usageJsonR_eq, Spec.ResponsesApi.reasoningItemR_eq, Spec.Stream.Resp.reasoningEventsR_eq, Spec.Routed.withRouteR_eq, Spec.Stream.Resp.closeOpenR_eq, Spec.Stream.Resp.emitR_eq, Spec.Stream.Resp.finishedR_eq, Spec.Stream.Resp.itemsOfR_eq, Spec.Stream.Resp.renderR_eq, Spec.Stream.Resp.stepR_eq, Spec.indexedR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.Resp.finalR _root_.Spec.Stream.Resp.final; (try simp only [List.sumR_eq, Spec.Client.ofReplyR_eq, Spec.ResponsesApi.callItemR_eq, Spec.ResponsesApi.msgItemR_eq, Spec.ResponsesApi.outputTextR_eq, Spec.ResponsesApi.responseR_eq, Spec.ResponsesApi.statusOfR_eq, Spec.ResponsesApi.usageJsonR_eq, Spec.ResponsesApi.reasoningItemR_eq, Spec.Stream.Resp.reasoningEventsR_eq, Spec.Routed.withRouteR_eq, Spec.Stream.Resp.closeOpenR_eq, Spec.Stream.Resp.emitR_eq, Spec.Stream.Resp.finishedR_eq, Spec.Stream.Resp.itemsOfR_eq, Spec.Stream.Resp.renderR_eq, Spec.Stream.Resp.stepR_eq, Spec.indexedR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.Resp.finalR _root_.Spec.Stream.Resp.finalR._f _root_.Spec.Stream.Resp.final _root_.Spec.Stream.Resp.final._f; (try simp only [List.sumR_eq, Spec.Client.ofReplyR_eq, Spec.ResponsesApi.callItemR_eq, Spec.ResponsesApi.msgItemR_eq, Spec.ResponsesApi.outputTextR_eq, Spec.ResponsesApi.responseR_eq, Spec.ResponsesApi.statusOfR_eq, Spec.ResponsesApi.usageJsonR_eq, Spec.ResponsesApi.reasoningItemR_eq, Spec.Stream.Resp.reasoningEventsR_eq, Spec.Routed.withRouteR_eq, Spec.Stream.Resp.closeOpenR_eq, Spec.Stream.Resp.emitR_eq, Spec.Stream.Resp.finishedR_eq, Spec.Stream.Resp.itemsOfR_eq, Spec.Stream.Resp.renderR_eq, Spec.Stream.Resp.stepR_eq, Spec.indexedR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.Resp.finalR _root_.Spec.Stream.Resp.finalR._unary _root_.Spec.Stream.Resp.final _root_.Spec.Stream.Resp.final._unary; (try simp only [List.sumR_eq, Spec.Client.ofReplyR_eq, Spec.ResponsesApi.callItemR_eq, Spec.ResponsesApi.msgItemR_eq, Spec.ResponsesApi.outputTextR_eq, Spec.ResponsesApi.responseR_eq, Spec.ResponsesApi.statusOfR_eq, Spec.ResponsesApi.usageJsonR_eq, Spec.ResponsesApi.reasoningItemR_eq, Spec.Stream.Resp.reasoningEventsR_eq, Spec.Routed.withRouteR_eq, Spec.Stream.Resp.closeOpenR_eq, Spec.Stream.Resp.emitR_eq, Spec.Stream.Resp.finishedR_eq, Spec.Stream.Resp.itemsOfR_eq, Spec.Stream.Resp.renderR_eq, Spec.Stream.Resp.stepR_eq, Spec.indexedR_eq]); (try rfl); done)

def closeR (st : St) (o : StreamEnd) : St × List String × Option NeutralError :=
  let p := st.setup.profile
  let su := st.setup
  if st.phase ≠ .streaming then (st, [], none) else
  match o with
  | .providerError e => _root_.Spec.Stream.Resp.failR st (itemsOfR st) [] (mapErrorR p e)
  | _ =>
    match rawR (core st) with
    | .error f => _root_.Spec.Stream.Resp.failR st (itemsOfR st) [] (f.errorR p)
    | .ok r =>
      match finishR p su.conversation su.settings.endUser r with
      | .error e => _root_.Spec.Stream.Resp.failR st (itemsOfR st) [] e
      | .ok r =>
        let r := r.withUsage (clientUsageR p.module (.obj st.reported))
        match restR p su.conversation st r with
        | none => _root_.Spec.Stream.Resp.failR st (itemsOfR st) [] (malformed p "a stream whose events do not add up as they arrive")
        | some ds => let (st, ps) := _root_.Spec.Stream.Resp.finalR st r ds; (st, ps, none)

theorem closeR_eq : @_root_.Spec.Stream.Resp.closeR = @_root_.Spec.Stream.Resp.close := by
  first
  | (delta _root_.Spec.Stream.Resp.closeR; (try simp only [Spec.Fail.errorR_eq, Spec.Stream.Resp.failR_eq, Spec.Stream.Resp.finalR_eq, Spec.Stream.Resp.itemsOfR_eq, Spec.Stream.rawR_eq, Spec.Stream.restR_eq, Spec.clientUsageR_eq, Spec.finishR_eq, Spec.mapErrorR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.Resp.closeR _root_.Spec.Stream.Resp.close; (try simp only [Spec.Fail.errorR_eq, Spec.Stream.Resp.failR_eq, Spec.Stream.Resp.finalR_eq, Spec.Stream.Resp.itemsOfR_eq, Spec.Stream.rawR_eq, Spec.Stream.restR_eq, Spec.clientUsageR_eq, Spec.finishR_eq, Spec.mapErrorR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.Resp.closeR _root_.Spec.Stream.Resp.closeR._f _root_.Spec.Stream.Resp.close _root_.Spec.Stream.Resp.close._f; (try simp only [Spec.Fail.errorR_eq, Spec.Stream.Resp.failR_eq, Spec.Stream.Resp.finalR_eq, Spec.Stream.Resp.itemsOfR_eq, Spec.Stream.rawR_eq, Spec.Stream.restR_eq, Spec.clientUsageR_eq, Spec.finishR_eq, Spec.mapErrorR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.Resp.closeR _root_.Spec.Stream.Resp.closeR._unary _root_.Spec.Stream.Resp.close _root_.Spec.Stream.Resp.close._unary; (try simp only [Spec.Fail.errorR_eq, Spec.Stream.Resp.failR_eq, Spec.Stream.Resp.finalR_eq, Spec.Stream.Resp.itemsOfR_eq, Spec.Stream.rawR_eq, Spec.Stream.restR_eq, Spec.clientUsageR_eq, Spec.finishR_eq, Spec.mapErrorR_eq]); (try rfl); done)

end Spec.Stream.Resp
