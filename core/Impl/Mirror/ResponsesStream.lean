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

/-
Impl.Mirror.ResponsesStream: the definitions of Spec.ResponsesStream that reach a recursion whose
depth grows with the input, written again on loops. Each `f` is here as `fR`, which calls the R
versions (the loops themselves are in Impl/Prim and Impl/PrimI), and `fR_eq : @fR = @f` proves the
two equal. Maintained by hand: a change of `f` needs the same change here, and the proof fails until
it is made.
-/

namespace Spec.Stream.Resp

open Json

def stepR (su : StreamSetup) (os : List Out) : Delta → List Out
  | .text s =>
    match os.getLast? with
    | some (.msg t) => os.dropLast ++ [.msg (t ++ s)]
    | _ => os ++ [.msg s]
  | .reasoning _ => os
  | .call i j id n => os ++ [.call i (clientIdR su.profile su.conversation j id) n ""]
  | .finalCall i id n => os ++ [.call i id n ""]
  | .args i s => os.map fun o => match o with
    | .call k id n a => if k = i then .call k id n (a ++ s) else o
    | o => o
  | .logprobs _ => os

theorem stepR_eq : @_root_.Spec.Stream.Resp.stepR = @_root_.Spec.Stream.Resp.step := by
  first
  | (delta _root_.Spec.Stream.Resp.stepR; (try simp only [Spec.Stream.clientIdR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.Resp.stepR _root_.Spec.Stream.Resp.step; (try simp only [Spec.Stream.clientIdR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.Resp.stepR _root_.Spec.Stream.Resp.stepR._f _root_.Spec.Stream.Resp.step _root_.Spec.Stream.Resp.step._f; (try simp only [Spec.Stream.clientIdR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.Resp.stepR _root_.Spec.Stream.Resp.stepR._unary _root_.Spec.Stream.Resp.step _root_.Spec.Stream.Resp.step._unary; (try simp only [Spec.Stream.clientIdR_eq]); (try rfl); done)

def itemsOfR (st : St) : List Out :=
  let su := st.setup
  (st.shownPartsR.foldl (fun (acc : List Out × Nat) x =>
    let (os, k) := acc
    match x.common with
    | .text t =>
      if t = "" then (os, k) else
      match os.getLast? with
      | some (.msg m) => (os.dropLast ++ [.msg (m ++ t)], k)
      | _ => (os ++ [.msg t], k)
    | .toolCall _ _ a =>
      match st.calls[k]? with
      | some c =>
        let args := match st.blocks.find? (·.toolIndex == some k) with
          | some b => b.arguments
          | none => Client.argsTextR a
        (os ++ [.call k (clientIdR su.profile su.conversation c.position c.id) c.name args], k + 1)
      | none => (os, k + 1)
    | _ => (os, k)) ([], 0)).1

theorem itemsOfR_eq : @_root_.Spec.Stream.Resp.itemsOfR = @_root_.Spec.Stream.Resp.itemsOf := by
  first
  | (delta _root_.Spec.Stream.Resp.itemsOfR; (try simp only [Spec.Client.argsTextR_eq, Spec.Stream.clientIdR_eq, Spec.StreamState.shownPartsR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.Resp.itemsOfR _root_.Spec.Stream.Resp.itemsOf; (try simp only [Spec.Client.argsTextR_eq, Spec.Stream.clientIdR_eq, Spec.StreamState.shownPartsR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.Resp.itemsOfR _root_.Spec.Stream.Resp.itemsOfR._f _root_.Spec.Stream.Resp.itemsOf _root_.Spec.Stream.Resp.itemsOf._f; (try simp only [Spec.Client.argsTextR_eq, Spec.Stream.clientIdR_eq, Spec.StreamState.shownPartsR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.Resp.itemsOfR _root_.Spec.Stream.Resp.itemsOfR._unary _root_.Spec.Stream.Resp.itemsOf _root_.Spec.Stream.Resp.itemsOf._unary; (try simp only [Spec.Client.argsTextR_eq, Spec.Stream.clientIdR_eq, Spec.StreamState.shownPartsR_eq]); (try rfl); done)

def callAtR (os : List Out) (i : Nat) : Option Nat :=
  (indexedR os).findSome? fun (k, o) => match o with
    | .call j .. => if j = i then some k else none
    | _ => none

theorem callAtR_eq : @_root_.Spec.Stream.Resp.callAtR = @_root_.Spec.Stream.Resp.callAt := by
  first
  | (delta _root_.Spec.Stream.Resp.callAtR; (try simp only [Spec.indexedR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.Resp.callAtR _root_.Spec.Stream.Resp.callAt; (try simp only [Spec.indexedR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.Resp.callAtR _root_.Spec.Stream.Resp.callAtR._f _root_.Spec.Stream.Resp.callAt _root_.Spec.Stream.Resp.callAt._f; (try simp only [Spec.indexedR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.Resp.callAtR _root_.Spec.Stream.Resp.callAtR._unary _root_.Spec.Stream.Resp.callAt _root_.Spec.Stream.Resp.callAt._unary; (try simp only [Spec.indexedR_eq]); (try rfl); done)

def finishedR (su : StreamSetup) (k : Nat) : Out → List Ev
  | .msg t =>
    [("response.output_text.done", itemAt su k ++ [("content_index", nat 0), ("text", .str t)]),
     ("response.content_part.done", itemAt su k ++ [("content_index", nat 0), ("part", ResponsesApi.outputTextR t)]),
     ("response.output_item.done", [("output_index", nat k),
       ("item", ResponsesApi.msgItemR su.stamp.id k "completed" [ResponsesApi.outputTextR t])])]
  | .call _ id n a =>
    [("response.function_call_arguments.done", itemAt su k ++ [("arguments", .str a)]),
     ("response.output_item.done", [("output_index", nat k),
       ("item", ResponsesApi.callItemR su.stamp.id k "completed" id n a)])]

theorem finishedR_eq : @_root_.Spec.Stream.Resp.finishedR = @_root_.Spec.Stream.Resp.finished := by
  first
  | (delta _root_.Spec.Stream.Resp.finishedR; (try simp only [Spec.ResponsesApi.callItemR_eq, Spec.ResponsesApi.msgItemR_eq, Spec.ResponsesApi.outputTextR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.Resp.finishedR _root_.Spec.Stream.Resp.finished; (try simp only [Spec.ResponsesApi.callItemR_eq, Spec.ResponsesApi.msgItemR_eq, Spec.ResponsesApi.outputTextR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.Resp.finishedR _root_.Spec.Stream.Resp.finishedR._f _root_.Spec.Stream.Resp.finished _root_.Spec.Stream.Resp.finished._f; (try simp only [Spec.ResponsesApi.callItemR_eq, Spec.ResponsesApi.msgItemR_eq, Spec.ResponsesApi.outputTextR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.Resp.finishedR _root_.Spec.Stream.Resp.finishedR._unary _root_.Spec.Stream.Resp.finished _root_.Spec.Stream.Resp.finished._unary; (try simp only [Spec.ResponsesApi.callItemR_eq, Spec.ResponsesApi.msgItemR_eq, Spec.ResponsesApi.outputTextR_eq]); (try rfl); done)

def closeOpenR (su : StreamSetup) (os : List Out) : List Ev :=
  match os.getLast? with
  | some (.msg t) => finishedR su (os.length - 1) (.msg t)
  | _ => []

theorem closeOpenR_eq : @_root_.Spec.Stream.Resp.closeOpenR = @_root_.Spec.Stream.Resp.closeOpen := by
  first
  | (delta _root_.Spec.Stream.Resp.closeOpenR; (try simp only [Spec.Stream.Resp.finishedR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.Resp.closeOpenR _root_.Spec.Stream.Resp.closeOpen; (try simp only [Spec.Stream.Resp.finishedR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.Resp.closeOpenR _root_.Spec.Stream.Resp.closeOpenR._f _root_.Spec.Stream.Resp.closeOpen _root_.Spec.Stream.Resp.closeOpen._f; (try simp only [Spec.Stream.Resp.finishedR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.Resp.closeOpenR _root_.Spec.Stream.Resp.closeOpenR._unary _root_.Spec.Stream.Resp.closeOpen _root_.Spec.Stream.Resp.closeOpen._unary; (try simp only [Spec.Stream.Resp.finishedR_eq]); (try rfl); done)

def eventsR (su : StreamSetup) (os : List Out) (d : Delta) : List Ev :=
  let delta := fun (k : Nat) (s : String) =>
    (("response.output_text.delta", itemAt su k ++ [("content_index", nat 0), ("delta", .str s)]) : Ev)
  let added := fun (k : Nat) (o : Out) =>
    (("response.output_item.added", [("output_index", nat k), ("item", match o with
      | .msg _ => ResponsesApi.msgItemR su.stamp.id k "in_progress" []
      | .call _ id n _ => ResponsesApi.callItemR su.stamp.id k "in_progress" id n "")]) : Ev)
  match d with
  | .text s =>
    match openMsg os with
    | some k => [delta k s]
    | none =>
      let k := os.length
      [added k (.msg ""),
       ("response.content_part.added", itemAt su k ++ [("content_index", nat 0), ("part", ResponsesApi.outputTextR "")]),
       delta k s]
  | .reasoning _ => []
  | .call .. | .finalCall .. =>
    closeOpenR su os ++ (match (stepR su os d).getLast? with
      | some o => [added os.length o]
      | none => [])
  | .args i s =>
    match callAtR os i with
    | some k => [("response.function_call_arguments.delta", itemAt su k ++ [("delta", .str s)])]
    | none => []
  | .logprobs _ => []

theorem eventsR_eq : @_root_.Spec.Stream.Resp.eventsR = @_root_.Spec.Stream.Resp.events := by
  first
  | (delta _root_.Spec.Stream.Resp.eventsR; (try simp only [Spec.ResponsesApi.callItemR_eq, Spec.ResponsesApi.msgItemR_eq, Spec.ResponsesApi.outputTextR_eq, Spec.Stream.Resp.callAtR_eq, Spec.Stream.Resp.closeOpenR_eq, Spec.Stream.Resp.stepR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.Resp.eventsR _root_.Spec.Stream.Resp.events; (try simp only [Spec.ResponsesApi.callItemR_eq, Spec.ResponsesApi.msgItemR_eq, Spec.ResponsesApi.outputTextR_eq, Spec.Stream.Resp.callAtR_eq, Spec.Stream.Resp.closeOpenR_eq, Spec.Stream.Resp.stepR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.Resp.eventsR _root_.Spec.Stream.Resp.eventsR._f _root_.Spec.Stream.Resp.events _root_.Spec.Stream.Resp.events._f; (try simp only [Spec.ResponsesApi.callItemR_eq, Spec.ResponsesApi.msgItemR_eq, Spec.ResponsesApi.outputTextR_eq, Spec.Stream.Resp.callAtR_eq, Spec.Stream.Resp.closeOpenR_eq, Spec.Stream.Resp.stepR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.Resp.eventsR _root_.Spec.Stream.Resp.eventsR._unary _root_.Spec.Stream.Resp.events _root_.Spec.Stream.Resp.events._unary; (try simp only [Spec.ResponsesApi.callItemR_eq, Spec.ResponsesApi.msgItemR_eq, Spec.ResponsesApi.outputTextR_eq, Spec.Stream.Resp.callAtR_eq, Spec.Stream.Resp.closeOpenR_eq, Spec.Stream.Resp.stepR_eq]); (try rfl); done)

def createdR (su : StreamSetup) : Ev :=
  ("response.created", [("response", ResponsesApi.responseR su.stamp.id su.stamp.created
    [("status", .str "in_progress")] su.model [] [])])

theorem createdR_eq : @_root_.Spec.Stream.Resp.createdR = @_root_.Spec.Stream.Resp.created := by
  first
  | (delta _root_.Spec.Stream.Resp.createdR; (try simp only [Spec.ResponsesApi.responseR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.Resp.createdR _root_.Spec.Stream.Resp.created; (try simp only [Spec.ResponsesApi.responseR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.Resp.createdR _root_.Spec.Stream.Resp.createdR._f _root_.Spec.Stream.Resp.created _root_.Spec.Stream.Resp.created._f; (try simp only [Spec.ResponsesApi.responseR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.Resp.createdR _root_.Spec.Stream.Resp.createdR._unary _root_.Spec.Stream.Resp.created _root_.Spec.Stream.Resp.created._unary; (try simp only [Spec.ResponsesApi.responseR_eq]); (try rfl); done)

def textR (n : Nat) (e : Ev) : String :=
  "event: " ++ e.1 ++ "\ndata: " ++ (objOfR ([("type", .str e.1), ("sequence_number", nat n)] ++ e.2)).compactR ++ "\n\n"

theorem textR_eq : @_root_.Spec.Stream.Resp.textR = @_root_.Spec.Stream.Resp.text := by
  first
  | (delta _root_.Spec.Stream.Resp.textR; (try simp only [Spec.Json.compactR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.Resp.textR _root_.Spec.Stream.Resp.text; (try simp only [Spec.Json.compactR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.Resp.textR _root_.Spec.Stream.Resp.textR._f _root_.Spec.Stream.Resp.text _root_.Spec.Stream.Resp.text._f; (try simp only [Spec.Json.compactR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.Resp.textR _root_.Spec.Stream.Resp.textR._unary _root_.Spec.Stream.Resp.text _root_.Spec.Stream.Resp.text._unary; (try simp only [Spec.Json.compactR_eq, Spec.Json.objOfR_eq]); (try rfl); done)

def emitR (st : St) (evs : List Ev) (openItem : Option Nat) : St × List String :=
  let n := sent st
  let evs := if n = 0 && !evs.isEmpty then createdR st.setup :: evs else evs
  ({ st with wire := .responses (n + evs.length) openItem },
   (indexedR evs n).map fun (k, e) => _root_.Spec.Stream.Resp.textR k e)

theorem emitR_eq : @_root_.Spec.Stream.Resp.emitR = @_root_.Spec.Stream.Resp.emit := by
  first
  | (delta _root_.Spec.Stream.Resp.emitR; (try simp only [Spec.Stream.Resp.createdR_eq, Spec.Stream.Resp.textR_eq, Spec.indexedR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.Resp.emitR _root_.Spec.Stream.Resp.emit; (try simp only [Spec.Stream.Resp.createdR_eq, Spec.Stream.Resp.textR_eq, Spec.indexedR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.Resp.emitR _root_.Spec.Stream.Resp.emitR._f _root_.Spec.Stream.Resp.emit _root_.Spec.Stream.Resp.emit._f; (try simp only [Spec.Stream.Resp.createdR_eq, Spec.Stream.Resp.textR_eq, Spec.indexedR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.Resp.emitR _root_.Spec.Stream.Resp.emitR._unary _root_.Spec.Stream.Resp.emit _root_.Spec.Stream.Resp.emit._unary; (try simp only [Spec.Stream.Resp.createdR_eq, Spec.Stream.Resp.textR_eq, Spec.indexedR_eq]); (try rfl); done)

def failR (st : St) (os : List Out) (evs : List Ev) (e : NeutralError) : St × List String × Option NeutralError :=
  let (st', ps) := emitR { st with phase := if st.started then .interrupted else .failed }
    (evs ++ [errorEv (if st.started then broken e else e)]) (openMsg os)
  (st', ps, if st.started then none else some e)

theorem failR_eq : @_root_.Spec.Stream.Resp.failR = @_root_.Spec.Stream.Resp.fail := by
  first
  | (delta _root_.Spec.Stream.Resp.failR; (try simp only [Spec.Stream.Resp.emitR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.Resp.failR _root_.Spec.Stream.Resp.fail; (try simp only [Spec.Stream.Resp.emitR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.Resp.failR _root_.Spec.Stream.Resp.failR._f _root_.Spec.Stream.Resp.fail _root_.Spec.Stream.Resp.fail._f; (try simp only [Spec.Stream.Resp.emitR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.Resp.failR _root_.Spec.Stream.Resp.failR._unary _root_.Spec.Stream.Resp.fail _root_.Spec.Stream.Resp.fail._unary; (try simp only [Spec.Stream.Resp.emitR_eq]); (try rfl); done)

end Spec.Stream.Resp
