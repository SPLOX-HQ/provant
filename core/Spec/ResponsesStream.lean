import Spec.Stream
import Spec.ResponsesApi
/-
A stream written as OpenAI Responses events: the same steps as a chat stream (the same bytes read,
the same deltas shown, the same reply added up), each shown as Responses events instead of chat
chunks. In words: docs/SPEC.md, section "Responses API to chat targets".

What a client gets, in order: `response.created` before anything else; for text, the message
item's `response.output_item.added` and `response.content_part.added` when a text starts after
nothing or after a call, then one `response.output_text.delta` per text shown; for a call, the open
message item closed (`response.output_text.done`, `response.content_part.done`,
`response.output_item.done`), then its `response.output_item.added`, then one
`response.function_call_arguments.delta` per argument fragment. Reasoning shows no event as it
arrives; its text comes at the end, as the summary of the reasoning item. At the end of a stream
that adds up to its reply: what was not shown, the open message item closed, each call done
(`response.function_call_arguments.done`, `response.output_item.done`), the reply message's
`"provant"` as a reasoning item (`response.output_item.added`, its reasoning text as one summary
part, `response.output_item.done` with the block as `encrypted_content`), and `response.completed`
with the whole response (its output the items shown, then the reasoning item, and the usage). A
failure is an `error` event (before any content the error is offered to the router, after it its
class is stream_interrupted). Each event is `event: <type>` and `data: <json>`, the JSON with its
`type` and `sequence_number` (0, 1, ...).
-/
namespace Spec.Stream.Resp
open Json

/-- An output item as the client sees it: a message with its text so far, or a call (client
`tool_calls` index, the client's call id, name, arguments so far). -/
inductive Out where
  | msg (text : String)
  | call (index : Nat) (id name args : String)

/-- The items after one more delta: text grows the last item when it is a message, else starts
one; a call start adds a call; a fragment grows its call; reasoning adds nothing. -/
def step (su : StreamSetup) (os : List Out) : Delta → List Out
  | .text s =>
    match os.getLast? with
    | some (.msg t) => os.dropLast ++ [.msg (t ++ s)]
    | _ => os ++ [.msg s]
  | .reasoning _ => os
  | .call i j id n => os ++ [.call i (clientId su.profile su.conversation j id) n ""]
  | .finalCall i id n => os ++ [.call i id n ""]
  | .args i s => os.map fun o => match o with
    | .call k id n a => if k = i then .call k id n (a ++ s) else o
    | o => o
  | .logprobs _ => os

/-- The items the client was shown, told by the state (no record of the deltas is kept; on the
Responses wire every part is kept whole): the parts shown in order, a run of text parts (with no
tool call between them) one message with their texts joined; the `k`-th tool call part, when shown
(`calls`), the call item of client index `k` with the client id and name it was shown with and its
arguments as they came (its block's; a call kept without a block was shown with its arguments
whole); an empty text and any other part nothing. -/
def itemsOf (st : St) : List Out :=
  let su := st.setup
  (st.shownParts.foldl (fun (acc : List Out × Nat) x =>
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
          | none => Client.argsText a
        (os ++ [.call k (clientId su.profile su.conversation c.position c.id) c.name args], k + 1)
      | none => (os, k + 1)
    | _ => (os, k)) ([], 0)).1

/-- The position of the open message item: the last item, when it is a message. -/
def openMsg (os : List Out) : Option Nat :=
  match os.getLast? with
  | some (.msg _) => some (os.length - 1)
  | _ => none

/-- The position of call `i`. -/
def callAt (os : List Out) (i : Nat) : Option Nat :=
  (indexed os).findSome? fun (k, o) => match o with
    | .call j .. => if j = i then some k else none
    | _ => none

/-- An event before numbering: its type and its other members. -/
abbrev Ev := String × List (String × Json)

def itemAt (su : StreamSetup) (k : Nat) : List (String × Json) :=
  [("item_id", .str (ResponsesApi.itemId su.stamp.id k)), ("output_index", nat k)]

/-- An item done: a message's text, part and item; a call's arguments and item. -/
def finished (su : StreamSetup) (k : Nat) : Out → List Ev
  | .msg t =>
    [("response.output_text.done", itemAt su k ++ [("content_index", nat 0), ("text", .str t)]),
     ("response.content_part.done", itemAt su k ++ [("content_index", nat 0), ("part", ResponsesApi.outputText t)]),
     ("response.output_item.done", [("output_index", nat k),
       ("item", ResponsesApi.msgItem su.stamp.id k "completed" [ResponsesApi.outputText t])])]
  | .call _ id n a =>
    [("response.function_call_arguments.done", itemAt su k ++ [("arguments", .str a)]),
     ("response.output_item.done", [("output_index", nat k),
       ("item", ResponsesApi.callItem su.stamp.id k "completed" id n a)])]

/-- The open message item closed, if there is one. -/
def closeOpen (su : StreamSetup) (os : List Out) : List Ev :=
  match os.getLast? with
  | some (.msg t) => finished su (os.length - 1) (.msg t)
  | _ => []

/-- The events of delta `d` shown after items `os`. -/
def events (su : StreamSetup) (os : List Out) (d : Delta) : List Ev :=
  let delta := fun (k : Nat) (s : String) =>
    (("response.output_text.delta", itemAt su k ++ [("content_index", nat 0), ("delta", .str s)]) : Ev)
  let added := fun (k : Nat) (o : Out) =>
    (("response.output_item.added", [("output_index", nat k), ("item", match o with
      | .msg _ => ResponsesApi.msgItem su.stamp.id k "in_progress" []
      | .call _ id n _ => ResponsesApi.callItem su.stamp.id k "in_progress" id n "")]) : Ev)
  match d with
  | .text s =>
    match openMsg os with
    | some k => [delta k s]
    | none =>
      let k := os.length
      [added k (.msg ""),
       ("response.content_part.added", itemAt su k ++ [("content_index", nat 0), ("part", ResponsesApi.outputText "")]),
       delta k s]
  | .reasoning _ => []
  | .call .. | .finalCall .. =>
    closeOpen su os ++ (match (step su os d).getLast? with
      | some o => [added os.length o]
      | none => [])
  | .args i s =>
    match callAt os i with
    | some k => [("response.function_call_arguments.delta", itemAt su k ++ [("delta", .str s)])]
    | none => []
  | .logprobs _ => []

/-- The events of deltas `ds` shown, one after another, after the items `os`. -/
def render (su : StreamSetup) (os : List Out) : List Delta → List Ev
  | [] => []
  | d :: ds => events su os d ++ render su (step su os d) ds

/-- The response as it begins: in progress, no output. -/
def created (su : StreamSetup) : Ev :=
  ("response.created", [("response", ResponsesApi.response su.stamp.id su.stamp.created
    [("status", .str "in_progress")] su.model [] [])])

/-- The text of event `e` numbered `n`. -/
def text (n : Nat) (e : Ev) : String :=
  "event: " ++ e.1 ++ "\ndata: " ++ (objOf ([("type", .str e.1), ("sequence_number", nat n)] ++ e.2)).compact ++ "\n\n"

/-- How many events the client was sent. -/
def sent (st : St) : Nat :=
  match st.wire with
  | .responses n _ => n
  | .chat => 0

/-- Events sent: `response.created` first when nothing was sent yet, each numbered on from what was
sent; the wire records how many were sent and the open message item. -/
def emit (st : St) (evs : List Ev) (openItem : Option Nat) : St × List String :=
  let n := sent st
  let evs := if n = 0 && !evs.isEmpty then created st.setup :: evs else evs
  ({ st with wire := .responses (n + evs.length) openItem },
   (indexed evs n).map fun (k, e) => text k e)

/-- An error event: its class, message and param. -/
def errorEv (e : NeutralError) : Ev :=
  ("error", [("code", .str e.cls.name), ("message", .str e.message), ("param", Client.optStr e.param)])

/-- The stream fails with `e` after events `evs`, items `os` shown: as `Stream.fail`, the error
shown as an event. -/
def fail (st : St) (os : List Out) (evs : List Ev) (e : NeutralError) : St × List String × Option NeutralError :=
  let (st', ps) := emit { st with phase := if st.started then .interrupted else .failed }
    (evs ++ [errorEv (if st.started then broken e else e)]) (openMsg os)
  (st', ps, if st.started then none else some e)

/-- `bytes` arrived: as `Stream.feed`, the deltas shown as events. -/
def feed (st : St) (b : ByteArray) : St × List String × Option NeutralError :=
  if st.phase ≠ .streaming then (st, [], none) else
  let (c, ds, f) := bytes st.setup.profile.module st b.data.toList
  let os := itemsOf st
  let evs := render st.setup os ds
  let os' := ds.foldl (step st.setup) os
  let st' := { back st c with wire := st.wire }
  match f with
  | none => let (st'', ps) := emit st' evs (openMsg os'); (st'', ps, none)
  | some f => fail st' os' evs (f.error st.setup.profile)

/-- The events of reasoning output item `k` carrying the sealed block `b`, all at the end (the block
is known only then): the item added (no summary yet), its reasoning text as one summary part (added,
the text as one delta, done) when it is not empty, the item done with its `encrypted_content`
(`ResponsesApi.reasoningItem`). -/
def reasoningEvents (su : StreamSetup) (k : Nat) (b : Json) : List Ev :=
  let t := ResponsesApi.blockText b
  let part := fun (x : String) => objOf [("type", .str "summary_text"), ("text", .str x)]
  [("response.output_item.added", [("output_index", nat k), ("item", objOf [
      ("id", .str (ResponsesApi.itemId su.stamp.id k)), ("type", .str "reasoning"), ("summary", arrOf [])])])]
  ++ (if t = "" then [] else
    [("response.reasoning_summary_part.added", itemAt su k ++ [("summary_index", nat 0), ("part", part "")]),
     ("response.reasoning_summary_text.delta", itemAt su k ++ [("summary_index", nat 0), ("delta", .str t)]),
     ("response.reasoning_summary_text.done", itemAt su k ++ [("summary_index", nat 0), ("text", .str t)]),
     ("response.reasoning_summary_part.done", itemAt su k ++ [("summary_index", nat 0), ("part", part t)])])
  ++ [("response.output_item.done", [("output_index", nat k), ("item", ResponsesApi.reasoningItem su.stamp.id k b)])]

/-- The end of a stream that adds up to reply `r`: what was not shown (`ds`), the open message
closed, each call done, the reply message's `"provant"` (with the route state of a routed request) as
a reasoning item after the items shown (`reasoningEvents`), and `response.completed`: the items,
completed, the status of its finish reason, its usage. -/
def final (st : St) (r : Reply) (ds : List Delta) : St × List String :=
  let su := st.setup
  let os0 := itemsOf st
  let os := ds.foldl (step su) os0
  let (m, fr, u) := Client.ofReply r
  let m := match su.route with
    | some s => Routed.withRoute s m
    | none => m
  let rs := ((m.field? "provant").map fun b => (os.length, b)).toList
  let items := (indexed os).map (fun (k, o) => match o with
    | .msg t => ResponsesApi.msgItem su.stamp.id k "completed" [ResponsesApi.outputText t]
    | .call _ id n a => ResponsesApi.callItem su.stamp.id k "completed" id n a)
    ++ rs.map fun (k, b) => ResponsesApi.reasoningItem su.stamp.id k b
  let i := u.inputTokens.getD 0
  let o := u.outputTokens.getD 0
  let completed : Ev := ("response.completed", [("response", ResponsesApi.response su.stamp.id su.stamp.created
    (ResponsesApi.statusOf (some fr)) su.model items
    [("usage", ResponsesApi.usageJson i (u.cachedInputTokens.getD 0) o (u.reasoningTokens.getD 0) (i + o))])])
  let calls := (indexed os).flatMap fun (k, o) => match o with
    | .call .. => finished su k o
    | .msg _ => []
  emit { st with started := true, phase := .completed, forwarded := st.forwarded + (ds.map Delta.bytes).sum }
    (render su os0 ds ++ closeOpen su os ++ calls ++ rs.flatMap (fun (k, b) => reasoningEvents su k b)
      ++ [completed]) none

/-- The transport ended: as `Stream.close`, the end shown as events. -/
def close (st : St) (o : StreamEnd) : St × List String × Option NeutralError :=
  let p := st.setup.profile
  let su := st.setup
  if st.phase ≠ .streaming then (st, [], none) else
  match o with
  | .providerError e => fail st (itemsOf st) [] (mapError p e)
  | _ =>
    match raw (core st) with
    | .error f => fail st (itemsOf st) [] (f.error p)
    | .ok r =>
      match finish p su.conversation su.settings.endUser r with
      | .error e => fail st (itemsOf st) [] e
      | .ok r =>
        let r := r.withUsage (clientUsage p.module (.obj st.reported))
        match rest p su.conversation st r with
        | none => fail st (itemsOf st) [] (malformed p "a stream whose events do not add up as they arrive")
        | some ds => let (st, ps) := final st r ds; (st, ps, none)

end Spec.Stream.Resp
