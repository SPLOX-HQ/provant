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
import Impl.Prim.StreamItem

/-
Impl.Mirror.Stream: the definitions of Spec.Stream that reach a recursion whose depth grows with the
input, written again on loops. Each `f` is here as `fR`, which calls the R versions (the loops
themselves are in Impl/Prim and Impl/PrimI), and `fR_eq : @fR = @f` proves the two equal. Maintained
by hand: a change of `f` needs the same change here, and the proof fails until it is made.

`itemR` is more than a copy: an event that cannot fail (`safe`, Impl/Prim/StreamItem.lean) is read
with the state before its unit let go, the six fields `keep` restores read first, so that the event
updates the part array, the open blocks and the growing text or arguments in place; any other unit
is read as `item` reads it.
-/

namespace Spec.Stream

open Json

def itemR (st : St) (i : Item) : St × List Delta × Option Fail :=
  match unitR st i with
  | .error f => ({ st with phase := .failed }, [], some f)
  | .ok (s, none) => (keep st s, [], none)
  | .ok (s, some e) =>
    if safe s e then
      let setup := st.setup
      let started := st.started
      let phase := st.phase
      let wire := st.wire
      let calls := st.calls
      let forwarded := st.forwarded
      match eventR s e with
      | .error f =>
        let z := start setup.profile.module
        ({ z with setup := setup, started := started, phase := phase, wire := wire, calls := calls,
                  forwarded := forwarded }, [], some f)
      | .ok (s, ds) =>
        let (s, ds) := noteR { s with setup := setup, started := started, phase := phase, wire := wire,
                                      calls := calls, forwarded := forwarded } ds
        (s, ds, none)
    else
      match eventR s e with
      | .error f => ({ st with phase := .failed }, [], some (checkInBand Spec.readJsonR st.lines f))
      | .ok (s, ds) => let (s, ds) := noteR (keep st s) ds; (s, ds, none)

theorem itemR_eq : @_root_.Spec.Stream.itemR = @_root_.Spec.Stream.item := by
  funext st i
  unfold itemR item
  simp only [unitR_eq, noteR_eq, Spec.readJsonR_eq]
  cases hu : unit st i with
  | error f => rfl
  | ok p =>
    obtain ⟨s, eo⟩ := p
    cases eo with
    | none => rfl
    | some e =>
      dsimp only
      split
      · rename_i hs
        obtain ⟨r, hr⟩ := safe_ok s e hs
        rw [eventR_eq] at hr
        rw [eventR_eq, hr]
        rfl
      · rw [eventR_eq]
        rfl

def byteR (m : Module) (st : St) (b : UInt8) : St × List Delta × Option Fail :=
  let st := { st with setup := coreSetup m, wire := coreWire st.wire }
  if st.phase ≠ .streaming then (st, [], none) else
  match framing st.setup.profile.module with
  | .frames =>
    let (c, i) := frameByteR st.carry.data.toList b
    let st := { st with carry := ⟨c.toArray⟩ }
    match i with
    | some i => itemR st i
    | none => (st, [], none)
  | _ =>
    let (c, l) := lineByte st.carry.data.toList b
    let st := { st with carry := ⟨c.toArray⟩ }
    match l with
    | some l => itemR st (.line (_root_.Spec.Stream.textR l))
    | none => (st, [], none)

theorem byteR_eq : @_root_.Spec.Stream.byteR = @_root_.Spec.Stream.byte := by
  first
  | (delta _root_.Spec.Stream.byteR; (try simp only [Spec.Stream.frameByteR_eq, Spec.Stream.itemR_eq, Spec.Stream.textR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.byteR _root_.Spec.Stream.byte; (try simp only [Spec.Stream.frameByteR_eq, Spec.Stream.itemR_eq, Spec.Stream.textR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.byteR _root_.Spec.Stream.byteR._f _root_.Spec.Stream.byte _root_.Spec.Stream.byte._f; (try simp only [Spec.Stream.frameByteR_eq, Spec.Stream.itemR_eq, Spec.Stream.textR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.byteR _root_.Spec.Stream.byteR._unary _root_.Spec.Stream.byte _root_.Spec.Stream.byte._unary; (try simp only [Spec.Stream.frameByteR_eq, Spec.Stream.itemR_eq, Spec.Stream.textR_eq]); (try rfl); done)

def rawR (st : St) : Except Fail Reply := concludeR st.flushThinkR

theorem rawR_eq : @_root_.Spec.Stream.rawR = @_root_.Spec.Stream.raw := by
  first
  | (delta _root_.Spec.Stream.rawR; (try simp only [Spec.Stream.concludeR_eq, Spec.StreamState.flushThinkR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.rawR _root_.Spec.Stream.raw; (try simp only [Spec.Stream.concludeR_eq, Spec.StreamState.flushThinkR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.rawR _root_.Spec.Stream.rawR._f _root_.Spec.Stream.raw _root_.Spec.Stream.raw._f; (try simp only [Spec.Stream.concludeR_eq, Spec.StreamState.flushThinkR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.rawR _root_.Spec.Stream.rawR._unary _root_.Spec.Stream.raw _root_.Spec.Stream.raw._unary; (try simp only [Spec.Stream.concludeR_eq, Spec.StreamState.flushThinkR_eq]); (try rfl); done)

def clientIdR (p : Profile) (c : Conversation) (j : Nat) (id : String) : String :=
  match fillId (idMapR c (wireR p.module).idOk) c.turns.length j (.toolCall id "" .nil) with
  | .toolCall i _ _ => i
  | _ => id

theorem clientIdR_eq : @_root_.Spec.Stream.clientIdR = @_root_.Spec.Stream.clientId := by
  first
  | (delta _root_.Spec.Stream.clientIdR; (try simp only [Spec.idMapR_eq, Spec.wireR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.clientIdR _root_.Spec.Stream.clientId; (try simp only [Spec.idMapR_eq, Spec.wireR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.clientIdR _root_.Spec.Stream.clientIdR._f _root_.Spec.Stream.clientId _root_.Spec.Stream.clientId._f; (try simp only [Spec.idMapR_eq, Spec.wireR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.clientIdR _root_.Spec.Stream.clientIdR._unary _root_.Spec.Stream.clientId _root_.Spec.Stream.clientId._unary; (try simp only [Spec.idMapR_eq, Spec.wireR_eq]); (try rfl); done)

def unshownR (p : Profile) (st : St) (content : String) : Option String :=
  match p.module with
  | .responses _ =>
    let shown := charsR (String.join (st.shownPartsR.filterMap fun x => match x.common with
      | .text s => some s
      | _ => none))
    if shown.isPrefixOf (charsR content) then some (strOf ((charsR content).drop shown.length)) else none
  | _ => some (unshownTextR st)

theorem unshownR_eq : @_root_.Spec.Stream.unshownR = @_root_.Spec.Stream.unshown := by
  first
  | (delta _root_.Spec.Stream.unshownR; (try simp only [Spec.Stream.unshownTextR_eq, Spec.StreamState.shownPartsR_eq, Spec.charsR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.unshownR _root_.Spec.Stream.unshown; (try simp only [Spec.Stream.unshownTextR_eq, Spec.StreamState.shownPartsR_eq, Spec.charsR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.unshownR _root_.Spec.Stream.unshownR._f _root_.Spec.Stream.unshown _root_.Spec.Stream.unshown._f; (try simp only [Spec.Stream.unshownTextR_eq, Spec.StreamState.shownPartsR_eq, Spec.charsR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.unshownR _root_.Spec.Stream.unshownR._unary _root_.Spec.Stream.unshown _root_.Spec.Stream.unshown._unary; (try simp only [Spec.Stream.unshownTextR_eq, Spec.StreamState.shownPartsR_eq, Spec.charsR_eq]); (try rfl); done)

def joinLogprobsR (js : List Json) : Option Json :=
  if js.isEmpty then none else
  some (objOfR (["content", "refusal"].filterMap fun k =>
    let xs := js.filterMap (·.getArrR k)
    if xs.isEmpty then none else some (k, arrOfR xs.flatten)))

theorem joinLogprobsR_eq : @_root_.Spec.Stream.joinLogprobsR = @_root_.Spec.Stream.joinLogprobs := by
  first
  | (delta _root_.Spec.Stream.joinLogprobsR; (try simp only [Spec.Json.arrOfR_eq, Spec.Json.getArrR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.joinLogprobsR _root_.Spec.Stream.joinLogprobs; (try simp only [Spec.Json.arrOfR_eq, Spec.Json.getArrR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.joinLogprobsR _root_.Spec.Stream.joinLogprobsR._f _root_.Spec.Stream.joinLogprobs _root_.Spec.Stream.joinLogprobs._f; (try simp only [Spec.Json.arrOfR_eq, Spec.Json.getArrR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.joinLogprobsR _root_.Spec.Stream.joinLogprobsR._unary _root_.Spec.Stream.joinLogprobs _root_.Spec.Stream.joinLogprobs._unary; (try simp only [Spec.Json.arrOfR_eq, Spec.Json.getArrR_eq, Spec.Json.objOfR_eq]); (try rfl); done)

def chunkR (su : StreamSetup) (rest : List (String × Json)) : String :=
  Client.eventR (objOfR (Client.head su.model su.stamp "chat.completion.chunk" ++ rest))

theorem chunkR_eq : @_root_.Spec.Stream.chunkR = @_root_.Spec.Stream.chunk := by
  first
  | (delta _root_.Spec.Stream.chunkR; (try simp only [Spec.Client.eventR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.chunkR _root_.Spec.Stream.chunk; (try simp only [Spec.Client.eventR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.chunkR _root_.Spec.Stream.chunkR._f _root_.Spec.Stream.chunk _root_.Spec.Stream.chunk._f; (try simp only [Spec.Client.eventR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.chunkR _root_.Spec.Stream.chunkR._unary _root_.Spec.Stream.chunk _root_.Spec.Stream.chunk._unary; (try simp only [Spec.Client.eventR_eq, Spec.Json.objOfR_eq]); (try rfl); done)

def deltaPieceR (su : StreamSetup) (d : List (String × Json)) : String :=
  chunkR su [("choices", arrOfR [objOfR [("index", nat 0), ("delta", objOfR d), ("finish_reason", .null)]])]

theorem deltaPieceR_eq : @_root_.Spec.Stream.deltaPieceR = @_root_.Spec.Stream.deltaPiece := by
  first
  | (delta _root_.Spec.Stream.deltaPieceR; (try simp only [Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq, Spec.Stream.chunkR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.deltaPieceR _root_.Spec.Stream.deltaPiece; (try simp only [Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq, Spec.Stream.chunkR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.deltaPieceR _root_.Spec.Stream.deltaPieceR._f _root_.Spec.Stream.deltaPiece _root_.Spec.Stream.deltaPiece._f; (try simp only [Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq, Spec.Stream.chunkR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.deltaPieceR _root_.Spec.Stream.deltaPieceR._unary _root_.Spec.Stream.deltaPiece _root_.Spec.Stream.deltaPiece._unary; (try simp only [Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq, Spec.Stream.chunkR_eq]); (try rfl); done)

def Delta.membersR (su : StreamSetup) : Delta → List (String × Json)
  | .text s => [("content", .str s)]
  | .reasoning s => [("reasoning_content", .str s), ("reasoning", .str s)]
  | .call i j id n => [("tool_calls", arrOfR [objOfR [("index", nat i),
      ("id", .str (clientIdR su.profile su.conversation j id)), ("type", .str "function"),
      ("function", objOfR [("name", .str n), ("arguments", .str "")])]])]
  | .finalCall i id n => [("tool_calls", arrOfR [objOfR [("index", nat i), ("id", .str id), ("type", .str "function"),
      ("function", objOfR [("name", .str n), ("arguments", .str "")])]])]
  | .args i s => [("tool_calls", arrOfR [objOfR [("index", nat i), ("function", objOfR [("arguments", .str s)])]])]
  | .logprobs _ => []

theorem Delta.membersR_eq : @_root_.Spec.Stream.Delta.membersR = @_root_.Spec.Stream.Delta.members := by
  first
  | (delta _root_.Spec.Stream.Delta.membersR; (try simp only [Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq, Spec.Stream.clientIdR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.Delta.membersR _root_.Spec.Stream.Delta.members; (try simp only [Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq, Spec.Stream.clientIdR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.Delta.membersR _root_.Spec.Stream.Delta.membersR._f _root_.Spec.Stream.Delta.members _root_.Spec.Stream.Delta.members._f; (try simp only [Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq, Spec.Stream.clientIdR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.Delta.membersR _root_.Spec.Stream.Delta.membersR._unary _root_.Spec.Stream.Delta.members _root_.Spec.Stream.Delta.members._unary; (try simp only [Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq, Spec.Stream.clientIdR_eq]); (try rfl); done)

def failR (st : St) (e : NeutralError) : St × List String × Option NeutralError :=
  if st.started then ({ st with phase := .interrupted }, [Client.eventR (Client.errorJsonR (broken e)), done], none)
  else ({ st with phase := .failed }, [Client.eventR (Client.errorJsonR e), done], some e)

theorem failR_eq : @_root_.Spec.Stream.failR = @_root_.Spec.Stream.fail := by
  first
  | (delta _root_.Spec.Stream.failR; (try simp only [Spec.Client.errorJsonR_eq, Spec.Client.eventR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.failR _root_.Spec.Stream.fail; (try simp only [Spec.Client.errorJsonR_eq, Spec.Client.eventR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.failR _root_.Spec.Stream.failR._f _root_.Spec.Stream.fail _root_.Spec.Stream.fail._f; (try simp only [Spec.Client.errorJsonR_eq, Spec.Client.eventR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.failR _root_.Spec.Stream.failR._unary _root_.Spec.Stream.fail _root_.Spec.Stream.fail._unary; (try simp only [Spec.Client.errorJsonR_eq, Spec.Client.eventR_eq]); (try rfl); done)

def initialR (p : Profile) (c : Conversation) (s : Settings) (model : String) (stamp : ReplyMeta)
    (route : Option String) : St :=
  { start p.module with setup := ⟨p, c, s, model, stamp, route, issuerR p c s.endUser⟩ }

theorem initialR_eq : @_root_.Spec.Stream.initialR = @_root_.Spec.Stream.initial := by
  first
  | (delta _root_.Spec.Stream.initialR; (try simp only [Spec.issuerR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.initialR _root_.Spec.Stream.initial; (try simp only [Spec.issuerR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.initialR _root_.Spec.Stream.initialR._f _root_.Spec.Stream.initial _root_.Spec.Stream.initial._f; (try simp only [Spec.issuerR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.initialR _root_.Spec.Stream.initialR._unary _root_.Spec.Stream.initial _root_.Spec.Stream.initial._unary; (try simp only [Spec.issuerR_eq]); (try rfl); done)

end Spec.Stream
