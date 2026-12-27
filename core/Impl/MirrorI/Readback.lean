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

/-
Impl.MirrorI.Readback: `Spec.Stream.Readback.readsBack`, the check that a whole text stream reads
back as a chat.completions client reads it, with the recursions whose depth grows with the input
replaced: the pieces of the deltas by a loop into an `Array` (`piecesCA`), the items of an array by
`Json.Items.toListR`, JSON texts by the printer of Impl.Json (`Json.textR`) and read back by the
reader machine of `Spec.Stream.Lenient` (`Lenient.run`), the stream bytes by `Lines.bytesB`, the
reply and its end by the R copies of `raw`, `finish`, `clientUsage`, `rest`, `Client.ofReply`,
`Routed.withRoute`, `Client.usageJson`, `Client.turnOf`.

Contract: `readsBackR_eq : @readsBackR = @readsBack`. Maintained by hand.
-/

namespace Spec.Stream.Readback

open Json

theorem itemList_toList : ∀ is : Json.Items, itemList is = is.toList
  | .nil => rfl
  | .cons h t => by simp only [itemList, Json.Items.toList, itemList_toList t]

def elemsR (j : Option Json) : List Json :=
  match j with
  | some (.arr is) => is.toListR
  | _ => []

theorem elemsR_eq : @elemsR = @elems := by
  funext j
  cases j with
  | none => rfl
  | some x =>
    cases x <;> first
      | rfl
      | simp only [elemsR, elems, Json.Items.toListR_eq, itemList_toList]

def nthR (j : Option Json) (i : Nat) : Option Json := (elemsR j)[i]?

theorem nthR_eq : @nthR = @nth := by
  funext j i
  simp only [nthR, nth, elemsR_eq]

def foldChunkR (a : Acc) (j : Json) : Acc :=
  let ch := nthR (field j "choices") 0
  let d := get ch "delta"
  { role := match a.role with
      | some r => some r
      | none => someNonNull (get d "role"),
    content := a.content ++ text? (get d "content"),
    reasoningContent := a.reasoningContent ++ text? (get d "reasoning_content"),
    reasoning := a.reasoning ++ text? (get d "reasoning"),
    calls := (elemsR (get d "tool_calls")).foldl addCall a.calls,
    provant := match someNonNull (get d "provant") with
      | some s => some s
      | none => a.provant,
    finish := match someNonNull (get ch "finish_reason") with
      | some f => some f
      | none => a.finish,
    usage := match someNonNull (field j "usage") with
      | some u => some u
      | none => a.usage }

theorem foldChunkR_eq : @foldChunkR = @foldChunk := by
  funext a j
  simp only [foldChunkR, foldChunk, nthR_eq, elemsR_eq] <;> rfl

/-- `readChars` on the reader machine. -/
def readCharsR (cs : List Char) : Option Json :=
  match Lenient.run [] (.val (cs.length + 1) cs) with
  | some (j, r) => if Lenient.skipWs r = [] then some j else none
  | none => none

theorem readCharsR_eq : @readCharsR = @readChars := by
  funext cs
  unfold readCharsR readChars
  rw [(Lenient.run_spec _).1]
  cases Lenient.pVal (cs.length + 1) cs with
  | none => rfl
  | some x => obtain ⟨j, r⟩ := x; simp only [Lenient.run_nil_ret]

def chunksR (ps : List (List Char)) : List Json :=
  (ps.flatMap fun x => (lines [] x).filterMap payload).filterMap readCharsR

theorem chunksR_eq : @chunksR = @chunks := by
  funext ps
  simp only [chunksR, chunks, readCharsR_eq]

def accOfR (ps : List (List Char)) : Acc := (chunksR ps).foldl foldChunkR Acc.empty

theorem accOfR_eq : @accOfR = @accOf := by
  funext ps
  simp only [accOfR, accOf, chunksR_eq, foldChunkR_eq]

def callJsonR (c : CallAcc) : Json :=
  objOfR [("id", c.id.getD .null), ("type", .str "function"),
         ("function", objOfR [("name", c.name.getD .null), ("arguments", .str c.arguments)])]

theorem callJsonR_eq : @callJsonR = @callJson := by
  funext c
  simp only [callJsonR, callJson, Json.objOfR_eq]

def messageR (a : Acc) : Json :=
  objOfR ([("role", .str "assistant"), ("content", if a.content = "" then .null else .str a.content)] ++
       (if a.calls = [] then [] else [("tool_calls", arrOfR (a.calls.map callJsonR))]) ++
       (match a.provant with
        | some s => [("provant", s)]
        | none => []))

theorem messageR_eq : @messageR = @message := by
  funext a
  simp only [messageR, message, Json.objOfR_eq, Json.arrOfR_eq, callJsonR_eq] <;> rfl

def eventCR (j : Json) : List Char := ['d', 'a', 't', 'a', ':', ' '] ++ Json.textR j ++ ['\n', '\n']

theorem eventCR_eq : @eventCR = @eventC := by
  funext j
  simp only [eventCR, eventC, Json.textR_eq]

def chunkCR (su : StreamSetup) (rest : List (String × Json)) : List Char :=
  eventCR (objOfR (Client.head su.model su.stamp "chat.completion.chunk" ++ rest))

theorem chunkCR_eq : @chunkCR = @chunkC := by
  funext su rest
  simp only [chunkCR, chunkC, eventCR_eq, Json.objOfR_eq]

def deltaPieceCR (su : StreamSetup) (d : List (String × Json)) : List Char :=
  chunkCR su [("choices", arrOfR [objOfR [("index", nat 0), ("delta", objOfR d), ("finish_reason", .null)]])]

theorem deltaPieceCR_eq : @deltaPieceCR = @deltaPieceC := by
  funext su d
  simp only [deltaPieceCR, deltaPieceC, chunkCR_eq, Json.objOfR_eq, Json.arrOfR_eq]

/-- The piece of one delta, as `piecesC` gives it. -/
def pieceC (su : StreamSetup) (started : Bool) (d : Delta) : List Char :=
  let role := if started then [] else [("role", .str "assistant")]
  match d with
  | .logprobs j => chunkC su [("choices", arrOf [objOf [("index", nat 0), ("delta", objOf role),
      ("logprobs", j), ("finish_reason", .null)]])]
  | _ => deltaPieceC su (role ++ d.members su)

theorem piecesC_cons (su : StreamSetup) (started : Bool) (d : Delta) (ds : List Delta) :
    piecesC su started (d :: ds) = pieceC su started d :: piecesC su true ds := by
  simp only [piecesC, pieceC] <;> rfl

def pieceCR (su : StreamSetup) (started : Bool) (d : Delta) : List Char :=
  let role := if started then [] else [("role", .str "assistant")]
  match d with
  | .logprobs j => chunkCR su [("choices", arrOfR [objOfR [("index", nat 0), ("delta", objOfR role),
      ("logprobs", j), ("finish_reason", .null)]])]
  | _ => deltaPieceCR su (role ++ d.membersR su)

theorem pieceCR_eq : @pieceCR = @pieceC := by
  funext su started d
  simp only [pieceCR, pieceC, chunkCR_eq, deltaPieceCR_eq, Json.objOfR_eq, Json.arrOfR_eq,
    Delta.membersR_eq]

/-- `piecesC` as a loop. -/
def piecesCA (su : StreamSetup) (acc : Array (List Char)) (started : Bool) :
    List Delta → Array (List Char)
  | [] => acc
  | d :: ds => piecesCA su (acc.push (pieceCR su started d)) true ds

theorem piecesCA_eq (su : StreamSetup) : ∀ (ds : List Delta) (acc : Array (List Char)) (started : Bool),
    (piecesCA su acc started ds).toList = acc.toList ++ piecesC su started ds
  | [], acc, started => by simp [piecesCA, piecesC]
  | d :: ds, acc, started => by
    rw [piecesCA, piecesCA_eq su ds, piecesC_cons, pieceCR_eq]
    simp

def piecesCR (su : StreamSetup) (started : Bool) (ds : List Delta) : List (List Char) :=
  (piecesCA su #[] started ds).toList

theorem piecesCR_eq : @piecesCR = @piecesC := by
  funext su started ds
  rw [piecesCR, piecesCA_eq]
  simp

def finalCR (st : St) (r : Reply) (ds : List Delta) : List (List Char) :=
  let su := st.setup
  let started := st.started || !ds.isEmpty
  let (m, fr, u) := Client.ofReplyR r
  let m := match su.route with
    | some s => Routed.withRouteR s m
    | none => m
  let first := if started then [] else [("role", .str "assistant"), ("content", .str "")]
  let last := first ++ ((m.field? "provant").map fun x => ("provant", x)).toList
  piecesCR su st.started ds ++ (if last = [] then [] else [deltaPieceCR su last]) ++
    [chunkCR su [("choices", arrOfR [objOfR [("index", nat 0), ("delta", objOfR []), ("finish_reason", .str fr)]])]]
    ++ (if su.settings.streamUsage then [chunkCR su [("choices", arrOfR []), ("usage", Client.usageJsonR u)]] else [])
    ++ [['d', 'a', 't', 'a', ':', ' ', '[', 'D', 'O', 'N', 'E', ']', '\n', '\n']]

theorem finalCR_eq : @finalCR = @finalC := by
  funext st r ds
  simp only [finalCR, finalC, Client.ofReplyR_eq, Routed.withRouteR_eq, piecesCR_eq, deltaPieceCR_eq,
    chunkCR_eq, Json.objOfR_eq, Json.arrOfR_eq, Client.usageJsonR_eq] <;> rfl

def closeCR (st : St) : Option (List (List Char)) :=
  let p := st.setup.profile
  let su := st.setup
  if st.phase ≠ .streaming then none else
  match rawR (core st) with
  | .error _ => none
  | .ok r =>
    match finishR p su.conversation su.settings.endUser r with
    | .error _ => none
    | .ok r =>
      let r := r.withUsage (clientUsageR p.module (.obj st.reported))
      match restR p su.conversation st r with
      | none => none
      | some ds => some (finalCR st r ds)

theorem closeCR_eq : @closeCR = @closeC := by
  funext st
  simp only [closeCR, closeC, rawR_eq, Spec.finishR_eq, Spec.clientUsageR_eq, restR_eq, finalCR_eq] <;> rfl

def sessionR (p : Profile) (c : Conversation) (u : Option String) (w : String) : Option (List (List Char)) :=
  let s0 := initial p c { (coreSetup p.module).settings with endUser := u } "" ⟨"", 0⟩ none
  match Impl.Lines.bytesB p.module (core s0) w.toUTF8 with
  | (st, ds, none) =>
    match closeCR (back s0 st) with
    | some fin => some (piecesCR s0.setup false ds ++ fin)
    | none => none
  | _ => none

theorem sessionR_eq : @sessionR = @session := by
  funext p c u w
  simp only [sessionR, session, Impl.Lines.bytesB_eq, Impl.Lines.bytesR_eq, Impl.Lines.bytes_eq,
    closeCR_eq, piecesCR_eq] <;> rfl

def readsBackR (p : Profile) (c : Conversation) (u : Option String) (x : StreamInput) (y : Reply) : Bool :=
  match x, y with
  | .text cs, .turn t _ _ =>
    match sessionR p c u (String.join cs) with
    | some ps =>
      let a := accOfR ps
      a.provant.isSome &&
        match Client.turnOfR 1 (messageR a) with
        | .ok (some (false, t')) => _root_.Decidable.decide (t' = t)
        | _ => false
    | none => false
  | _, _ => true

theorem readsBackR_eq : @readsBackR = @readsBack := by
  funext p c u x y
  simp only [readsBackR, readsBack, sessionR_eq, accOfR_eq, messageR_eq, Client.turnOfR_eq] <;> rfl

def closeErrorR (st : St) : Option NeutralError :=
  let p := st.setup.profile
  let su := st.setup
  match rawR (core st) with
  | .error f => some (f.errorR p)
  | .ok r =>
    match finishR p su.conversation su.settings.endUser r with
    | .error e => some e
    | .ok r =>
      match restR p su.conversation st (r.withUsage (clientUsageR p.module (.obj st.reported))) with
      | none => some (malformed p "a stream whose events do not add up as they arrive")
      | some _ => none

theorem closeErrorR_eq : @closeErrorR = @closeError := by
  funext st
  simp only [closeErrorR, closeError, rawR_eq, Spec.finishR_eq, Spec.clientUsageR_eq, restR_eq,
    Spec.Fail.errorR_eq] <;> rfl

def endedR (p : Profile) (c : Conversation) (u : Option String) (w : String) : Option NeutralError :=
  let s0 := initial p c { (coreSetup p.module).settings with endUser := u } "" ⟨"", 0⟩ none
  match Impl.Lines.bytesB p.module (core s0) w.toUTF8 with
  | (st, _, some f) => some (shownError (back s0 st) (f.errorR p))
  | (st, _, none) => (closeErrorR (back s0 st)).map (shownError (back s0 st))

theorem endedR_eq : @endedR = @ended := by
  funext p c u w
  simp only [endedR, ended, Impl.Lines.bytesB_eq, Impl.Lines.bytesR_eq, Impl.Lines.bytes_eq,
    closeErrorR_eq, Spec.Fail.errorR_eq] <;> rfl

def endsMalR (p : Profile) (c : Conversation) (u : Option String) (w : String) : Bool :=
  match endedR p c u w with
  | some e => shownMal e
  | none => false

theorem endsMalR_eq : @endsMalR = @endsMal := by
  funext p c u w
  simp only [endsMalR, endsMal, endedR_eq]
  rfl

end Spec.Stream.Readback
