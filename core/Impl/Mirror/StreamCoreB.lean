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
import Impl.Prim.StreamCore
import Impl.Mirror.StreamCore

/-
Impl.Mirror.StreamCoreB: the definitions of Spec.StreamCore that reach a recursion whose depth grows
with the input, written again on loops. Each `f` is here as `fR`, which calls the R versions (the
loops themselves are in Impl/Prim and Impl/PrimI), and `fR_eq : @fR = @f` proves the two equal.
Maintained by hand: a change of `f` needs the same change here, and the proof fails until it is
made.
-/

namespace Spec.Stream

open Json

def frameByteR (carry : List UInt8) (b : UInt8) : List UInt8 × Option Item :=
  let bs := carry ++ [b]
  if bs.length < 12 then (bs, none) else
  let total := be (bs.take 4)
  let hl := be ((bs.drop 4).take 4)
  if total < 16 + hl then ([], some (.bad "an event-stream frame whose length cannot hold its parts"))
  else if bs.length < total then (bs, none)
  else
    match headersR (hl + 1) ((bs.drop 12).take hl), Lenient.readJsonR (strOf (_root_.Spec.Stream.textR ((bs.drop (12 + hl)).take (total - 16 - hl)))) with
    | some hs, some j => ([], some (.frame ⟨hs, j⟩))
    | _, _ => ([], some (.bad "an event-stream frame that does not parse"))

theorem frameByteR_eq : @_root_.Spec.Stream.frameByteR = @_root_.Spec.Stream.frameByte := by
  first
  | (delta _root_.Spec.Stream.frameByteR; (try simp only [Spec.Stream.Lenient.readJsonR_eq, Spec.Stream.headersR_eq, Spec.Stream.textR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.frameByteR _root_.Spec.Stream.frameByte; (try simp only [Spec.Stream.Lenient.readJsonR_eq, Spec.Stream.headersR_eq, Spec.Stream.textR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.frameByteR _root_.Spec.Stream.frameByteR._f _root_.Spec.Stream.frameByte _root_.Spec.Stream.frameByte._f; (try simp only [Spec.Stream.Lenient.readJsonR_eq, Spec.Stream.headersR_eq, Spec.Stream.textR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.frameByteR _root_.Spec.Stream.frameByteR._unary _root_.Spec.Stream.frameByte _root_.Spec.Stream.frameByte._unary; (try simp only [Spec.Stream.Lenient.readJsonR_eq, Spec.Stream.headersR_eq, Spec.Stream.textR_eq]); (try rfl); done)

def _root_.Spec.StreamState.partR (st : St) (j : Nat) : Option Part := st.parts[j]?.map (·.partR)

theorem _root_.Spec.StreamState.partR_eq : @_root_.Spec.StreamState.partR = @_root_.Spec.StreamState.part := by
  first
  | (delta _root_.Spec.StreamState.partR; (try simp only [Spec.StreamPart.partR_eq]); (try rfl); done)
  | (delta _root_.Spec.StreamState.partR _root_.Spec.StreamState.part; (try simp only [Spec.StreamPart.partR_eq]); (try rfl); done)
  | (delta _root_.Spec.StreamState.partR _root_.Spec.StreamState.partR._f _root_.Spec.StreamState.part _root_.Spec.StreamState.part._f; (try simp only [Spec.StreamPart.partR_eq]); (try rfl); done)
  | (delta _root_.Spec.StreamState.partR _root_.Spec.StreamState.partR._unary _root_.Spec.StreamState.part _root_.Spec.StreamState.part._unary; (try simp only [Spec.StreamPart.partR_eq]); (try rfl); done)

def _root_.Spec.StreamState.turnPartsR (st : St) : List Part := st.parts.toList.map (·.partR)

theorem _root_.Spec.StreamState.turnPartsR_eq : @_root_.Spec.StreamState.turnPartsR = @_root_.Spec.StreamState.turnParts := by
  first
  | (delta _root_.Spec.StreamState.turnPartsR; (try simp only [Spec.StreamPart.partR_eq]); (try rfl); done)
  | (delta _root_.Spec.StreamState.turnPartsR _root_.Spec.StreamState.turnParts; (try simp only [Spec.StreamPart.partR_eq]); (try rfl); done)
  | (delta _root_.Spec.StreamState.turnPartsR _root_.Spec.StreamState.turnPartsR._f _root_.Spec.StreamState.turnParts _root_.Spec.StreamState.turnParts._f; (try simp only [Spec.StreamPart.partR_eq]); (try rfl); done)
  | (delta _root_.Spec.StreamState.turnPartsR _root_.Spec.StreamState.turnPartsR._unary _root_.Spec.StreamState.turnParts _root_.Spec.StreamState.turnParts._unary; (try simp only [Spec.StreamPart.partR_eq]); (try rfl); done)

def _root_.Spec.StreamState.shownPartsR (st : St) : List Part := st.turnPartsR.take st.boundary

theorem _root_.Spec.StreamState.shownPartsR_eq : @_root_.Spec.StreamState.shownPartsR = @_root_.Spec.StreamState.shownParts := by
  first
  | (delta _root_.Spec.StreamState.shownPartsR; (try simp only [Spec.StreamState.turnPartsR_eq]); (try rfl); done)
  | (delta _root_.Spec.StreamState.shownPartsR _root_.Spec.StreamState.shownParts; (try simp only [Spec.StreamState.turnPartsR_eq]); (try rfl); done)
  | (delta _root_.Spec.StreamState.shownPartsR _root_.Spec.StreamState.shownPartsR._f _root_.Spec.StreamState.shownParts _root_.Spec.StreamState.shownParts._f; (try simp only [Spec.StreamState.turnPartsR_eq]); (try rfl); done)
  | (delta _root_.Spec.StreamState.shownPartsR _root_.Spec.StreamState.shownPartsR._unary _root_.Spec.StreamState.shownParts _root_.Spec.StreamState.shownParts._unary; (try simp only [Spec.StreamState.turnPartsR_eq]); (try rfl); done)

def _root_.Spec.StreamState.resealR (st : St) (key : String) (f : String → String) : St :=
  match st.block key with
  | some b =>
    match st.partR b.position with
    | some x => st.setPart b.position { x with sealed := x.sealed.map fun s => { s with payload := f s.payload } }
    | none => st
  | none => st

theorem _root_.Spec.StreamState.resealR_eq : @_root_.Spec.StreamState.resealR = @_root_.Spec.StreamState.reseal := by
  first
  | (delta _root_.Spec.StreamState.resealR; (try simp only [Spec.StreamState.partR_eq]); (try rfl); done)
  | (delta _root_.Spec.StreamState.resealR _root_.Spec.StreamState.reseal; (try simp only [Spec.StreamState.partR_eq]); (try rfl); done)
  | (delta _root_.Spec.StreamState.resealR _root_.Spec.StreamState.resealR._f _root_.Spec.StreamState.reseal _root_.Spec.StreamState.reseal._f; (try simp only [Spec.StreamState.partR_eq]); (try rfl); done)
  | (delta _root_.Spec.StreamState.resealR _root_.Spec.StreamState.resealR._unary _root_.Spec.StreamState.reseal _root_.Spec.StreamState.reseal._unary; (try simp only [Spec.StreamState.partR_eq]); (try rfl); done)

def _root_.Spec.StreamState.closeBlockR (st : St) (b : OpenBlock) : St :=
  if b.arguments = "" then st else
  match st.partR b.position with
  | none => st
  | some x =>
    let a := argsRead b.arguments (Lenient.readObjR b.arguments)
    st.setPart b.position (match readJsonR b.sealed, x.common with
      | some j, _ => Anthropic.partR (tag st) (.raw (setMemberR "input" (.obj a) j))
      | none, .toolCall i n _ => { x with common := .toolCall i n a }
      | none, _ => x)

theorem _root_.Spec.StreamState.closeBlockR_eq : @_root_.Spec.StreamState.closeBlockR = @_root_.Spec.StreamState.closeBlock := by
  first
  | (delta _root_.Spec.StreamState.closeBlockR; (try simp only [Spec.Anthropic.partR_eq, Spec.Stream.Lenient.readObjR_eq, Spec.Stream.Lenient.readJsonR_eq, Spec.StreamState.partR_eq, Spec.readJsonR_eq, Spec.setMemberR_eq]); (try rfl); done)
  | (delta _root_.Spec.StreamState.closeBlockR _root_.Spec.StreamState.closeBlock; (try simp only [Spec.Anthropic.partR_eq, Spec.Stream.Lenient.readObjR_eq, Spec.Stream.Lenient.readJsonR_eq, Spec.StreamState.partR_eq, Spec.readJsonR_eq, Spec.setMemberR_eq]); (try rfl); done)
  | (delta _root_.Spec.StreamState.closeBlockR _root_.Spec.StreamState.closeBlockR._f _root_.Spec.StreamState.closeBlock _root_.Spec.StreamState.closeBlock._f; (try simp only [Spec.Anthropic.partR_eq, Spec.Stream.Lenient.readObjR_eq, Spec.Stream.Lenient.readJsonR_eq, Spec.StreamState.partR_eq, Spec.readJsonR_eq, Spec.setMemberR_eq]); (try rfl); done)
  | (delta _root_.Spec.StreamState.closeBlockR _root_.Spec.StreamState.closeBlockR._unary _root_.Spec.StreamState.closeBlock _root_.Spec.StreamState.closeBlock._unary; (try simp only [Spec.Anthropic.partR_eq, Spec.Stream.Lenient.readObjR_eq, Spec.Stream.Lenient.readJsonR_eq, Spec.StreamState.partR_eq, Spec.readJsonR_eq, Spec.setMemberR_eq]); (try rfl); done)

def _root_.Spec.StreamState.closeCallsR (st : St) : St :=
  st.blocks.foldl (fun st b => st.closeBlockR b) st

theorem _root_.Spec.StreamState.closeCallsR_eq : @_root_.Spec.StreamState.closeCallsR = @_root_.Spec.StreamState.closeCalls := by
  first
  | (delta _root_.Spec.StreamState.closeCallsR; (try simp only [Spec.StreamState.closeBlockR_eq]); (try rfl); done)
  | (delta _root_.Spec.StreamState.closeCallsR _root_.Spec.StreamState.closeCalls; (try simp only [Spec.StreamState.closeBlockR_eq]); (try rfl); done)
  | (delta _root_.Spec.StreamState.closeCallsR _root_.Spec.StreamState.closeCallsR._f _root_.Spec.StreamState.closeCalls _root_.Spec.StreamState.closeCalls._f; (try simp only [Spec.StreamState.closeBlockR_eq]); (try rfl); done)
  | (delta _root_.Spec.StreamState.closeCallsR _root_.Spec.StreamState.closeCallsR._unary _root_.Spec.StreamState.closeCalls _root_.Spec.StreamState.closeCalls._unary; (try simp only [Spec.StreamState.closeBlockR_eq]); (try rfl); done)

def _root_.Spec.StreamState.textR (st : St) (s : String) : St × List Delta :=
  if s = "" then (st, []) else
  match st.block "text" with
  | some _ => st.growR "text" s
  | none => st.add "text" ⟨.text s, none, false⟩

theorem _root_.Spec.StreamState.textR_eq : @_root_.Spec.StreamState.textR = @_root_.Spec.StreamState.text := by
  first
  | (delta _root_.Spec.StreamState.textR; (try simp only [Spec.StreamState.growR_eq]); (try rfl); done)
  | (delta _root_.Spec.StreamState.textR _root_.Spec.StreamState.text; (try simp only [Spec.StreamState.growR_eq]); (try rfl); done)
  | (delta _root_.Spec.StreamState.textR _root_.Spec.StreamState.textR._f _root_.Spec.StreamState.text _root_.Spec.StreamState.text._f; (try simp only [Spec.StreamState.growR_eq]); (try rfl); done)
  | (delta _root_.Spec.StreamState.textR _root_.Spec.StreamState.textR._unary _root_.Spec.StreamState.text _root_.Spec.StreamState.text._unary; (try simp only [Spec.StreamState.growR_eq]); (try rfl); done)

def _root_.Spec.StreamState.reasonR (st : St) (s sl : String) : St × List Delta :=
  if s = "" ∧ sl = "" then (st, []) else
  match st.block "reasoning" with
  | some _ => let (st, ds) := st.growR "reasoning" s; (st.resealR "reasoning" (· ++ sl), ds)
  | none => st.add "reasoning" ⟨.reasoning s, some ⟨tag st, sl⟩, false⟩

theorem _root_.Spec.StreamState.reasonR_eq : @_root_.Spec.StreamState.reasonR = @_root_.Spec.StreamState.reason := by
  first
  | (delta _root_.Spec.StreamState.reasonR; (try simp only [Spec.StreamState.growR_eq, Spec.StreamState.resealR_eq]); (try rfl); done)
  | (delta _root_.Spec.StreamState.reasonR _root_.Spec.StreamState.reason; (try simp only [Spec.StreamState.growR_eq, Spec.StreamState.resealR_eq]); (try rfl); done)
  | (delta _root_.Spec.StreamState.reasonR _root_.Spec.StreamState.reasonR._f _root_.Spec.StreamState.reason _root_.Spec.StreamState.reason._f; (try simp only [Spec.StreamState.growR_eq, Spec.StreamState.resealR_eq]); (try rfl); done)
  | (delta _root_.Spec.StreamState.reasonR _root_.Spec.StreamState.reasonR._unary _root_.Spec.StreamState.reason _root_.Spec.StreamState.reason._unary; (try simp only [Spec.StreamState.growR_eq, Spec.StreamState.resealR_eq]); (try rfl); done)

def _root_.Spec.StreamState.thinkTextR (st : St) (s : String) : St × List Delta :=
  let buf := charsR (st.held ++ s)
  match st.think with
  | .after => st.textR s
  | .before =>
    if openTag.isPrefixOf buf then
      let (st, ds) := { st with think := .inside, held := "" }.add "reasoning" ⟨.reasoning "", some ⟨tag st, ""⟩, false⟩
      let rest := buf.drop openTag.length
      match Chat.splitOnR closeTag rest with
      | some (a, b) =>
        let (st, ds1) := st.growR "reasoning" (strOf a)
        let (st, ds2) := { st with think := .after }.textR (strOf b)
        (st, ds ++ ds1 ++ ds2)
      | none =>
        let k := holdBack closeTag rest
        let (st, ds1) := st.growR "reasoning" (strOf (rest.take (rest.length - k)))
        ({ st with held := strOf (rest.drop (rest.length - k)) }, ds ++ ds1)
    else if buf.isPrefixOf openTag then ({ st with held := strOf buf }, [])
    else { st with think := .after, held := "" }.textR (strOf buf)
  | .inside =>
    match Chat.splitOnR closeTag buf with
    | some (a, b) =>
      let (st, ds1) := { st with held := "" }.growR "reasoning" (strOf a)
      let (st, ds2) := { st with think := .after }.textR (strOf b)
      (st, ds1 ++ ds2)
    | none =>
      let k := holdBack closeTag buf
      let (st, ds) := st.growR "reasoning" (strOf (buf.take (buf.length - k)))
      ({ st with held := strOf (buf.drop (buf.length - k)) }, ds)

theorem _root_.Spec.StreamState.thinkTextR_eq : @_root_.Spec.StreamState.thinkTextR = @_root_.Spec.StreamState.thinkText := by
  first
  | (delta _root_.Spec.StreamState.thinkTextR; (try simp only [Spec.Chat.splitOnR_eq, Spec.StreamState.growR_eq, Spec.StreamState.textR_eq, Spec.charsR_eq]); (try rfl); done)
  | (delta _root_.Spec.StreamState.thinkTextR _root_.Spec.StreamState.thinkText; (try simp only [Spec.Chat.splitOnR_eq, Spec.StreamState.growR_eq, Spec.StreamState.textR_eq, Spec.charsR_eq]); (try rfl); done)
  | (delta _root_.Spec.StreamState.thinkTextR _root_.Spec.StreamState.thinkTextR._f _root_.Spec.StreamState.thinkText _root_.Spec.StreamState.thinkText._f; (try simp only [Spec.Chat.splitOnR_eq, Spec.StreamState.growR_eq, Spec.StreamState.textR_eq, Spec.charsR_eq]); (try rfl); done)
  | (delta _root_.Spec.StreamState.thinkTextR _root_.Spec.StreamState.thinkTextR._unary _root_.Spec.StreamState.thinkText _root_.Spec.StreamState.thinkText._unary; (try simp only [Spec.Chat.splitOnR_eq, Spec.StreamState.growR_eq, Spec.StreamState.textR_eq, Spec.charsR_eq]); (try rfl); done)

def _root_.Spec.StreamState.flushThinkR (st : St) : St :=
  match st.think with
  | .before => ({ st with think := .after, held := "" }.textR st.held).1
  | .after => st
  | .inside =>
    match st.block "reasoning" with
    | some b =>
      match st.partR b.position with
      | some ⟨.reasoning r, _, _⟩ =>
        { st.setPart b.position ⟨.text ("<think>" ++ r ++ st.held), none, false⟩ with think := .after, held := "" }
      | _ => st
    | none => st

theorem _root_.Spec.StreamState.flushThinkR_eq : @_root_.Spec.StreamState.flushThinkR = @_root_.Spec.StreamState.flushThink := by
  first
  | (delta _root_.Spec.StreamState.flushThinkR; (try simp only [Spec.StreamState.partR_eq, Spec.StreamState.textR_eq]); (try rfl); done)
  | (delta _root_.Spec.StreamState.flushThinkR _root_.Spec.StreamState.flushThink; (try simp only [Spec.StreamState.partR_eq, Spec.StreamState.textR_eq]); (try rfl); done)
  | (delta _root_.Spec.StreamState.flushThinkR _root_.Spec.StreamState.flushThinkR._f _root_.Spec.StreamState.flushThink _root_.Spec.StreamState.flushThink._f; (try simp only [Spec.StreamState.partR_eq, Spec.StreamState.textR_eq]); (try rfl); done)
  | (delta _root_.Spec.StreamState.flushThinkR _root_.Spec.StreamState.flushThinkR._unary _root_.Spec.StreamState.flushThink _root_.Spec.StreamState.flushThink._unary; (try simp only [Spec.StreamState.partR_eq, Spec.StreamState.textR_eq]); (try rfl); done)

def unshownTextR (st : St) : String :=
  match st.think with
  | .before => st.held
  | .after => ""
  | .inside =>
    match st.block "reasoning" with
    | some b =>
      match st.partR b.position with
      | some ⟨.reasoning r, _, _⟩ => "<think>" ++ r ++ st.held
      | _ => ""
    | none => ""

theorem unshownTextR_eq : @_root_.Spec.Stream.unshownTextR = @_root_.Spec.Stream.unshownText := by
  first
  | (delta _root_.Spec.Stream.unshownTextR; (try simp only [Spec.StreamState.partR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.unshownTextR _root_.Spec.Stream.unshownText; (try simp only [Spec.StreamState.partR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.unshownTextR _root_.Spec.Stream.unshownTextR._f _root_.Spec.Stream.unshownText _root_.Spec.Stream.unshownText._f; (try simp only [Spec.StreamState.partR_eq]); (try rfl); done)
  | (delta _root_.Spec.Stream.unshownTextR _root_.Spec.Stream.unshownTextR._unary _root_.Spec.Stream.unshownText _root_.Spec.Stream.unshownText._unary; (try simp only [Spec.StreamState.partR_eq]); (try rfl); done)

end Spec.Stream
