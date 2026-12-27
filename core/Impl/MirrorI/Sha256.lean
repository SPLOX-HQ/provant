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

/-
Impl.MirrorI.Sha256: the definitions of Impl.Sha256 that reach a recursion whose depth grows with
the input, written again on loops. Each `f` is here as `fR`, which calls the R versions (the loops
themselves are in Impl/Prim and Impl/PrimI), and `fR_eq : @fR = @f` proves the two equal. Maintained
by hand: a change of `f` needs the same change here, and the proof fails until it is made.
-/

namespace Impl.Sha256

open Spec.Sha256 (mod32)

def wordsR (block : List Nat) : Array UInt32 :=
  ((Spec.Sha256.groupsR 4 16 block).map fun g => UInt32.ofNat (Spec.Sha256.word g)).toArray

theorem wordsR_eq : @_root_.Impl.Sha256.wordsR = @_root_.Impl.Sha256.words := by
  first
  | (delta _root_.Impl.Sha256.wordsR; (try simp only [Spec.Sha256.groupsR_eq]); (try rfl); done)
  | (delta _root_.Impl.Sha256.wordsR _root_.Impl.Sha256.words; (try simp only [Spec.Sha256.groupsR_eq]); (try rfl); done)
  | (delta _root_.Impl.Sha256.wordsR _root_.Impl.Sha256.wordsR._f _root_.Impl.Sha256.words _root_.Impl.Sha256.words._f; (try simp only [Spec.Sha256.groupsR_eq]); (try rfl); done)
  | (delta _root_.Impl.Sha256.wordsR _root_.Impl.Sha256.wordsR._unary _root_.Impl.Sha256.words _root_.Impl.Sha256.words._unary; (try simp only [Spec.Sha256.groupsR_eq]); (try rfl); done)

def compressR (hv : St) (block : List Nat) : St :=
  let w := _root_.Impl.Sha256.schedule (wordsR block) 48
  let v := rounds kw w.toList hv
  ⟨hv.a + v.a, hv.b + v.b, hv.c + v.c, hv.d + v.d, hv.e + v.e, hv.f + v.f, hv.g + v.g, hv.h + v.h⟩

theorem compressR_eq : @_root_.Impl.Sha256.compressR = @_root_.Impl.Sha256.compress := by
  first
  | (delta _root_.Impl.Sha256.compressR; (try simp only [Impl.Sha256.wordsR_eq]); (try rfl); done)
  | (delta _root_.Impl.Sha256.compressR _root_.Impl.Sha256.compress; (try simp only [Impl.Sha256.wordsR_eq]); (try rfl); done)
  | (delta _root_.Impl.Sha256.compressR _root_.Impl.Sha256.compressR._f _root_.Impl.Sha256.compress _root_.Impl.Sha256.compress._f; (try simp only [Impl.Sha256.wordsR_eq]); (try rfl); done)
  | (delta _root_.Impl.Sha256.compressR _root_.Impl.Sha256.compressR._unary _root_.Impl.Sha256.compress _root_.Impl.Sha256.compress._unary; (try simp only [Impl.Sha256.wordsR_eq]); (try rfl); done)

def digestR (m : List Nat) : List Nat :=
  let p := Spec.Sha256.pad m
  ((Spec.Sha256.groupsR 64 p.length p).foldl _root_.Impl.Sha256.compressR _root_.Impl.Sha256.h0).toNats.flatMap (Spec.Sha256.bytesBE 4)

theorem digestR_eq : @_root_.Impl.Sha256.digestR = @_root_.Impl.Sha256.digest := by
  first
  | (delta _root_.Impl.Sha256.digestR; (try simp only [Impl.Sha256.compressR_eq, Spec.Sha256.groupsR_eq]); (try rfl); done)
  | (delta _root_.Impl.Sha256.digestR _root_.Impl.Sha256.digest; (try simp only [Impl.Sha256.compressR_eq, Spec.Sha256.groupsR_eq]); (try rfl); done)
  | (delta _root_.Impl.Sha256.digestR _root_.Impl.Sha256.digestR._f _root_.Impl.Sha256.digest _root_.Impl.Sha256.digest._f; (try simp only [Impl.Sha256.compressR_eq, Spec.Sha256.groupsR_eq]); (try rfl); done)
  | (delta _root_.Impl.Sha256.digestR _root_.Impl.Sha256.digestR._unary _root_.Impl.Sha256.digest _root_.Impl.Sha256.digest._unary; (try simp only [Impl.Sha256.compressR_eq, Spec.Sha256.groupsR_eq]); (try rfl); done)

def ofCharsR (cs : List Char) : String :=
  Spec.Sha256.hex (_root_.Impl.Sha256.digestR (cs.flatMap Spec.Sha256.utf8))

theorem ofCharsR_eq : @_root_.Impl.Sha256.ofCharsR = @_root_.Impl.Sha256.ofChars := by
  first
  | (delta _root_.Impl.Sha256.ofCharsR; (try simp only [Impl.Sha256.digestR_eq]); (try rfl); done)
  | (delta _root_.Impl.Sha256.ofCharsR _root_.Impl.Sha256.ofChars; (try simp only [Impl.Sha256.digestR_eq]); (try rfl); done)
  | (delta _root_.Impl.Sha256.ofCharsR _root_.Impl.Sha256.ofCharsR._f _root_.Impl.Sha256.ofChars _root_.Impl.Sha256.ofChars._f; (try simp only [Impl.Sha256.digestR_eq]); (try rfl); done)
  | (delta _root_.Impl.Sha256.ofCharsR _root_.Impl.Sha256.ofCharsR._unary _root_.Impl.Sha256.ofChars _root_.Impl.Sha256.ofChars._unary; (try simp only [Impl.Sha256.digestR_eq]); (try rfl); done)

end Impl.Sha256
