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

/-
Impl.MirrorI.Client: the definitions of Impl.Client that reach a recursion whose depth grows with
the input, written again on loops. Each `f` is here as `fR`, which calls the R versions (the loops
themselves are in Impl/Prim and Impl/PrimI), and `fR_eq : @fR = @f` proves the two equal. Maintained
by hand: a change of `f` needs the same change here, and the proof fails until it is made.
-/

namespace Impl

def readClientR (p : Spec.Profile) (j : Spec.Json) :
    Except Spec.NeutralError (String × Spec.Conversation × Spec.Settings × List Nat) :=
  Spec.readClientR p j

theorem readClientR_eq : @_root_.Impl.readClientR = @_root_.Impl.readClient := by
  first
  | (delta _root_.Impl.readClientR; (try simp only [Spec.readClientR_eq]); (try rfl); done)
  | (delta _root_.Impl.readClientR _root_.Impl.readClient; (try simp only [Spec.readClientR_eq]); (try rfl); done)
  | (delta _root_.Impl.readClientR _root_.Impl.readClientR._f _root_.Impl.readClient _root_.Impl.readClient._f; (try simp only [Spec.readClientR_eq]); (try rfl); done)
  | (delta _root_.Impl.readClientR _root_.Impl.readClientR._unary _root_.Impl.readClient _root_.Impl.readClient._unary; (try simp only [Spec.readClientR_eq]); (try rfl); done)

def wholeR (m : String) (st : Spec.ReplyMeta) (lp : Option Spec.Json) (r : Spec.Reply) : Spec.HttpReply :=
  Spec.Client.wholeR m st lp r

theorem wholeR_eq : @_root_.Impl.wholeR = @_root_.Impl.whole := by
  first
  | (delta _root_.Impl.wholeR; (try simp only [Spec.Client.wholeR_eq]); (try rfl); done)
  | (delta _root_.Impl.wholeR _root_.Impl.whole; (try simp only [Spec.Client.wholeR_eq]); (try rfl); done)
  | (delta _root_.Impl.wholeR _root_.Impl.wholeR._f _root_.Impl.whole _root_.Impl.whole._f; (try simp only [Spec.Client.wholeR_eq]); (try rfl); done)
  | (delta _root_.Impl.wholeR _root_.Impl.wholeR._unary _root_.Impl.whole _root_.Impl.whole._unary; (try simp only [Spec.Client.wholeR_eq]); (try rfl); done)

def errorReplyR (e : Spec.NeutralError) : Spec.HttpReply := Spec.Client.errorReplyR e

theorem errorReplyR_eq : @_root_.Impl.errorReplyR = @_root_.Impl.errorReply := by
  first
  | (delta _root_.Impl.errorReplyR; (try simp only [Spec.Client.errorReplyR_eq]); (try rfl); done)
  | (delta _root_.Impl.errorReplyR _root_.Impl.errorReply; (try simp only [Spec.Client.errorReplyR_eq]); (try rfl); done)
  | (delta _root_.Impl.errorReplyR _root_.Impl.errorReplyR._f _root_.Impl.errorReply _root_.Impl.errorReply._f; (try simp only [Spec.Client.errorReplyR_eq]); (try rfl); done)
  | (delta _root_.Impl.errorReplyR _root_.Impl.errorReplyR._unary _root_.Impl.errorReply _root_.Impl.errorReply._unary; (try simp only [Spec.Client.errorReplyR_eq]); (try rfl); done)

def streamPiecesR (n : Nat) (m : String) (st : Spec.ReplyMeta) (usage : Bool) (lp : Option Spec.Json)
    (r : Except Spec.NeutralError Spec.Reply) : List String :=
  Spec.Client.stream n
    (match r with
     | .ok y => Spec.Client.streamTextR m st usage lp y
     | .error e => Spec.Client.eventR (Spec.Client.errorJsonR e))

theorem streamPiecesR_eq : @_root_.Impl.streamPiecesR = @_root_.Impl.streamPieces := by
  first
  | (delta _root_.Impl.streamPiecesR; (try simp only [Spec.Client.errorJsonR_eq, Spec.Client.eventR_eq, Spec.Client.streamTextR_eq]); (try rfl); done)
  | (delta _root_.Impl.streamPiecesR _root_.Impl.streamPieces; (try simp only [Spec.Client.errorJsonR_eq, Spec.Client.eventR_eq, Spec.Client.streamTextR_eq]); (try rfl); done)
  | (delta _root_.Impl.streamPiecesR _root_.Impl.streamPiecesR._f _root_.Impl.streamPieces _root_.Impl.streamPieces._f; (try simp only [Spec.Client.errorJsonR_eq, Spec.Client.eventR_eq, Spec.Client.streamTextR_eq]); (try rfl); done)
  | (delta _root_.Impl.streamPiecesR _root_.Impl.streamPiecesR._unary _root_.Impl.streamPieces _root_.Impl.streamPieces._unary; (try simp only [Spec.Client.errorJsonR_eq, Spec.Client.eventR_eq, Spec.Client.streamTextR_eq]); (try rfl); done)

end Impl
