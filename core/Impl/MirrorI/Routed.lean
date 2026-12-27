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
Impl.MirrorI.Routed: the definitions of Impl.Routed that reach a recursion whose depth grows with
the input, written again on loops. Each `f` is here as `fR`, which calls the R versions (the loops
themselves are in Impl/Prim and Impl/PrimI), and `fR_eq : @fR = @f` proves the two equal. Maintained
by hand: a change of `f` needs the same change here, and the proof fails until it is made.
-/

namespace Impl

def unrouteR (j : Spec.Json) : Spec.Json := Spec.Routed.unrouteR j

theorem unrouteR_eq : @_root_.Impl.unrouteR = @_root_.Impl.unroute := by
  first
  | (delta _root_.Impl.unrouteR; (try simp only [Spec.Routed.unrouteR_eq]); (try rfl); done)
  | (delta _root_.Impl.unrouteR _root_.Impl.unroute; (try simp only [Spec.Routed.unrouteR_eq]); (try rfl); done)
  | (delta _root_.Impl.unrouteR _root_.Impl.unrouteR._f _root_.Impl.unroute _root_.Impl.unroute._f; (try simp only [Spec.Routed.unrouteR_eq]); (try rfl); done)
  | (delta _root_.Impl.unrouteR _root_.Impl.unrouteR._unary _root_.Impl.unroute _root_.Impl.unroute._unary; (try simp only [Spec.Routed.unrouteR_eq]); (try rfl); done)

def routedWholeR (m : String) (st : Spec.ReplyMeta) (state : String) (lp : Option Spec.Json) (r : Spec.Reply) :
    Spec.HttpReply :=
  Spec.Routed.wholeR m st state lp r

theorem routedWholeR_eq : @_root_.Impl.routedWholeR = @_root_.Impl.routedWhole := by
  first
  | (delta _root_.Impl.routedWholeR; (try simp only [Spec.Routed.wholeR_eq]); (try rfl); done)
  | (delta _root_.Impl.routedWholeR _root_.Impl.routedWhole; (try simp only [Spec.Routed.wholeR_eq]); (try rfl); done)
  | (delta _root_.Impl.routedWholeR _root_.Impl.routedWholeR._f _root_.Impl.routedWhole _root_.Impl.routedWhole._f; (try simp only [Spec.Routed.wholeR_eq]); (try rfl); done)
  | (delta _root_.Impl.routedWholeR _root_.Impl.routedWholeR._unary _root_.Impl.routedWhole _root_.Impl.routedWhole._unary; (try simp only [Spec.Routed.wholeR_eq]); (try rfl); done)

def routedStreamR (n : Nat) (m : String) (st : Spec.ReplyMeta) (usage : Bool) (state : String)
    (lp : Option Spec.Json) (r : Except Spec.NeutralError Spec.Reply) : List String :=
  Spec.Client.stream n
    (match r with
     | .ok y => Spec.Routed.streamTextR m st usage state lp y
     | .error e => Spec.Client.eventR (Spec.Client.errorJsonR e))

theorem routedStreamR_eq : @_root_.Impl.routedStreamR = @_root_.Impl.routedStream := by
  first
  | (delta _root_.Impl.routedStreamR; (try simp only [Spec.Client.errorJsonR_eq, Spec.Client.eventR_eq, Spec.Routed.streamTextR_eq]); (try rfl); done)
  | (delta _root_.Impl.routedStreamR _root_.Impl.routedStream; (try simp only [Spec.Client.errorJsonR_eq, Spec.Client.eventR_eq, Spec.Routed.streamTextR_eq]); (try rfl); done)
  | (delta _root_.Impl.routedStreamR _root_.Impl.routedStreamR._f _root_.Impl.routedStream _root_.Impl.routedStream._f; (try simp only [Spec.Client.errorJsonR_eq, Spec.Client.eventR_eq, Spec.Routed.streamTextR_eq]); (try rfl); done)
  | (delta _root_.Impl.routedStreamR _root_.Impl.routedStreamR._unary _root_.Impl.routedStream _root_.Impl.routedStream._unary; (try simp only [Spec.Client.errorJsonR_eq, Spec.Client.eventR_eq, Spec.Routed.streamTextR_eq]); (try rfl); done)

end Impl
