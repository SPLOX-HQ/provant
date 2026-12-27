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

/-
Impl.Mirror.RoutedB: the definitions of Spec.Routed that reach a recursion whose depth grows with
the input, written again on loops. Each `f` is here as `fR`, which calls the R versions (the loops
themselves are in Impl/Prim and Impl/PrimI), and `fR_eq : @fR = @f` proves the two equal. Maintained
by hand: a change of `f` needs the same change here, and the proof fails until it is made.
-/

namespace Spec.Routed

open Json

def unrouteMessageR : Json → Json
  | .obj ms => .obj (unrouteMessageMembersR ms)
  | m => m

theorem unrouteMessageR_eq : @_root_.Spec.Routed.unrouteMessageR = @_root_.Spec.Routed.unrouteMessage := by
  first
  | (delta _root_.Spec.Routed.unrouteMessageR; (try simp only [Spec.Routed.unrouteMessageMembersR_eq]); (try rfl); done)
  | (delta _root_.Spec.Routed.unrouteMessageR _root_.Spec.Routed.unrouteMessage; (try simp only [Spec.Routed.unrouteMessageMembersR_eq]); (try rfl); done)
  | (delta _root_.Spec.Routed.unrouteMessageR _root_.Spec.Routed.unrouteMessageR._f _root_.Spec.Routed.unrouteMessage _root_.Spec.Routed.unrouteMessage._f; (try simp only [Spec.Routed.unrouteMessageMembersR_eq]); (try rfl); done)
  | (delta _root_.Spec.Routed.unrouteMessageR _root_.Spec.Routed.unrouteMessageR._unary _root_.Spec.Routed.unrouteMessage _root_.Spec.Routed.unrouteMessage._unary; (try simp only [Spec.Routed.unrouteMessageMembersR_eq]); (try rfl); done)

def unrouteR : Json → Json
  | .obj ms => .obj (unrouteMembersR ms)
  | j => j

theorem unrouteR_eq : @_root_.Spec.Routed.unrouteR = @_root_.Spec.Routed.unroute := by
  first
  | (delta _root_.Spec.Routed.unrouteR; (try simp only [Spec.Routed.unrouteMembersR_eq]); (try rfl); done)
  | (delta _root_.Spec.Routed.unrouteR _root_.Spec.Routed.unroute; (try simp only [Spec.Routed.unrouteMembersR_eq]); (try rfl); done)
  | (delta _root_.Spec.Routed.unrouteR _root_.Spec.Routed.unrouteR._f _root_.Spec.Routed.unroute _root_.Spec.Routed.unroute._f; (try simp only [Spec.Routed.unrouteMembersR_eq]); (try rfl); done)
  | (delta _root_.Spec.Routed.unrouteR _root_.Spec.Routed.unrouteR._unary _root_.Spec.Routed.unroute _root_.Spec.Routed.unroute._unary; (try simp only [Spec.Routed.unrouteMembersR_eq]); (try rfl); done)

def withRouteR (state : String) : Json → Json
  | .obj ms => .obj (addRouteR state ms)
  | _ => objOfR [("provant", objOfR [("route", .str state)])]

theorem withRouteR_eq : @_root_.Spec.Routed.withRouteR = @_root_.Spec.Routed.withRoute := by
  first
  | (delta _root_.Spec.Routed.withRouteR; (try simp only [Spec.Json.objOfR_eq, Spec.Routed.addRouteR_eq]); (try rfl); done)
  | (delta _root_.Spec.Routed.withRouteR _root_.Spec.Routed.withRoute; (try simp only [Spec.Json.objOfR_eq, Spec.Routed.addRouteR_eq]); (try rfl); done)
  | (delta _root_.Spec.Routed.withRouteR _root_.Spec.Routed.withRouteR._f _root_.Spec.Routed.withRoute _root_.Spec.Routed.withRoute._f; (try simp only [Spec.Json.objOfR_eq, Spec.Routed.addRouteR_eq]); (try rfl); done)
  | (delta _root_.Spec.Routed.withRouteR _root_.Spec.Routed.withRouteR._unary _root_.Spec.Routed.withRoute _root_.Spec.Routed.withRoute._unary; (try simp only [Spec.Json.objOfR_eq, Spec.Routed.addRouteR_eq]); (try rfl); done)

def wholeR (model : String) (st : ReplyMeta) (state : String) (lp : Option Json) (r : Reply) : HttpReply :=
  let (m, fr, u) := Client.ofReplyR r
  ⟨200, Client.json, objOfR (Client.head model st "chat.completion"
    ++ [("choices", arrOfR [objOfR ([("index", nat 0), ("message", withRouteR state m)] ++ Client.logprobsMember lp
          ++ [("finish_reason", .str fr)])]),
        ("usage", Client.usageJsonR u)])⟩

theorem wholeR_eq : @_root_.Spec.Routed.wholeR = @_root_.Spec.Routed.whole := by
  first
  | (delta _root_.Spec.Routed.wholeR; (try simp only [Spec.Client.ofReplyR_eq, Spec.Client.usageJsonR_eq, Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq, Spec.Routed.withRouteR_eq]); (try rfl); done)
  | (delta _root_.Spec.Routed.wholeR _root_.Spec.Routed.whole; (try simp only [Spec.Client.ofReplyR_eq, Spec.Client.usageJsonR_eq, Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq, Spec.Routed.withRouteR_eq]); (try rfl); done)
  | (delta _root_.Spec.Routed.wholeR _root_.Spec.Routed.wholeR._f _root_.Spec.Routed.whole _root_.Spec.Routed.whole._f; (try simp only [Spec.Client.ofReplyR_eq, Spec.Client.usageJsonR_eq, Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq, Spec.Routed.withRouteR_eq]); (try rfl); done)
  | (delta _root_.Spec.Routed.wholeR _root_.Spec.Routed.wholeR._unary _root_.Spec.Routed.whole _root_.Spec.Routed.whole._unary; (try simp only [Spec.Client.ofReplyR_eq, Spec.Client.usageJsonR_eq, Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq, Spec.Routed.withRouteR_eq]); (try rfl); done)

def streamTextR (model : String) (st : ReplyMeta) (usage : Bool) (state : String) (lp : Option Json) (r : Reply) : String :=
  let (m, fr, u) := Client.ofReplyR r
  let chunk := fun (rest : List (String × Json)) => Client.eventR (objOfR (Client.head model st "chat.completion.chunk" ++ rest))
  chunk [("choices", arrOfR [objOfR ([("index", nat 0), ("delta", Client.deltaR (withRouteR state m))] ++ Client.logprobsMember lp
    ++ [("finish_reason", .null)])])]
    ++ chunk [("choices", arrOfR [objOfR [("index", nat 0), ("delta", objOfR []), ("finish_reason", .str fr)]])]
    ++ (if usage then chunk [("choices", arrOfR []), ("usage", Client.usageJsonR u)] else "")
    ++ "data: [DONE]\n\n"

theorem streamTextR_eq : @_root_.Spec.Routed.streamTextR = @_root_.Spec.Routed.streamText := by
  first
  | (delta _root_.Spec.Routed.streamTextR; (try simp only [Spec.Client.deltaR_eq, Spec.Client.eventR_eq, Spec.Client.ofReplyR_eq, Spec.Client.usageJsonR_eq, Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq, Spec.Routed.withRouteR_eq]); (try rfl); done)
  | (delta _root_.Spec.Routed.streamTextR _root_.Spec.Routed.streamText; (try simp only [Spec.Client.deltaR_eq, Spec.Client.eventR_eq, Spec.Client.ofReplyR_eq, Spec.Client.usageJsonR_eq, Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq, Spec.Routed.withRouteR_eq]); (try rfl); done)
  | (delta _root_.Spec.Routed.streamTextR _root_.Spec.Routed.streamTextR._f _root_.Spec.Routed.streamText _root_.Spec.Routed.streamText._f; (try simp only [Spec.Client.deltaR_eq, Spec.Client.eventR_eq, Spec.Client.ofReplyR_eq, Spec.Client.usageJsonR_eq, Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq, Spec.Routed.withRouteR_eq]); (try rfl); done)
  | (delta _root_.Spec.Routed.streamTextR _root_.Spec.Routed.streamTextR._unary _root_.Spec.Routed.streamText _root_.Spec.Routed.streamText._unary; (try simp only [Spec.Client.deltaR_eq, Spec.Client.eventR_eq, Spec.Client.ofReplyR_eq, Spec.Client.usageJsonR_eq, Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq, Spec.Routed.withRouteR_eq]); (try rfl); done)

end Spec.Routed
