import Impl
import Impl.Edge.Answer
/-
Impl.Edge.Session: the public edge over the core itself (`Impl.run`): its stream session, and its
translation of a whole answer.
-/
namespace Impl.Edge
open Spec Spec.Edge

def errorMembers (e : NeutralError) : Members := ((members (Client.errorJson e)).bind (within "error")).getD []

/-- What a step of the core's session answered. A step answers nothing else; the state is not kept
here, so that the core changes it in place. -/
def fed : Obs → StreamState × Fed
  | .streamed st ps e => (st, { pieces := ps, error := e.map errorMembers, forwarded := st.forwarded })
  | _ => ({ Spec.Stream.start .mistral with phase := .failed }, {})

/-- The protocols with a last event: `[DONE]`, `message_stop`, `response.completed` and its kin. In the
others the counts may follow the event that ends the text. -/
def lastWord : Spec.Module → Bool
  | .chat _ _ | .mistral | .anthropic _ | .responses _ => true
  | _ => false

/-- The core's stream session. -/
def session : Session StreamState where
  feed st b := fed (Impl.run (.streamFeed st b))
  finish st clean := fed (Impl.run (.streamFinish st (if clean then .clean else .cut)))
  whole st := st.finished && lastWord st.setup.profile.module

def replyOf : Obs → Reply
  | .client r => (r.status, r.body)
  | _ => (500, .null)

/-- The core's reading of a provider's whole answer to `request`. -/
def translate (h : Handle) (p : Profile) (request : Json) (stamp : ReplyMeta) (state : String) (responses : Bool) :
    Translate where
  chat answer := replyOf (Impl.run (.replyRoutedH h p request stamp (.body answer) state))
  responses := if responses then some fun r => replyOf (Impl.run (.responsesReply ⟨r.1, [], r.2⟩)) else none

end Impl.Edge
