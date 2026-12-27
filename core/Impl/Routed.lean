import Spec
/-
Impl.Routed: chat and reply of a routed request.

Contract: `unroute_eq` (the request without the router's members), `routedWhole_eq`,
`routedStream_eq` (the client reply and stream carrying the signed route state): each returns what
the specification returns for every argument.
-/
namespace Impl

def unroute (j : Spec.Json) : Spec.Json := Spec.Routed.unroute j

def routedWhole (m : String) (st : Spec.ReplyMeta) (state : String) (lp : Option Spec.Json) (r : Spec.Reply) :
    Spec.HttpReply :=
  Spec.Routed.whole m st state lp r

/-- The client stream of a routed reply: one empty piece per arrived chunk or frame, then the
whole client stream text carrying the state, or the error event. -/
def routedStream (n : Nat) (m : String) (st : Spec.ReplyMeta) (usage : Bool) (state : String)
    (lp : Option Spec.Json) (r : Except Spec.NeutralError Spec.Reply) : List String :=
  Spec.Client.stream n
    (match r with
     | .ok y => Spec.Routed.streamText m st usage state lp y
     | .error e => Spec.Client.event (Spec.Client.errorJson e))

theorem unroute_eq (j : Spec.Json) : unroute j = Spec.Routed.unroute j := rfl

theorem routedWhole_eq (m : String) (st : Spec.ReplyMeta) (state : String) (lp : Option Spec.Json)
    (r : Spec.Reply) : routedWhole m st state lp r = Spec.Routed.whole m st state lp r := rfl

theorem routedStream_eq (n : Nat) (m : String) (st : Spec.ReplyMeta) (usage : Bool) (state : String)
    (lp : Option Spec.Json) (r : Except Spec.NeutralError Spec.Reply) :
    routedStream n m st usage state lp r = Spec.Client.stream n
      (match r with
       | .ok y => Spec.Routed.streamText m st usage state lp y
       | .error e => Spec.Client.event (Spec.Client.errorJson e)) := rfl

end Impl
