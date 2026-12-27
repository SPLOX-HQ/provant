import Spec
/-
Impl.Client: the chat.completions-compatible client codec.

Contract: `readClient_eq` (a client request read, or the client's error), `clientPath_eq` (a
rejection's path into the client request), `whole_eq`, `streamPieces_eq`, `errorReply_eq`:
each returns what the specification returns for every argument.
-/
namespace Impl

def readClient (p : Spec.Profile) (j : Spec.Json) :
    Except Spec.NeutralError (String × Spec.Conversation × Spec.Settings × List Nat) :=
  Spec.readClient p j

def clientPath (starts : List Nat) : Spec.Loc → String := Spec.clientPath starts

def whole (m : String) (st : Spec.ReplyMeta) (lp : Option Spec.Json) (r : Spec.Reply) : Spec.HttpReply :=
  Spec.Client.whole m st lp r

def errorReply (e : Spec.NeutralError) : Spec.HttpReply := Spec.Client.errorReply e

/-- The client stream: one empty piece per arrived chunk or frame, then the whole client stream
text of the decoded reply, or its error event. -/
def streamPieces (n : Nat) (m : String) (st : Spec.ReplyMeta) (usage : Bool) (lp : Option Spec.Json)
    (r : Except Spec.NeutralError Spec.Reply) : List String :=
  Spec.Client.stream n
    (match r with
     | .ok y => Spec.Client.streamText m st usage lp y
     | .error e => Spec.Client.event (Spec.Client.errorJson e))

theorem readClient_eq (p : Spec.Profile) (j : Spec.Json) : readClient p j = Spec.readClient p j :=
  rfl

theorem clientPath_eq (starts : List Nat) : clientPath starts = Spec.clientPath starts := rfl

theorem whole_eq (m : String) (st : Spec.ReplyMeta) (lp : Option Spec.Json) (r : Spec.Reply) :
    whole m st lp r = Spec.Client.whole m st lp r := rfl

theorem errorReply_eq (e : Spec.NeutralError) : errorReply e = Spec.Client.errorReply e := rfl

theorem streamPieces_eq (n : Nat) (m : String) (st : Spec.ReplyMeta) (usage : Bool) (lp : Option Spec.Json)
    (r : Except Spec.NeutralError Spec.Reply) :
    streamPieces n m st usage lp r = Spec.Client.stream n
      (match r with
       | .ok y => Spec.Client.streamText m st usage lp y
       | .error e => Spec.Client.event (Spec.Client.errorJson e)) := rfl

end Impl
