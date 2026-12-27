import Spec.Client
import Spec.Wire
/-
Chat and reply of a routed request: what the router adds to the client request is taken out
before the core reads it, and the signed route state is put into the reply's assistant message.
Nothing else differs from `chat` / `reply`. In words: docs/SPEC.md, section "Routed chat and reply".
-/
namespace Spec.Routed
open Json

/-- Members without those named `k`. -/
def dropKey (k : String) : Json.Members → Json.Members
  | .nil => .nil
  | .cons k' v t => if k' = k then dropKey k t else .cons k' v (dropKey k t)

/-- A message whose `"provant"` objects carry no `"route"`. -/
def unrouteMessageMembers : Json.Members → Json.Members
  | .nil => .nil
  | .cons k v t =>
    .cons k (if k = "provant" then (match v with | .obj sm => .obj (dropKey "route" sm) | v => v) else v)
      (unrouteMessageMembers t)

def unrouteMessage : Json → Json
  | .obj ms => .obj (unrouteMessageMembers ms)
  | m => m

def unrouteItems : Json.Items → Json.Items
  | .nil => .nil
  | .cons m t => .cons (unrouteMessage m) (unrouteItems t)

/-- The top-level members without `"provider"`, each message of `"messages"` unrouted. -/
def unrouteMembers : Json.Members → Json.Members
  | .nil => .nil
  | .cons k v t =>
    if k = "provider" then unrouteMembers t
    else .cons k (if k = "messages" then (match v with | .arr is => .arr (unrouteItems is) | v => v) else v)
      (unrouteMembers t)

/-- The client request as the core reads it: no top-level `"provider"`, no `"route"` in the
`"provant"` of any message. -/
def unroute : Json → Json
  | .obj ms => .obj (unrouteMembers ms)
  | j => j

/-- Members with `(k, v)` added at the end. -/
def push (k : String) (v : Json) : Json.Members → Json.Members
  | .nil => .cons k v .nil
  | .cons k' v' t => .cons k' v' (push k v t)

/-- The first `"provant"` object given `"route": state` as its last member; none: a `"provant"` with
only it, at the end. -/
def addRoute (state : String) : Json.Members → Json.Members
  | .nil => .cons "provant" (objOf [("route", .str state)]) .nil
  | .cons k v t =>
    match k, v with
    | "provant", .obj sm => .cons "provant" (.obj (push "route" (.str state) sm)) t
    | k, v => .cons k v (addRoute state t)

/-- The assistant message carrying the state (a message is always an object). -/
def withRoute (state : String) : Json → Json
  | .obj ms => .obj (addRoute state ms)
  | _ => objOf [("provant", objOf [("route", .str state)])]

/-- `Client.whole`, the message carrying the state. -/
def whole (model : String) (st : ReplyMeta) (state : String) (lp : Option Json) (r : Reply) : HttpReply :=
  let (m, fr, u) := Client.ofReply r
  ⟨200, Client.json, objOf (Client.head model st "chat.completion"
    ++ [("choices", arrOf [objOf ([("index", nat 0), ("message", withRoute state m)] ++ Client.logprobsMember lp
          ++ [("finish_reason", .str fr)])]),
        ("usage", Client.usageJson u)])⟩

/-- `Client.streamText`, the message carrying the state. -/
def streamText (model : String) (st : ReplyMeta) (usage : Bool) (state : String) (lp : Option Json) (r : Reply) : String :=
  let (m, fr, u) := Client.ofReply r
  let chunk := fun (rest : List (String × Json)) => Client.event (objOf (Client.head model st "chat.completion.chunk" ++ rest))
  chunk [("choices", arrOf [objOf ([("index", nat 0), ("delta", Client.delta (withRoute state m))] ++ Client.logprobsMember lp
    ++ [("finish_reason", .null)])])]
    ++ chunk [("choices", arrOf [objOf [("index", nat 0), ("delta", objOf []), ("finish_reason", .str fr)]])]
    ++ (if usage then chunk [("choices", arrOf []), ("usage", Client.usageJson u)] else "")
    ++ "data: [DONE]\n\n"

end Spec.Routed
