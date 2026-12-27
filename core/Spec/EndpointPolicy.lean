import Spec.Json

/- A restriction on the operator of a routed Chat deployment, never an input from the client. -/
namespace Spec.EndpointPolicy
open Spec

structure Pin where
  only : List String
  order : Option (List String)
  fallback : Bool

/-- The order may be partial, but may not introduce an endpoint. -/
def Valid (p : Pin) : Prop :=
  p.only ≠ [] ∧ p.only.Nodup ∧ (∀ s ∈ p.only, s ≠ "") ∧
  ∀ xs, p.order = some xs → xs ≠ [] ∧ xs.Nodup ∧ ∀ s ∈ xs, s ∈ p.only

def Pin.wire (p : Pin) : Json := Json.objOf <|
  [("only", Json.arrOf (p.only.map Json.str)), ("allow_fallbacks", Json.bool p.fallback)] ++
  p.order.toList.map (fun xs => ("order", Json.arrOf (xs.map Json.str)))

/-- Exact new top-level members. The path, headers and non-policy fields, including
all nested values, remain unchanged. No duplicate policy can survive. -/
def Pinned (p : Pin) (r out : NativeRequest) : Prop :=
  out.path = r.path ∧ out.headers = r.headers ∧ ∃ before after : Json.Members,
  r.body = .obj before ∧ out.body = .obj (.cons "provider" p.wire after) ∧
  after.toList = before.toList.filter (·.1 != "provider") ∧ after.get? "provider" = none

end Spec.EndpointPolicy
