import Spec.EndpointPolicy

namespace Impl.EndpointPolicy
open Spec Spec.EndpointPolicy

def valid (p : Pin) : Bool :=
  decide (p.only ≠ [] ∧ p.only.Nodup ∧ (∀ s ∈ p.only, s ≠ "")) &&
  match p.order with
  | none => true
  | some xs => decide (xs ≠ [] ∧ xs.Nodup ∧ ∀ s ∈ xs, s ∈ p.only)

/-- The input is a generated Chat body. Traverse only the fixed set of envelope fields. -/
def remove : Json.Members → Json.Members
  | .nil => .nil
  | .cons k v rest => if k = "provider" then remove rest else .cons k v (remove rest)

def attach (pin : Option Pin) (o : Obs) : Obs :=
  match pin, o with
  | some p, .request r =>
    match r.body with
    | .obj ms => .request { r with body := .obj (.cons "provider" p.wire (remove ms)) }
    | _ => .client ⟨500, [], .obj .nil⟩
  | _, _ => o

end Impl.EndpointPolicy
