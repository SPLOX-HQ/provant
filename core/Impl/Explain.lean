import Spec
import Impl.Router
/-
Impl.Explain: every path of a route, and the properties checked over them. The config is checked
by `checkFast` (hash-indexed, equal to `Config.check`).

Contract: `explain_eq`: for every config, route and properties, what `Spec.explainObs` shows of
the config in the basis.
-/
namespace Impl

def explainObsF (c : Spec.Config) (r : String) (props : List Spec.Property) : Spec.Obs :=
  match checkFast c with
  | some e => .invalidConfig e
  | none =>
    match c.route? r with
    | none => .noSuchRoute r
    | some rc =>
      let paths := Spec.explainPaths c rc
      .explained paths (props.map (Spec.checkProperty c paths))

theorem explainObsF_eq (c : Spec.Config) (r : String) (props : List Spec.Property) :
    explainObsF c r props = Spec.explainObs c r props := by
  unfold explainObsF Spec.explainObs
  rw [checkFast_eq]
  cases c.check <;> rfl

def explain (c : Spec.Config) (r : String) (props : List Spec.Property) : Spec.Obs :=
  explainObsF c.basis r props

theorem explain_eq (c : Spec.Config) (r : String) (props : List Spec.Property) :
    explain c r props = Spec.explainObs c.basis r props := explainObsF_eq c.basis r props

end Impl
