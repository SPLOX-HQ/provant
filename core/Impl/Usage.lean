import Spec
import Impl.Router
/-
Impl.Usage: the neutral usage record of what a deployment answered, and its cost with tiers.
The config is checked by `checkFast` (hash-indexed, equal to `Config.check`).

Contract: `usage_eq`: for every config, deployment and answer, what `Spec.usageObs` shows of the
config in the basis.
-/
namespace Impl

def usageObsF (c : Spec.Config) (d : String) (r : Spec.NativeResponse) : Spec.Obs :=
  match checkFast c with
  | some e => .invalidConfig e
  | none =>
    match c.info d with
    | none => .usageError (.unknownDeployment d)
    | some (_, p, m) =>
      match Spec.Usage.ofResponse p.module r with
      | .error e => .usageError e
      | .ok u => let (cost, t) := m.price.cost u; .usage u cost t

theorem usageObsF_eq (c : Spec.Config) (d : String) (r : Spec.NativeResponse) :
    usageObsF c d r = Spec.usageObs c d r := by
  unfold usageObsF Spec.usageObs
  rw [checkFast_eq]
  cases c.check <;> rfl

def usage (c : Spec.Config) (d : String) (r : Spec.NativeResponse) : Spec.Obs :=
  usageObsF c.basis d r

theorem usage_eq (c : Spec.Config) (d : String) (r : Spec.NativeResponse) :
    usage c d r = Spec.usageObs c.basis d r := usageObsF_eq c.basis d r

end Impl
