import Impl.Core
import Impl.MirrorI.Core
/-
Impl: the program that Final.lean proves correct and that the binaries run.

`Impl.run0` (Impl/Core.lean) is the program in the shape of `Spec.answer`, made of the components of
Impl/*.lean. `Impl.run` is what the binaries run: `run0R`, the same program with every definition on
its path that reaches a recursion whose depth grows with the input written again on loops
(Impl/Mirror/*, Impl/MirrorI/*, on the loops of Impl/Prim/* and Impl/PrimI/*).

Contract: `run_eq : run = run0`.
-/
namespace Impl

def run (i : Spec.Input) : Spec.Obs := run0R i

theorem run_eq : run = run0 := by
  funext i; exact congrFun run0R_eq i

end Impl
