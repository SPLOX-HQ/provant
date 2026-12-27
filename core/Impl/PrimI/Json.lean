import Impl.Core
/-
Impl.PrimI.Json: `Impl.Json.compactB` (the printer by recursion) replaced by `compactL`, the printer
loop of Impl.Json.

Contract: `compactBR_eq : @compactBR = @compactB`.
-/
namespace Impl.Json

def compactBR (j : Spec.Json) : String := compactL j

theorem compactBR_eq : @compactBR = @compactB := by
  funext j; rw [compactBR, compactL_eq, compactB_eq]

end Impl.Json
