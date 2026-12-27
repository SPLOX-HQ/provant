import Spec
import Impl.Prim.Types
import Impl.Prim.Json
import Impl.Mirror.JsonB
import Impl.Prim.Sha256
import Impl.Mirror.Sha256B
import Impl.Prim.Seal
import Impl.Mirror.SealB
import Impl.Mirror.Errors
import Impl.Prim.Errors
import Impl.Mirror.ErrorsB

/-
Impl.Mirror.Config: the definitions of Spec.Config that reach a recursion whose depth grows with the
input, written again on loops. Each `f` is here as `fR`, which calls the R versions (the loops
themselves are in Impl/Prim and Impl/PrimI), and `fR_eq : @fR = @f` proves the two equal. Maintained
by hand: a change of `f` needs the same change here, and the proof fails until it is made.
-/

namespace Spec

namespace Ratio

end Ratio

namespace Config

end Config

namespace Check

def priceR (path : String) (p : Price) : Option ConfigError :=
  first ([ratio path p.input, ratio path p.output, ratio path p.cacheRead, ratio path p.cacheWrite,
    optRatio path p.reasoning]
    ++ (p.tiers.zipIdx).map (fun (t, i) =>
      let tp := idx (path ++ ".tiers") i
      first [ratio tp t.input, ratio tp t.output, optRatio tp t.cacheRead, optRatio tp t.cacheWrite,
        optRatio tp t.reasoning])
    ++ [if (p.tiers.zipR p.tiers.tail).all (fun (a, b) => a.aboveInputTokens < b.aboveInputTokens) then none
        else err (path ++ ".tiers") .unorderedTiers])

theorem priceR_eq : @_root_.Spec.Check.priceR = @_root_.Spec.Check.price := by
  first
  | (delta _root_.Spec.Check.priceR; (try simp only [List.zipR_eq]); (try rfl); done)
  | (delta _root_.Spec.Check.priceR _root_.Spec.Check.price; (try simp only [List.zipR_eq]); (try rfl); done)
  | (delta _root_.Spec.Check.priceR _root_.Spec.Check.priceR._f _root_.Spec.Check.price _root_.Spec.Check.price._f; (try simp only [List.zipR_eq]); (try rfl); done)
  | (delta _root_.Spec.Check.priceR _root_.Spec.Check.priceR._unary _root_.Spec.Check.price _root_.Spec.Check.price._unary; (try simp only [List.zipR_eq]); (try rfl); done)

end Check

end Spec
