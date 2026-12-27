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
import Impl.Prim.Config
import Impl.Mirror.Config

/-
Impl.Mirror.ConfigB: the definitions of Spec.Config that reach a recursion whose depth grows with
the input, written again on loops. Each `f` is here as `fR`, which calls the R versions (the loops
themselves are in Impl/Prim and Impl/PrimI), and `fR_eq : @fR = @f` proves the two equal. Maintained
by hand: a change of `f` needs the same change here, and the proof fails until it is made.
-/

namespace Spec

namespace Ratio

end Ratio

namespace Config

end Config

namespace Check

def routeR (c : Config) (r : RouteCfg) : Option ConfigError :=
  let path := "routes." ++ r.name
  first ((r.on.map fun n => if (errorClasses.map ErrorClass.name).contains n then none
      else err (path ++ ".on") (.unknownErrorClass n))
    ++ [strategy c (path ++ ".strategy") r.strategy,
        if cyclicR c r.name then err (path ++ ".strategy") (.routeCycle r.name) else none])

theorem routeR_eq : @_root_.Spec.Check.routeR = @_root_.Spec.Check.route := by
  first
  | (delta _root_.Spec.Check.routeR; (try simp only [Spec.Check.cyclicR_eq]); (try rfl); done)
  | (delta _root_.Spec.Check.routeR _root_.Spec.Check.route; (try simp only [Spec.Check.cyclicR_eq]); (try rfl); done)
  | (delta _root_.Spec.Check.routeR _root_.Spec.Check.routeR._f _root_.Spec.Check.route _root_.Spec.Check.route._f; (try simp only [Spec.Check.cyclicR_eq]); (try rfl); done)
  | (delta _root_.Spec.Check.routeR _root_.Spec.Check.routeR._unary _root_.Spec.Check.route _root_.Spec.Check.route._unary; (try simp only [Spec.Check.cyclicR_eq]); (try rfl); done)

end Check

def Config.checkR (c : Config) : Option ConfigError :=
  Check.first ([if c.version = 1 then none else Check.err "version" (.unsupportedVersion c.version),
      Check.dupR ("providers." ++ ·) (c.providers.map (·.name)),
      Check.dupR ("models." ++ ·) (c.models.map (·.name))]
    ++ c.models.map Check.modelR
    ++ (c.deployments.zipIdx).map (fun (d, i) => Check.deployment c.plain d i)
    ++ [Check.dupR ("routes." ++ ·) (c.routes.map (·.name))]
    ++ c.routes.map (Check.routeR c.plain)
    ++ [Check.dupR ("keys." ++ ·) (c.keys.map (·.name))]
    ++ c.keys.map (Check.key c.plain))

theorem Config.checkR_eq : @_root_.Spec.Config.checkR = @_root_.Spec.Config.check := by
  first
  | (delta _root_.Spec.Config.checkR; (try simp only [Spec.Check.dupR_eq, Spec.Check.modelR_eq, Spec.Check.routeR_eq]); (try rfl); done)
  | (delta _root_.Spec.Config.checkR _root_.Spec.Config.check; (try simp only [Spec.Check.dupR_eq, Spec.Check.modelR_eq, Spec.Check.routeR_eq]); (try rfl); done)
  | (delta _root_.Spec.Config.checkR _root_.Spec.Config.checkR._f _root_.Spec.Config.check _root_.Spec.Config.check._f; (try simp only [Spec.Check.dupR_eq, Spec.Check.modelR_eq, Spec.Check.routeR_eq]); (try rfl); done)
  | (delta _root_.Spec.Config.checkR _root_.Spec.Config.checkR._unary _root_.Spec.Config.check _root_.Spec.Config.check._unary; (try simp only [Spec.Check.dupR_eq, Spec.Check.modelR_eq, Spec.Check.routeR_eq]); (try rfl); done)

end Spec
