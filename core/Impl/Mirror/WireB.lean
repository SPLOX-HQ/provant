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
import Impl.Prim.Wire
import Impl.Mirror.Wire

/-
Impl.Mirror.WireB: the definitions of Spec.Wire that reach a recursion whose depth grows with the
input, written again on loops. Each `f` is here as `fR`, which calls the R versions (the loops
themselves are in Impl/Prim and Impl/PrimI), and `fR_eq : @fR = @f` proves the two equal. Maintained
by hand: a change of `f` needs the same change here, and the proof fails until it is made.
-/

namespace Spec

open Json

def blankR (s : String) : Bool := s.all Char.isWhitespace

theorem blankR_eq : @_root_.Spec.blankR = @_root_.Spec.blank := by
  funext s; rw [blankR, blank, chars_eq, String.all_bool_eq]

def idMapR (c : Conversation) (idOk : String → Bool) : List (String × String) :=
  assignIdsR idOk [] 0 (allIds c)

theorem idMapR_eq : @_root_.Spec.idMapR = @_root_.Spec.idMap := by
  first
  | (delta _root_.Spec.idMapR; (try simp only [Spec.assignIdsR_eq]); (try rfl); done)
  | (delta _root_.Spec.idMapR _root_.Spec.idMap; (try simp only [Spec.assignIdsR_eq]); (try rfl); done)
  | (delta _root_.Spec.idMapR _root_.Spec.idMapR._f _root_.Spec.idMap _root_.Spec.idMap._f; (try simp only [Spec.assignIdsR_eq]); (try rfl); done)
  | (delta _root_.Spec.idMapR _root_.Spec.idMapR._unary _root_.Spec.idMap _root_.Spec.idMap._unary; (try simp only [Spec.assignIdsR_eq]); (try rfl); done)

def prepareR (p : Profile) (u : Option String) (c : Conversation) (ids : String → String) :
    List (Nat × Turn) :=
  (indexedR c.turns).filterMap fun (k, t) =>
    let ps := t.parts.filterMap fun x => (preparePartR p u c k t x).map (renamePart ids)
    if ps.isEmpty then none else some (k, { t with parts := ps })

theorem prepareR_eq : @_root_.Spec.prepareR = @_root_.Spec.prepare := by
  first
  | (delta _root_.Spec.prepareR; (try simp only [Spec.indexedR_eq, Spec.preparePartR_eq]); (try rfl); done)
  | (delta _root_.Spec.prepareR _root_.Spec.prepare; (try simp only [Spec.indexedR_eq, Spec.preparePartR_eq]); (try rfl); done)
  | (delta _root_.Spec.prepareR _root_.Spec.prepareR._f _root_.Spec.prepare _root_.Spec.prepare._f; (try simp only [Spec.indexedR_eq, Spec.preparePartR_eq]); (try rfl); done)
  | (delta _root_.Spec.prepareR _root_.Spec.prepareR._unary _root_.Spec.prepare _root_.Spec.prepare._unary; (try simp only [Spec.indexedR_eq, Spec.preparePartR_eq]); (try rfl); done)

end Spec
