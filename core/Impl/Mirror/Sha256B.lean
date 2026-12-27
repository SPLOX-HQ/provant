import Spec
import Impl.Prim.Types
import Impl.Prim.Sha256

/-
Impl.Mirror.Sha256B: the definitions of Spec.Sha256 that reach a recursion whose depth grows with
the input, written again on loops. Each `f` is here as `fR`, which calls the R versions (the loops
themselves are in Impl/Prim and Impl/PrimI), and `fR_eq : @fR = @f` proves the two equal. Maintained
by hand: a change of `f` needs the same change here, and the proof fails until it is made.
-/

namespace Spec.Sha256

def compressR (hv : List Nat) (block : List Nat) : List Nat :=
  let w := schedule ((groupsR 4 16 block).map word) 48
  let v := (k.zipR w).foldl round hv
  (hv.zipR v).map fun (x, y) => add x y

theorem compressR_eq : @_root_.Spec.Sha256.compressR = @_root_.Spec.Sha256.compress := by
  first
  | (delta _root_.Spec.Sha256.compressR; (try simp only [List.zipR_eq, Spec.Sha256.groupsR_eq]); (try rfl); done)
  | (delta _root_.Spec.Sha256.compressR _root_.Spec.Sha256.compress; (try simp only [List.zipR_eq, Spec.Sha256.groupsR_eq]); (try rfl); done)
  | (delta _root_.Spec.Sha256.compressR _root_.Spec.Sha256.compressR._f _root_.Spec.Sha256.compress _root_.Spec.Sha256.compress._f; (try simp only [List.zipR_eq, Spec.Sha256.groupsR_eq]); (try rfl); done)
  | (delta _root_.Spec.Sha256.compressR _root_.Spec.Sha256.compressR._unary _root_.Spec.Sha256.compress _root_.Spec.Sha256.compress._unary; (try simp only [List.zipR_eq, Spec.Sha256.groupsR_eq]); (try rfl); done)

def digestR (m : List Nat) : List Nat :=
  let p := pad m
  ((groupsR 64 p.length p).foldl compressR h0).flatMap (bytesBE 4)

theorem digestR_eq : @_root_.Spec.Sha256.digestR = @_root_.Spec.Sha256.digest := by
  first
  | (delta _root_.Spec.Sha256.digestR; (try simp only [Spec.Sha256.compressR_eq, Spec.Sha256.groupsR_eq]); (try rfl); done)
  | (delta _root_.Spec.Sha256.digestR _root_.Spec.Sha256.digest; (try simp only [Spec.Sha256.compressR_eq, Spec.Sha256.groupsR_eq]); (try rfl); done)
  | (delta _root_.Spec.Sha256.digestR _root_.Spec.Sha256.digestR._f _root_.Spec.Sha256.digest _root_.Spec.Sha256.digest._f; (try simp only [Spec.Sha256.compressR_eq, Spec.Sha256.groupsR_eq]); (try rfl); done)
  | (delta _root_.Spec.Sha256.digestR _root_.Spec.Sha256.digestR._unary _root_.Spec.Sha256.digest _root_.Spec.Sha256.digest._unary; (try simp only [Spec.Sha256.compressR_eq, Spec.Sha256.groupsR_eq]); (try rfl); done)

def ofCharsR (cs : List Char) : String := hex (digestR (cs.flatMap utf8))

theorem ofCharsR_eq : @_root_.Spec.Sha256.ofCharsR = @_root_.Spec.Sha256.ofChars := by
  first
  | (delta _root_.Spec.Sha256.ofCharsR; (try simp only [Spec.Sha256.digestR_eq]); (try rfl); done)
  | (delta _root_.Spec.Sha256.ofCharsR _root_.Spec.Sha256.ofChars; (try simp only [Spec.Sha256.digestR_eq]); (try rfl); done)
  | (delta _root_.Spec.Sha256.ofCharsR _root_.Spec.Sha256.ofCharsR._f _root_.Spec.Sha256.ofChars _root_.Spec.Sha256.ofChars._f; (try simp only [Spec.Sha256.digestR_eq]); (try rfl); done)
  | (delta _root_.Spec.Sha256.ofCharsR _root_.Spec.Sha256.ofCharsR._unary _root_.Spec.Sha256.ofChars _root_.Spec.Sha256.ofChars._unary; (try simp only [Spec.Sha256.digestR_eq]); (try rfl); done)

end Spec.Sha256
