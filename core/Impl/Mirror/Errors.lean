import Spec
import Impl.Prim.Types
import Impl.Prim.Json
import Impl.Mirror.JsonB
import Impl.Prim.Sha256
import Impl.Mirror.Sha256B
import Impl.Prim.Seal
import Impl.Mirror.SealB

/-
Impl.Mirror.Errors: the definitions of Spec.Errors that reach a recursion whose depth grows with the
input, written again on loops. Each `f` is here as `fR`, which calls the R versions (the loops
themselves are in Impl/Prim and Impl/PrimI), and `fR_eq : @fR = @f` proves the two equal. Maintained
by hand: a change of `f` needs the same change here, and the proof fails until it is made.
-/

namespace Spec

open Json

def detailOfR (e : NativeError) : ProviderDetail :=
  let src := errorSource e.body
  let amzn := (header e.headers "x-amzn-ErrorType").map fun t => strOf (t.toList.takeWhile (· ≠ ':'))
  { status := e.status,
    type := (src.getStr "type").or ((src.getStr "status").or (amzn.or (e.body.getStr "__type"))),
    code := src.getStr "code",
    message := ((src.getStr "message").or ((src.getStr "Message").or (e.body.getStr "error"))).getD
      (match e.body with | .str s => s | b => b.compactR) }

theorem detailOfR_eq : @_root_.Spec.detailOfR = @_root_.Spec.detailOf := by
  first
  | (delta _root_.Spec.detailOfR; (try simp only [Spec.Json.compactR_eq]); (try rfl); done)
  | (delta _root_.Spec.detailOfR _root_.Spec.detailOf; (try simp only [Spec.Json.compactR_eq]); (try rfl); done)
  | (delta _root_.Spec.detailOfR _root_.Spec.detailOfR._f _root_.Spec.detailOf _root_.Spec.detailOf._f; (try simp only [Spec.Json.compactR_eq]); (try rfl); done)
  | (delta _root_.Spec.detailOfR _root_.Spec.detailOfR._unary _root_.Spec.detailOf _root_.Spec.detailOf._unary; (try simp only [Spec.Json.compactR_eq]); (try rfl); done)

def classifyWithR (table : List (String × ErrorClass)) (e : NativeError) : ErrorClass :=
  let d := detailOfR e
  match (d.code.bind fun k => table.lookup k).or (d.type.bind fun t => table.lookup t) with
  | some c => c
  | none => classOfStatus e.status

theorem classifyWithR_eq : @_root_.Spec.classifyWithR = @_root_.Spec.classifyWith := by
  first
  | (delta _root_.Spec.classifyWithR; (try simp only [Spec.detailOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.classifyWithR _root_.Spec.classifyWith; (try simp only [Spec.detailOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.classifyWithR _root_.Spec.classifyWithR._f _root_.Spec.classifyWith _root_.Spec.classifyWith._f; (try simp only [Spec.detailOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.classifyWithR _root_.Spec.classifyWithR._unary _root_.Spec.classifyWith _root_.Spec.classifyWith._unary; (try simp only [Spec.detailOfR_eq]); (try rfl); done)

end Spec
