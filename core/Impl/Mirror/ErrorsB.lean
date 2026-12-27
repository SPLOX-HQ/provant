import Spec
import Impl.Prim.Types
import Impl.Prim.Json
import Impl.Mirror.JsonB
import Impl.Prim.Sha256
import Impl.Mirror.Sha256B
import Impl.Prim.Seal
import Impl.Mirror.SealB
import Impl.Prim.Errors
import Impl.Mirror.Errors

/-
Impl.Mirror.ErrorsB: the definitions of Spec.Errors that reach a recursion whose depth grows with
the input, written again on loops. Each `f` is here as `fR`, which calls the R versions (the loops
themselves are in Impl/Prim and Impl/PrimI), and `fR_eq : @fR = @f` proves the two equal. Maintained
by hand: a change of `f` needs the same change here, and the proof fails until it is made.
-/

namespace Spec

open Json

def durationSecondsR (s : String) : Option Nat :=
  (durationNsR s.length s.toList).map fun ns => (ns + 999999999) / 1000000000

theorem durationSecondsR_eq : @_root_.Spec.durationSecondsR = @_root_.Spec.durationSeconds := by
  first
  | (delta _root_.Spec.durationSecondsR; (try simp only [Spec.durationNsR_eq]); (try rfl); done)
  | (delta _root_.Spec.durationSecondsR _root_.Spec.durationSeconds; (try simp only [Spec.durationNsR_eq]); (try rfl); done)
  | (delta _root_.Spec.durationSecondsR _root_.Spec.durationSecondsR._f _root_.Spec.durationSeconds _root_.Spec.durationSeconds._f; (try simp only [Spec.durationNsR_eq]); (try rfl); done)
  | (delta _root_.Spec.durationSecondsR _root_.Spec.durationSecondsR._unary _root_.Spec.durationSeconds _root_.Spec.durationSeconds._unary; (try simp only [Spec.durationNsR_eq]); (try rfl); done)

def retryInfoR (body : Json) : Option Nat :=
  ((body.path ["error", "details"]).bind items?R).bind fun ds =>
    ds.findSome? fun d => (d.getStr "retryDelay").bind durationSecondsR

theorem retryInfoR_eq : @_root_.Spec.retryInfoR = @_root_.Spec.retryInfo := by
  first
  | (delta _root_.Spec.retryInfoR; (try simp only [Spec.Json.items?R_eq, Spec.durationSecondsR_eq]); (try rfl); done)
  | (delta _root_.Spec.retryInfoR _root_.Spec.retryInfo; (try simp only [Spec.Json.items?R_eq, Spec.durationSecondsR_eq]); (try rfl); done)
  | (delta _root_.Spec.retryInfoR _root_.Spec.retryInfoR._f _root_.Spec.retryInfo _root_.Spec.retryInfo._f; (try simp only [Spec.Json.items?R_eq, Spec.durationSecondsR_eq]); (try rfl); done)
  | (delta _root_.Spec.retryInfoR _root_.Spec.retryInfoR._unary _root_.Spec.retryInfo _root_.Spec.retryInfo._unary; (try simp only [Spec.Json.items?R_eq, Spec.durationSecondsR_eq]); (try rfl); done)

def retryAfterOfR (e : NativeError) : Option RetryAfter :=
  match header e.headers "retry-after" with
  | some v => if digitsOnly v.toList then some (.seconds (Read.digitsVal v.toList)) else some (.date v)
  | none =>
    match retryInfoR e.body with
    | some n => some (.seconds n)
    | none =>
      match ((header e.headers "x-ratelimit-reset-requests").bind durationSecondsR),
            ((header e.headers "x-ratelimit-reset-tokens").bind durationSecondsR) with
      | some a, some b => some (.seconds (max a b))
      | some a, none => some (.seconds a)
      | none, some b => some (.seconds b)
      | none, none => none

theorem retryAfterOfR_eq : @_root_.Spec.retryAfterOfR = @_root_.Spec.retryAfterOf := by
  first
  | (delta _root_.Spec.retryAfterOfR; (try simp only [Spec.durationSecondsR_eq, Spec.retryInfoR_eq]); (try rfl); done)
  | (delta _root_.Spec.retryAfterOfR _root_.Spec.retryAfterOf; (try simp only [Spec.durationSecondsR_eq, Spec.retryInfoR_eq]); (try rfl); done)
  | (delta _root_.Spec.retryAfterOfR _root_.Spec.retryAfterOfR._f _root_.Spec.retryAfterOf _root_.Spec.retryAfterOf._f; (try simp only [Spec.durationSecondsR_eq, Spec.retryInfoR_eq]); (try rfl); done)
  | (delta _root_.Spec.retryAfterOfR _root_.Spec.retryAfterOfR._unary _root_.Spec.retryAfterOf _root_.Spec.retryAfterOf._unary; (try simp only [Spec.durationSecondsR_eq, Spec.retryInfoR_eq]); (try rfl); done)

def providerErrorR (p : Profile) (cls : ErrorClass) (e : NativeError) : NeutralError :=
  let status := if standardStatuses.contains e.status then e.status else cls.status
  let d := detailOfR e
  { cls, status, message := if p.hideProvider then cls.text else d.message,
    origin := .provider (if p.hideProvider then ⟨status, none, none, cls.text⟩ else d),
    retryable := cls.retryable, retryAfter := retryAfterOfR e, param := none, size := none }

theorem providerErrorR_eq : @_root_.Spec.providerErrorR = @_root_.Spec.providerError := by
  first
  | (delta _root_.Spec.providerErrorR; (try simp only [Spec.detailOfR_eq, Spec.retryAfterOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.providerErrorR _root_.Spec.providerError; (try simp only [Spec.detailOfR_eq, Spec.retryAfterOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.providerErrorR _root_.Spec.providerErrorR._f _root_.Spec.providerError _root_.Spec.providerError._f; (try simp only [Spec.detailOfR_eq, Spec.retryAfterOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.providerErrorR _root_.Spec.providerErrorR._unary _root_.Spec.providerError _root_.Spec.providerError._unary; (try simp only [Spec.detailOfR_eq, Spec.retryAfterOfR_eq]); (try rfl); done)

end Spec
