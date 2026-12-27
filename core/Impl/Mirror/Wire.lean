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
Impl.Mirror.Wire: the definitions of Spec.Wire that reach a recursion whose depth grows with the
input, written again on loops. Each `f` is here as `fR`, which calls the R versions (the loops
themselves are in Impl/Prim and Impl/PrimI), and `fR_eq : @fR = @f` proves the two equal. Maintained
by hand: a change of `f` needs the same change here, and the proof fails until it is made.
-/

namespace Spec

open Json

def itemTextR : ResultItem → Option String
  | .text s => some s
  | .json v => some v.compactR
  | .image _ => none

theorem itemTextR_eq : @_root_.Spec.itemTextR = @_root_.Spec.itemText := by
  first
  | (delta _root_.Spec.itemTextR; (try simp only [Spec.Json.compactR_eq]); (try rfl); done)
  | (delta _root_.Spec.itemTextR _root_.Spec.itemText; (try simp only [Spec.Json.compactR_eq]); (try rfl); done)
  | (delta _root_.Spec.itemTextR _root_.Spec.itemTextR._f _root_.Spec.itemText _root_.Spec.itemText._f; (try simp only [Spec.Json.compactR_eq]); (try rfl); done)
  | (delta _root_.Spec.itemTextR _root_.Spec.itemTextR._unary _root_.Spec.itemText _root_.Spec.itemText._unary; (try simp only [Spec.Json.compactR_eq]); (try rfl); done)

def callTextR (name : String) (args : Json.Members) : String :=
  "<tool_call name=" ++ (Json.str name).compactR ++ ">" ++ (Json.obj args).compactR ++ "</tool_call>"

theorem callTextR_eq : @_root_.Spec.callTextR = @_root_.Spec.callText := by
  first
  | (delta _root_.Spec.callTextR; (try simp only [Spec.Json.compactR_eq]); (try rfl); done)
  | (delta _root_.Spec.callTextR _root_.Spec.callText; (try simp only [Spec.Json.compactR_eq]); (try rfl); done)
  | (delta _root_.Spec.callTextR _root_.Spec.callTextR._f _root_.Spec.callText _root_.Spec.callText._f; (try simp only [Spec.Json.compactR_eq]); (try rfl); done)
  | (delta _root_.Spec.callTextR _root_.Spec.callTextR._unary _root_.Spec.callText _root_.Spec.callText._unary; (try simp only [Spec.Json.compactR_eq]); (try rfl); done)

def resultTextR (items : List ResultItem) : String :=
  "<tool_result>" ++ "\n".intercalate (items.filterMap itemTextR) ++ "</tool_result>"

theorem resultTextR_eq : @_root_.Spec.resultTextR = @_root_.Spec.resultText := by
  first
  | (delta _root_.Spec.resultTextR; (try simp only [Spec.itemTextR_eq]); (try rfl); done)
  | (delta _root_.Spec.resultTextR _root_.Spec.resultText; (try simp only [Spec.itemTextR_eq]); (try rfl); done)
  | (delta _root_.Spec.resultTextR _root_.Spec.resultTextR._f _root_.Spec.resultText _root_.Spec.resultText._f; (try simp only [Spec.itemTextR_eq]); (try rfl); done)
  | (delta _root_.Spec.resultTextR _root_.Spec.resultTextR._unary _root_.Spec.resultText _root_.Spec.resultText._unary; (try simp only [Spec.itemTextR_eq]); (try rfl); done)

def preparePartR (p : Profile) (u : Option String) (c : Conversation) (k : Nat) (t : Turn) (x : Part) :
    Option Part :=
  match ownedR p u c k x with
  | some _ => some x
  | none =>
    match x.common with
    | .reasoning s => foreignPart p s x.cacheBreakpoint
    | .artifact => none
    | .toolCall id n a =>
      if t.role == .assistant && t.answers id then some ⟨.text (callTextR n a), none, x.cacheBreakpoint⟩
      else some { x with sealed := none }
    | .toolResult _ items _ =>
      if t.role == .assistant then some ⟨.text (resultTextR items), none, x.cacheBreakpoint⟩
      else some { x with sealed := none }
    | _ => some { x with sealed := none }

theorem preparePartR_eq : @_root_.Spec.preparePartR = @_root_.Spec.preparePart := by
  first
  | (delta _root_.Spec.preparePartR; (try simp only [Spec.callTextR_eq, Spec.ownedR_eq, Spec.resultTextR_eq]); (try rfl); done)
  | (delta _root_.Spec.preparePartR _root_.Spec.preparePart; (try simp only [Spec.callTextR_eq, Spec.ownedR_eq, Spec.resultTextR_eq]); (try rfl); done)
  | (delta _root_.Spec.preparePartR _root_.Spec.preparePartR._f _root_.Spec.preparePart _root_.Spec.preparePart._f; (try simp only [Spec.callTextR_eq, Spec.ownedR_eq, Spec.resultTextR_eq]); (try rfl); done)
  | (delta _root_.Spec.preparePartR _root_.Spec.preparePartR._unary _root_.Spec.preparePart _root_.Spec.preparePart._unary; (try simp only [Spec.callTextR_eq, Spec.ownedR_eq, Spec.resultTextR_eq]); (try rfl); done)

def sseJsonR : StreamInput → Except Fail (List Json)
  | .text chunks => (sseDataR (charsR (String.join chunks))).mapM fun d =>
      if d = "[DONE]".toList then .ok (.str "[DONE]")
      else match readCharsR d with
        | some j => .ok j
        | none => .error (.malformed "stream event that is not JSON")
  | .events _ => .error (.malformed "AWS event-stream where a text stream was expected")

theorem sseJsonR_eq : @_root_.Spec.sseJsonR = @_root_.Spec.sseJson := by
  first
  | (delta _root_.Spec.sseJsonR; (try simp only [Spec.charsR_eq, Spec.readCharsR_eq, Spec.sseDataR_eq]); (try rfl); done)
  | (delta _root_.Spec.sseJsonR _root_.Spec.sseJson; (try simp only [Spec.charsR_eq, Spec.readCharsR_eq, Spec.sseDataR_eq]); (try rfl); done)
  | (delta _root_.Spec.sseJsonR _root_.Spec.sseJsonR._f _root_.Spec.sseJson _root_.Spec.sseJson._f; (try simp only [Spec.charsR_eq, Spec.readCharsR_eq, Spec.sseDataR_eq]); (try rfl); done)
  | (delta _root_.Spec.sseJsonR _root_.Spec.sseJsonR._unary _root_.Spec.sseJson _root_.Spec.sseJson._unary; (try simp only [Spec.charsR_eq, Spec.readCharsR_eq, Spec.sseDataR_eq]); (try rfl); done)

def Fail.errorR (p : Profile) : Fail → NeutralError
  | .malformed rule => Spec.malformed p rule
  | .interrupted => Spec.interrupted p
  | .native cls e => providerErrorR p cls e

theorem Fail.errorR_eq : @_root_.Spec.Fail.errorR = @_root_.Spec.Fail.error := by
  first
  | (delta _root_.Spec.Fail.errorR; (try simp only [Spec.providerErrorR_eq]); (try rfl); done)
  | (delta _root_.Spec.Fail.errorR _root_.Spec.Fail.error; (try simp only [Spec.providerErrorR_eq]); (try rfl); done)
  | (delta _root_.Spec.Fail.errorR _root_.Spec.Fail.errorR._f _root_.Spec.Fail.error _root_.Spec.Fail.error._f; (try simp only [Spec.providerErrorR_eq]); (try rfl); done)
  | (delta _root_.Spec.Fail.errorR _root_.Spec.Fail.errorR._unary _root_.Spec.Fail.error _root_.Spec.Fail.error._unary; (try simp only [Spec.providerErrorR_eq]); (try rfl); done)

def setMemberR (k : String) (v : Json) : Json → Json
  | .obj ms =>
    if (ms.get? k).isSome then .obj (Json.Members.ofListR (ms.toListR.map fun (k', w) => (k', if k' = k then v else w)))
    else .obj (Json.Members.ofListR (ms.toListR ++ [(k, v)]))
  | j => j

theorem setMemberR_eq : @_root_.Spec.setMemberR = @_root_.Spec.setMember := by
  first
  | (delta _root_.Spec.setMemberR; (try simp only [Spec.Json.Members.ofListR_eq, Spec.Json.Members.toListR_eq]); (try rfl); done)
  | (delta _root_.Spec.setMemberR _root_.Spec.setMember; (try simp only [Spec.Json.Members.ofListR_eq, Spec.Json.Members.toListR_eq]); (try rfl); done)
  | (delta _root_.Spec.setMemberR _root_.Spec.setMemberR._f _root_.Spec.setMember _root_.Spec.setMember._f; (try simp only [Spec.Json.Members.ofListR_eq, Spec.Json.Members.toListR_eq]); (try rfl); done)
  | (delta _root_.Spec.setMemberR _root_.Spec.setMemberR._unary _root_.Spec.setMember _root_.Spec.setMember._unary; (try simp only [Spec.Json.Members.ofListR_eq, Spec.Json.Members.toListR_eq]); (try rfl); done)

end Spec
