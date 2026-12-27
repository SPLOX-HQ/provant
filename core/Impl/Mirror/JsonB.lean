import Spec
import Impl.Prim.Types
import Impl.Prim.Json

/-
Impl.Mirror.JsonB: the definitions of Spec.Json that reach a recursion whose depth grows with the
input, written again on loops. Each `f` is here as `fR`, which calls the R versions (the loops
themselves are in Impl/Prim and Impl/PrimI), and `fR_eq : @fR = @f` proves the two equal. Maintained
by hand: a change of `f` needs the same change here, and the proof fails until it is made.
-/

namespace Spec

namespace Utf8

end Utf8

namespace Json

def arrOfR (l : List Json) : Json := .arr (Items.ofListR l)

theorem arrOfR_eq : @_root_.Spec.Json.arrOfR = @_root_.Spec.Json.arrOf := by
  first
  | (delta _root_.Spec.Json.arrOfR; (try simp only [Spec.Json.Items.ofListR_eq]); (try rfl); done)
  | (delta _root_.Spec.Json.arrOfR _root_.Spec.Json.arrOf; (try simp only [Spec.Json.Items.ofListR_eq]); (try rfl); done)
  | (delta _root_.Spec.Json.arrOfR _root_.Spec.Json.arrOfR._f _root_.Spec.Json.arrOf _root_.Spec.Json.arrOf._f; (try simp only [Spec.Json.Items.ofListR_eq]); (try rfl); done)
  | (delta _root_.Spec.Json.arrOfR _root_.Spec.Json.arrOfR._unary _root_.Spec.Json.arrOf _root_.Spec.Json.arrOf._unary; (try simp only [Spec.Json.Items.ofListR_eq]); (try rfl); done)

def objOfR (l : List (String × Json)) : Json := .obj (Members.ofListR l)

theorem objOfR_eq : @_root_.Spec.Json.objOfR = @_root_.Spec.Json.objOf := by
  first
  | (delta _root_.Spec.Json.objOfR; (try simp only [Spec.Json.Members.ofListR_eq]); (try rfl); done)
  | (delta _root_.Spec.Json.objOfR _root_.Spec.Json.objOf; (try simp only [Spec.Json.Members.ofListR_eq]); (try rfl); done)
  | (delta _root_.Spec.Json.objOfR _root_.Spec.Json.objOfR._f _root_.Spec.Json.objOf _root_.Spec.Json.objOf._f; (try simp only [Spec.Json.Members.ofListR_eq]); (try rfl); done)
  | (delta _root_.Spec.Json.objOfR _root_.Spec.Json.objOfR._unary _root_.Spec.Json.objOf _root_.Spec.Json.objOf._unary; (try simp only [Spec.Json.Members.ofListR_eq]); (try rfl); done)

def items?R : Json → Option (List Json)
  | .arr is => some is.toListR
  | _ => none

theorem items?R_eq : @_root_.Spec.Json.items?R = @_root_.Spec.Json.items? := by
  first
  | (delta _root_.Spec.Json.items?R; (try simp only [Spec.Json.Items.toListR_eq]); (try rfl); done)
  | (delta _root_.Spec.Json.items?R _root_.Spec.Json.items?; (try simp only [Spec.Json.Items.toListR_eq]); (try rfl); done)
  | (delta _root_.Spec.Json.items?R _root_.Spec.Json.items?R._f _root_.Spec.Json.items? _root_.Spec.Json.items?._f; (try simp only [Spec.Json.Items.toListR_eq]); (try rfl); done)
  | (delta _root_.Spec.Json.items?R _root_.Spec.Json.items?R._unary _root_.Spec.Json.items? _root_.Spec.Json.items?._unary; (try simp only [Spec.Json.Items.toListR_eq]); (try rfl); done)

def getArrR (j : Json) (k : String) : Option (List Json) := (j.field? k).bind items?R

theorem getArrR_eq : @_root_.Spec.Json.getArrR = @_root_.Spec.Json.getArr := by
  first
  | (delta _root_.Spec.Json.getArrR; (try simp only [Spec.Json.items?R_eq]); (try rfl); done)
  | (delta _root_.Spec.Json.getArrR _root_.Spec.Json.getArr; (try simp only [Spec.Json.items?R_eq]); (try rfl); done)
  | (delta _root_.Spec.Json.getArrR _root_.Spec.Json.getArrR._f _root_.Spec.Json.getArr _root_.Spec.Json.getArr._f; (try simp only [Spec.Json.items?R_eq]); (try rfl); done)
  | (delta _root_.Spec.Json.getArrR _root_.Spec.Json.getArrR._unary _root_.Spec.Json.getArr _root_.Spec.Json.getArr._unary; (try simp only [Spec.Json.items?R_eq]); (try rfl); done)

def quoteR (s : String) : List Char := '"' :: (charsR s).flatMap escape ++ ['"']

theorem quoteR_eq : @_root_.Spec.Json.quoteR = @_root_.Spec.Json.quote := by
  first
  | (delta _root_.Spec.Json.quoteR; (try simp only [Spec.charsR_eq]); (try rfl); done)
  | (delta _root_.Spec.Json.quoteR _root_.Spec.Json.quote; (try simp only [Spec.charsR_eq]); (try rfl); done)
  | (delta _root_.Spec.Json.quoteR _root_.Spec.Json.quoteR._f _root_.Spec.Json.quote _root_.Spec.Json.quote._f; (try simp only [Spec.charsR_eq]); (try rfl); done)
  | (delta _root_.Spec.Json.quoteR _root_.Spec.Json.quoteR._unary _root_.Spec.Json.quote _root_.Spec.Json.quote._unary; (try simp only [Spec.charsR_eq]); (try rfl); done)

end Json

namespace Read

end Read

namespace Sse

end Sse

def sseDataR (text : List Char) : List (List Char) := Sse.eventsR none (Sse.linesR [] text)

theorem sseDataR_eq : @_root_.Spec.sseDataR = @_root_.Spec.sseData := by
  first
  | (delta _root_.Spec.sseDataR; (try simp only [Spec.Sse.eventsR_eq, Spec.Sse.linesR_eq]); (try rfl); done)
  | (delta _root_.Spec.sseDataR _root_.Spec.sseData; (try simp only [Spec.Sse.eventsR_eq, Spec.Sse.linesR_eq]); (try rfl); done)
  | (delta _root_.Spec.sseDataR _root_.Spec.sseDataR._f _root_.Spec.sseData _root_.Spec.sseData._f; (try simp only [Spec.Sse.eventsR_eq, Spec.Sse.linesR_eq]); (try rfl); done)
  | (delta _root_.Spec.sseDataR _root_.Spec.sseDataR._unary _root_.Spec.sseData _root_.Spec.sseData._unary; (try simp only [Spec.Sse.eventsR_eq, Spec.Sse.linesR_eq]); (try rfl); done)

def ndjsonLinesR (text : List Char) : List (List Char) := (Sse.linesR [] text).filter (· ≠ [])

theorem ndjsonLinesR_eq : @_root_.Spec.ndjsonLinesR = @_root_.Spec.ndjsonLines := by
  first
  | (delta _root_.Spec.ndjsonLinesR; (try simp only [Spec.Sse.linesR_eq]); (try rfl); done)
  | (delta _root_.Spec.ndjsonLinesR _root_.Spec.ndjsonLines; (try simp only [Spec.Sse.linesR_eq]); (try rfl); done)
  | (delta _root_.Spec.ndjsonLinesR _root_.Spec.ndjsonLinesR._f _root_.Spec.ndjsonLines _root_.Spec.ndjsonLines._f; (try simp only [Spec.Sse.linesR_eq]); (try rfl); done)
  | (delta _root_.Spec.ndjsonLinesR _root_.Spec.ndjsonLinesR._unary _root_.Spec.ndjsonLines _root_.Spec.ndjsonLines._unary; (try simp only [Spec.Sse.linesR_eq]); (try rfl); done)

namespace Base64

end Base64

def base64TextR (s : String) : Option String := do
  let vs ← (s.toList.filter (· ≠ '=')).mapM Base64.value
  String.fromUTF8? ⟨(Base64.bytesR vs).toArray⟩

theorem base64TextR_eq : @_root_.Spec.base64TextR = @_root_.Spec.base64Text := by
  first
  | (delta _root_.Spec.base64TextR; (try simp only [Spec.Base64.bytesR_eq]); (try rfl); done)
  | (delta _root_.Spec.base64TextR _root_.Spec.base64Text; (try simp only [Spec.Base64.bytesR_eq]); (try rfl); done)
  | (delta _root_.Spec.base64TextR _root_.Spec.base64TextR._f _root_.Spec.base64Text _root_.Spec.base64Text._f; (try simp only [Spec.Base64.bytesR_eq]); (try rfl); done)
  | (delta _root_.Spec.base64TextR _root_.Spec.base64TextR._unary _root_.Spec.base64Text _root_.Spec.base64Text._unary; (try simp only [Spec.Base64.bytesR_eq]); (try rfl); done)

end Spec
