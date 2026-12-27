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
import Impl.Mirror.Wire
import Impl.Prim.Wire
import Impl.Mirror.WireB
import Impl.Prim.Gemini
import Impl.Mirror.Gemini

/-
Impl.Mirror.GeminiB: the definitions of Spec.Gemini that reach a recursion whose depth grows with
the input, written again on loops. Each `f` is here as `fR`, which calls the R versions (the loops
themselves are in Impl/Prim and Impl/PrimI), and `fR_eq : @fR = @f` proves the two equal. Maintained
by hand: a change of `f` needs the same change here, and the proof fails until it is made.
-/

namespace Spec.Gemini

open Json

def encodeR (x : Ctx) : Except Reject NativeRequest := do
  let system ← (indexedR x.system).mapM fun (j, y) =>
    match y.common with
    | .text t => pure t
    | _ => unsupported "a top system prompt that is not text" (some (.system j))
  let contents ← Spec.Gemini.project (fun n => x.turns.lookup n)
    (fun k ps => partsR x k false (indexedR ps)) x.turns
  if x.s.asks "response_format" && (jsonFormat x.s).isNone then refuse "response_format"
  let strict ← globalStrict x.tools true
  let r : Request := ⟨system, x.s.effort != .none, x.tools, contents.filter (!·.parts.isEmpty),
    x.s.toolChoice, strict.getD x.s.strictTools, x.s.maxOutputTokens, x.s.textOnly, x.level, x.s⟩
  if Valid r then
    pure ⟨"/models/" ++ x.p.model ++ (if x.s.stream then ":streamGenerateContent?alt=sse" else ":generateContent"),
          [], r.jsonR⟩
  else invalid "the generateContent request rules (no content, a part its role does not allow, or an unsigned functionCall in the current turn)" none

theorem encodeR_eq : @_root_.Spec.Gemini.encodeR = @_root_.Spec.Gemini.encode := by
  first
  | (delta _root_.Spec.Gemini.encodeR; (try simp only [Spec.Gemini.Request.jsonR_eq, Spec.Gemini.partsR_eq, Spec.indexedR_eq]); (try rfl); done)
  | (delta _root_.Spec.Gemini.encodeR _root_.Spec.Gemini.encode; (try simp only [Spec.Gemini.Request.jsonR_eq, Spec.Gemini.partsR_eq, Spec.indexedR_eq]); (try rfl); done)
  | (delta _root_.Spec.Gemini.encodeR _root_.Spec.Gemini.encodeR._f _root_.Spec.Gemini.encode _root_.Spec.Gemini.encode._f; (try simp only [Spec.Gemini.Request.jsonR_eq, Spec.Gemini.partsR_eq, Spec.indexedR_eq]); (try rfl); done)
  | (delta _root_.Spec.Gemini.encodeR _root_.Spec.Gemini.encodeR._unary _root_.Spec.Gemini.encode _root_.Spec.Gemini.encode._unary; (try simp only [Spec.Gemini.Request.jsonR_eq, Spec.Gemini.partsR_eq, Spec.indexedR_eq]); (try rfl); done)

def wireR : Wire := { encode := _root_.Spec.Gemini.encodeR, decode := _root_.Spec.Gemini.decodeR, events := fun _ => sseJsonR, assemble := assembleR, classify := classifyR, idOk := fun _ => true }

theorem wireR_eq : @_root_.Spec.Gemini.wireR = @_root_.Spec.Gemini.wire := by
  first
  | (delta _root_.Spec.Gemini.wireR; (try simp only [Spec.Gemini.assembleR_eq, Spec.Gemini.classifyR_eq, Spec.Gemini.decodeR_eq, Spec.Gemini.encodeR_eq, Spec.sseJsonR_eq]); (try rfl); done)
  | (delta _root_.Spec.Gemini.wireR _root_.Spec.Gemini.wire; (try simp only [Spec.Gemini.assembleR_eq, Spec.Gemini.classifyR_eq, Spec.Gemini.decodeR_eq, Spec.Gemini.encodeR_eq, Spec.sseJsonR_eq]); (try rfl); done)
  | (delta _root_.Spec.Gemini.wireR _root_.Spec.Gemini.wireR._f _root_.Spec.Gemini.wire _root_.Spec.Gemini.wire._f; (try simp only [Spec.Gemini.assembleR_eq, Spec.Gemini.classifyR_eq, Spec.Gemini.decodeR_eq, Spec.Gemini.encodeR_eq, Spec.sseJsonR_eq]); (try rfl); done)
  | (delta _root_.Spec.Gemini.wireR _root_.Spec.Gemini.wireR._unary _root_.Spec.Gemini.wire _root_.Spec.Gemini.wire._unary; (try simp only [Spec.Gemini.assembleR_eq, Spec.Gemini.classifyR_eq, Spec.Gemini.decodeR_eq, Spec.Gemini.encodeR_eq, Spec.sseJsonR_eq]); (try rfl); done)

end Spec.Gemini
