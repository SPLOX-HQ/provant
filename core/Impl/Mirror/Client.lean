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
import Impl.Mirror.Anthropic
import Impl.Prim.Anthropic
import Impl.Mirror.AnthropicB
import Impl.Mirror.Gemini
import Impl.Prim.Gemini
import Impl.Mirror.GeminiB
import Impl.Mirror.Responses
import Impl.Prim.Responses
import Impl.Mirror.ResponsesB
import Impl.Mirror.Converse
import Impl.Mirror.Interactions
import Impl.Prim.Interactions
import Impl.Mirror.InteractionsB
import Impl.Mirror.Chat
import Impl.Prim.Chat
import Impl.Mirror.ChatB
import Impl.Mirror.Cohere
import Impl.Prim.Cohere
import Impl.Mirror.CohereB
import Impl.Mirror.Ollama
import Impl.Prim.Ollama
import Impl.Mirror.OllamaB
import Impl.Mirror.Gateway
import Impl.Prim.Lenient

/-
Impl.Mirror.Client: the definitions of Spec.Client that reach a recursion whose depth grows with the
input, written again on loops. Each `f` is here as `fR`, which calls the R versions (the loops
themselves are in Impl/Prim and Impl/PrimI), and `fR_eq : @fR = @f` proves the two equal. Maintained
by hand: a change of `f` needs the same change here, and the proof fails until it is made.
-/

namespace Spec.Client

open Json

def sealJsonR (s : Sealed) : Json :=
  objOfR [("module", .str s.tag.module.name), ("issuer", .str s.tag.issuer),
         ("account", .str s.tag.account), ("model", .str s.tag.model),
         ("model_family", .str s.tag.modelFamily), ("end_user", optStr s.tag.endUser),
         ("prefix_hash", .str s.tag.prefixHash), ("payload", .str s.payload)]

theorem sealJsonR_eq : @_root_.Spec.Client.sealJsonR = @_root_.Spec.Client.sealJson := by
  first
  | (delta _root_.Spec.Client.sealJsonR; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Client.sealJsonR _root_.Spec.Client.sealJson; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Client.sealJsonR _root_.Spec.Client.sealJsonR._f _root_.Spec.Client.sealJson _root_.Spec.Client.sealJson._f; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Client.sealJsonR _root_.Spec.Client.sealJsonR._unary _root_.Spec.Client.sealJson _root_.Spec.Client.sealJson._unary; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)

def mediaJsonR : Media → Json
  | .url m u => objOfR [("media_type", .str m), ("url", .str u)]
  | .inline m d => objOfR [("media_type", .str m), ("data", .str d)]

theorem mediaJsonR_eq : @_root_.Spec.Client.mediaJsonR = @_root_.Spec.Client.mediaJson := by
  first
  | (delta _root_.Spec.Client.mediaJsonR; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Client.mediaJsonR _root_.Spec.Client.mediaJson; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Client.mediaJsonR _root_.Spec.Client.mediaJsonR._f _root_.Spec.Client.mediaJson _root_.Spec.Client.mediaJson._f; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Client.mediaJsonR _root_.Spec.Client.mediaJsonR._unary _root_.Spec.Client.mediaJson _root_.Spec.Client.mediaJson._unary; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)

def itemJsonR : ResultItem → Json
  | .text s => objOfR [("type", .str "text"), ("text", .str s)]
  | .image m => objOfR [("type", .str "image"), ("media", mediaJsonR m)]
  | .json v => objOfR [("type", .str "json"), ("value", v)]

theorem itemJsonR_eq : @_root_.Spec.Client.itemJsonR = @_root_.Spec.Client.itemJson := by
  first
  | (delta _root_.Spec.Client.itemJsonR; (try simp only [Spec.Client.mediaJsonR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Client.itemJsonR _root_.Spec.Client.itemJson; (try simp only [Spec.Client.mediaJsonR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Client.itemJsonR _root_.Spec.Client.itemJsonR._f _root_.Spec.Client.itemJson _root_.Spec.Client.itemJson._f; (try simp only [Spec.Client.mediaJsonR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Client.itemJsonR _root_.Spec.Client.itemJsonR._unary _root_.Spec.Client.itemJson _root_.Spec.Client.itemJson._unary; (try simp only [Spec.Client.mediaJsonR_eq, Spec.Json.objOfR_eq]); (try rfl); done)

def partJsonR (x : Part) : Json :=
  objOfR ((match x.common with
    | .text s => [("type", .str "text"), ("length", nat s.length)]
    | .toolCall _ _ a => [("type", .str "tool_call"), ("arguments", .obj a)]
    | .reasoning s => [("type", .str "reasoning"), ("text", .str s)]
    | .artifact => [("type", .str "artifact")]
    | .toolResult id items e =>
      [("type", .str "tool_result"), ("tool_call_id", .str id), ("content", arrOfR (items.map itemJsonR)),
       ("is_error", .bool e)]
    | .image m => [("type", .str "image"), ("media", mediaJsonR m)]
    | .file m n => [("type", .str "file"), ("media", mediaJsonR m), ("name", optStr n)])
    ++ (match x.sealed with | some s => [("seal", sealJsonR s)] | none => [])
    ++ (if x.cacheBreakpoint then [("cache_breakpoint", .bool true)] else []))

theorem partJsonR_eq : @_root_.Spec.Client.partJsonR = @_root_.Spec.Client.partJson := by
  first
  | (delta _root_.Spec.Client.partJsonR; (try simp only [Spec.Client.itemJsonR_eq, Spec.Client.mediaJsonR_eq, Spec.Client.sealJsonR_eq, Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Client.partJsonR _root_.Spec.Client.partJson; (try simp only [Spec.Client.itemJsonR_eq, Spec.Client.mediaJsonR_eq, Spec.Client.sealJsonR_eq, Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Client.partJsonR _root_.Spec.Client.partJsonR._f _root_.Spec.Client.partJson _root_.Spec.Client.partJson._f; (try simp only [Spec.Client.itemJsonR_eq, Spec.Client.mediaJsonR_eq, Spec.Client.sealJsonR_eq, Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Client.partJsonR _root_.Spec.Client.partJsonR._unary _root_.Spec.Client.partJson _root_.Spec.Client.partJson._unary; (try simp only [Spec.Client.itemJsonR_eq, Spec.Client.mediaJsonR_eq, Spec.Client.sealJsonR_eq, Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)

def argsTextR (a : Json.Members) : String :=
  match a with
  | .cons "INVALID_JSON" (.str s) .nil =>
    match Stream.Lenient.readObjR s with
    | none => s
    | some _ => (Json.obj a).compactR
  | _ => (Json.obj a).compactR

theorem argsTextR_eq : @_root_.Spec.Client.argsTextR = @_root_.Spec.Client.argsText := by
  funext a
  simp only [argsTextR, argsText, Spec.Json.compactR_eq, Spec.Stream.Lenient.readObjR_eq]
  rfl

def callJsonR (id n : String) (a : Json.Members) : List (String × Json) :=
  [("id", .str id), ("type", .str "function"),
   ("function", objOfR [("name", .str n), ("arguments", .str (argsTextR a))])]

theorem callJsonR_eq : @_root_.Spec.Client.callJsonR = @_root_.Spec.Client.callJson := by
  first
  | (delta _root_.Spec.Client.callJsonR; (try simp only [Spec.Client.argsTextR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Client.callJsonR _root_.Spec.Client.callJson; (try simp only [Spec.Client.argsTextR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Client.callJsonR _root_.Spec.Client.callJsonR._f _root_.Spec.Client.callJson _root_.Spec.Client.callJson._f; (try simp only [Spec.Client.argsTextR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Client.callJsonR _root_.Spec.Client.callJsonR._unary _root_.Spec.Client.callJson _root_.Spec.Client.callJson._unary; (try simp only [Spec.Client.argsTextR_eq, Spec.Json.objOfR_eq]); (try rfl); done)

def refusalJsonR (why : RefusalReason) (code : Option String) : Json :=
  objOfR ([("refused", .str why.name)] ++ match code with | some c => [("code", .str c)] | none => [])

theorem refusalJsonR_eq : @_root_.Spec.Client.refusalJsonR = @_root_.Spec.Client.refusalJson := by
  first
  | (delta _root_.Spec.Client.refusalJsonR; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Client.refusalJsonR _root_.Spec.Client.refusalJson; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Client.refusalJsonR _root_.Spec.Client.refusalJsonR._f _root_.Spec.Client.refusalJson _root_.Spec.Client.refusalJson._f; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Client.refusalJsonR _root_.Spec.Client.refusalJsonR._unary _root_.Spec.Client.refusalJson _root_.Spec.Client.refusalJson._unary; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)

def messageR (t : Turn) : Json :=
  let cs := calls t
  objOfR ([("role", .str "assistant"),
          ("content", if content t = "" && !cs.isEmpty then .null else .str (content t))]
    ++ (if cs.isEmpty then [] else [("tool_calls", arrOfR (cs.map fun (i, n, a) => objOfR (callJsonR i n a)))])
    ++ [("provant", objOfR [("parts", arrOfR (t.parts.map partJsonR))])])

theorem messageR_eq : @_root_.Spec.Client.messageR = @_root_.Spec.Client.message := by
  first
  | (delta _root_.Spec.Client.messageR; (try simp only [Spec.Client.callJsonR_eq, Spec.Client.partJsonR_eq, Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Client.messageR _root_.Spec.Client.message; (try simp only [Spec.Client.callJsonR_eq, Spec.Client.partJsonR_eq, Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Client.messageR _root_.Spec.Client.messageR._f _root_.Spec.Client.message _root_.Spec.Client.message._f; (try simp only [Spec.Client.callJsonR_eq, Spec.Client.partJsonR_eq, Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Client.messageR _root_.Spec.Client.messageR._unary _root_.Spec.Client.message _root_.Spec.Client.message._unary; (try simp only [Spec.Client.callJsonR_eq, Spec.Client.partJsonR_eq, Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)

def dataUrlR (s : String) : Option Media := do
  let rest ← if "data:".toList.isPrefixOf s.toList then some (s.toList.drop 5) else none
  let (m, d) ← Chat.splitOnR ";base64,".toList rest
  pure (.inline (strOf m) (strOf d))

theorem dataUrlR_eq : @_root_.Spec.Client.dataUrlR = @_root_.Spec.Client.dataUrl := by
  first
  | (delta _root_.Spec.Client.dataUrlR; (try simp only [Spec.Chat.splitOnR_eq]); (try rfl); done)
  | (delta _root_.Spec.Client.dataUrlR _root_.Spec.Client.dataUrl; (try simp only [Spec.Chat.splitOnR_eq]); (try rfl); done)
  | (delta _root_.Spec.Client.dataUrlR _root_.Spec.Client.dataUrlR._f _root_.Spec.Client.dataUrl _root_.Spec.Client.dataUrl._f; (try simp only [Spec.Chat.splitOnR_eq]); (try rfl); done)
  | (delta _root_.Spec.Client.dataUrlR _root_.Spec.Client.dataUrlR._unary _root_.Spec.Client.dataUrl _root_.Spec.Client.dataUrl._unary; (try simp only [Spec.Chat.splitOnR_eq]); (try rfl); done)

def userPartR (path : String) (j : Json) : R Part :=
  let cb := (get j "cache_control").isSome
  match j.getStr "type" with
  | some "text" =>
    match j.getStr "text" with
    | some s => pure ⟨.text s, none, cb⟩
    | none => bad "a text part without text" path
  | some "image_url" =>
    match (get j "image_url").bind (·.getStr "url") with
    | some u =>
      let m := (dataUrlR u).getD (.url (((get j "image_url").bind (·.getStr "media_type")).getD "") u)
      pure ⟨.image m, none, cb⟩
    | none => bad "an image_url part without url" path
  | some "file" =>
    match ((get j "file").bind (·.getStr "file_data")).bind dataUrlR with
    | some m => pure ⟨.file m ((get j "file").bind (·.getStr "filename")), none, cb⟩
    | none => bad "a file part without file_data as a data URL" path
  | _ => bad "a content part of unknown type" path

theorem userPartR_eq : @_root_.Spec.Client.userPartR = @_root_.Spec.Client.userPart := by
  first
  | (delta _root_.Spec.Client.userPartR; (try simp only [Spec.Client.dataUrlR_eq]); (try rfl); done)
  | (delta _root_.Spec.Client.userPartR _root_.Spec.Client.userPart; (try simp only [Spec.Client.dataUrlR_eq]); (try rfl); done)
  | (delta _root_.Spec.Client.userPartR _root_.Spec.Client.userPartR._f _root_.Spec.Client.userPart _root_.Spec.Client.userPart._f; (try simp only [Spec.Client.dataUrlR_eq]); (try rfl); done)
  | (delta _root_.Spec.Client.userPartR _root_.Spec.Client.userPartR._unary _root_.Spec.Client.userPart _root_.Spec.Client.userPart._unary; (try simp only [Spec.Client.dataUrlR_eq]); (try rfl); done)

def contentPartsR (path : String) (j : Option Json) : R (List Part) :=
  match j with
  | some (.str s) => pure [⟨.text s, none, false⟩]
  | some (.arr is) => (indexedR is.toListR).mapM fun (n, x) => userPartR (path ++ "[" ++ toString n ++ "]") x
  | none => pure []
  | some _ => bad "a content that is neither a string nor an array" path

theorem contentPartsR_eq : @_root_.Spec.Client.contentPartsR = @_root_.Spec.Client.contentParts := by
  first
  | (delta _root_.Spec.Client.contentPartsR; (try simp only [Spec.Client.userPartR_eq, Spec.Json.Items.toListR_eq, Spec.indexedR_eq]); (try rfl); done)
  | (delta _root_.Spec.Client.contentPartsR _root_.Spec.Client.contentParts; (try simp only [Spec.Client.userPartR_eq, Spec.Json.Items.toListR_eq, Spec.indexedR_eq]); (try rfl); done)
  | (delta _root_.Spec.Client.contentPartsR _root_.Spec.Client.contentPartsR._f _root_.Spec.Client.contentParts _root_.Spec.Client.contentParts._f; (try simp only [Spec.Client.userPartR_eq, Spec.Json.Items.toListR_eq, Spec.indexedR_eq]); (try rfl); done)
  | (delta _root_.Spec.Client.contentPartsR _root_.Spec.Client.contentPartsR._unary _root_.Spec.Client.contentParts _root_.Spec.Client.contentParts._unary; (try simp only [Spec.Client.userPartR_eq, Spec.Json.Items.toListR_eq, Spec.indexedR_eq]); (try rfl); done)

def assistantTextR (path : String) (j : Option Json) : R String := do
  let ps ← contentPartsR path j
  let ps ← onlyText path ps
  pure (String.join (ps.filterMap fun x => match x.common with | .text s => some s | _ => none))

theorem assistantTextR_eq : @_root_.Spec.Client.assistantTextR = @_root_.Spec.Client.assistantText := by
  first
  | (delta _root_.Spec.Client.assistantTextR; (try simp only [Spec.Client.contentPartsR_eq]); (try rfl); done)
  | (delta _root_.Spec.Client.assistantTextR _root_.Spec.Client.assistantText; (try simp only [Spec.Client.contentPartsR_eq]); (try rfl); done)
  | (delta _root_.Spec.Client.assistantTextR _root_.Spec.Client.assistantTextR._f _root_.Spec.Client.assistantText _root_.Spec.Client.assistantText._f; (try simp only [Spec.Client.contentPartsR_eq]); (try rfl); done)
  | (delta _root_.Spec.Client.assistantTextR _root_.Spec.Client.assistantTextR._unary _root_.Spec.Client.assistantText _root_.Spec.Client.assistantText._unary; (try simp only [Spec.Client.contentPartsR_eq]); (try rfl); done)

def argsFitR (a : String) (m : Json.Members) : Bool :=
  a = argsTextR m ||
    match Stream.Lenient.readJsonR a with
    | some v => Json.same v (.obj m) || Stream.Lenient.readJsonR (argsTextR m) = some v
    | none => false

theorem argsFitR_eq : @_root_.Spec.Client.argsFitR = @_root_.Spec.Client.argsFit := by
  first
  | (delta _root_.Spec.Client.argsFitR; (try simp only [Spec.Client.argsTextR_eq, Spec.Stream.Lenient.readJsonR_eq]); (try rfl); done)
  | (delta _root_.Spec.Client.argsFitR _root_.Spec.Client.argsFit; (try simp only [Spec.Client.argsTextR_eq, Spec.Stream.Lenient.readJsonR_eq]); (try rfl); done)
  | (delta _root_.Spec.Client.argsFitR _root_.Spec.Client.argsFitR._f _root_.Spec.Client.argsFit _root_.Spec.Client.argsFit._f; (try simp only [Spec.Client.argsTextR_eq, Spec.Stream.Lenient.readJsonR_eq]); (try rfl); done)
  | (delta _root_.Spec.Client.argsFitR _root_.Spec.Client.argsFitR._unary _root_.Spec.Client.argsFit _root_.Spec.Client.argsFit._unary; (try simp only [Spec.Client.argsTextR_eq, Spec.Stream.Lenient.readJsonR_eq]); (try rfl); done)

def toolItemsR (path : String) (j : Option Json) : R (List ResultItem) :=
  match j with
  | some (.str s) =>
    match readJsonR s with
    | some (.obj o) => pure [.json (.obj o)]
    | some (.arr a) => pure [.json (.arr a)]
    | _ => pure [.text s]
  | _ => do
    let ps ← contentPartsR path j
    ps.mapM fun x => match x.common with
      | .text s => pure (.text s)
      | .image m => pure (.image m)
      | _ => bad "a tool result part that is neither text nor an image" path

theorem toolItemsR_eq : @_root_.Spec.Client.toolItemsR = @_root_.Spec.Client.toolItems := by
  first
  | (delta _root_.Spec.Client.toolItemsR; (try simp only [Spec.Client.contentPartsR_eq, Spec.readJsonR_eq]); (try rfl); done)
  | (delta _root_.Spec.Client.toolItemsR _root_.Spec.Client.toolItems; (try simp only [Spec.Client.contentPartsR_eq, Spec.readJsonR_eq]); (try rfl); done)
  | (delta _root_.Spec.Client.toolItemsR _root_.Spec.Client.toolItemsR._f _root_.Spec.Client.toolItems _root_.Spec.Client.toolItems._f; (try simp only [Spec.Client.contentPartsR_eq, Spec.readJsonR_eq]); (try rfl); done)
  | (delta _root_.Spec.Client.toolItemsR _root_.Spec.Client.toolItemsR._unary _root_.Spec.Client.toolItems _root_.Spec.Client.toolItems._unary; (try simp only [Spec.Client.contentPartsR_eq, Spec.readJsonR_eq]); (try rfl); done)

def toolR (path : String) (j : Json) : R Tool :=
  let fn := (get j "function").getD .null
  match j.getStr "type", fn.getStr "name" with
  | some "function", some n => do
    let strict ← toolStrict (path ++ ".function") fn
    pure ⟨n, (fn.getStr "description").getD "",
          (get fn "parameters").getD (objOfR [("type", .str "object"), ("properties", objOfR [])]), strict⟩
  | _, _ => bad "a tool that is not a function with a name" path

theorem toolR_eq : @_root_.Spec.Client.toolR = @_root_.Spec.Client.tool := by
  first
  | (delta _root_.Spec.Client.toolR; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Client.toolR _root_.Spec.Client.tool; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Client.toolR _root_.Spec.Client.toolR._f _root_.Spec.Client.tool _root_.Spec.Client.tool._f; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Client.toolR _root_.Spec.Client.toolR._unary _root_.Spec.Client.tool _root_.Spec.Client.tool._unary; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)

def errorJsonR (e : NeutralError) : Json :=
  let (code, origin) : Json × List (String × Json) := match e.origin with
    | .provider d => (optStr d.code, [("origin", .str "provider"), ("status", nat d.status), ("type", optStr d.type)])
    | .gateway r => (.null, [("origin", .str "gateway"), ("rule", .str r)])
  objOfR [("error", objOfR [("message", .str e.message), ("type", .str e.cls.name), ("code", code),
    ("param", optStr e.param),
    ("provant", objOfR (origin ++ [("retryable", .bool e.retryable)]
      ++ (match e.retryAfter with | some r => [("retry_after", r.json)] | none => [])
      ++ (match e.size with | some s => [("size", objOfR [("limit", nat s.limit), ("size", nat s.size)])] | none => [])))])]

theorem errorJsonR_eq : @_root_.Spec.Client.errorJsonR = @_root_.Spec.Client.errorJson := by
  first
  | (delta _root_.Spec.Client.errorJsonR; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Client.errorJsonR _root_.Spec.Client.errorJson; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Client.errorJsonR _root_.Spec.Client.errorJsonR._f _root_.Spec.Client.errorJson _root_.Spec.Client.errorJson._f; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Client.errorJsonR _root_.Spec.Client.errorJsonR._unary _root_.Spec.Client.errorJson _root_.Spec.Client.errorJson._unary; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)

def errorReplyR (e : NeutralError) : HttpReply :=
  ⟨e.status, json ++ (match e.retryAfter with | some r => [("Retry-After", r.text)] | none => []), errorJsonR e⟩

theorem errorReplyR_eq : @_root_.Spec.Client.errorReplyR = @_root_.Spec.Client.errorReply := by
  first
  | (delta _root_.Spec.Client.errorReplyR; (try simp only [Spec.Client.errorJsonR_eq]); (try rfl); done)
  | (delta _root_.Spec.Client.errorReplyR _root_.Spec.Client.errorReply; (try simp only [Spec.Client.errorJsonR_eq]); (try rfl); done)
  | (delta _root_.Spec.Client.errorReplyR _root_.Spec.Client.errorReplyR._f _root_.Spec.Client.errorReply _root_.Spec.Client.errorReply._f; (try simp only [Spec.Client.errorJsonR_eq]); (try rfl); done)
  | (delta _root_.Spec.Client.errorReplyR _root_.Spec.Client.errorReplyR._unary _root_.Spec.Client.errorReply _root_.Spec.Client.errorReply._unary; (try simp only [Spec.Client.errorJsonR_eq]); (try rfl); done)

def usageJsonR (u : Usage) : Json :=
  let i := u.inputTokens.getD 0
  let o := u.outputTokens.getD 0
  objOfR ([("prompt_tokens", nat i), ("completion_tokens", nat o), ("total_tokens", nat (i + o))]
    ++ (match u.cachedInputTokens with
        | some n => [("prompt_tokens_details", objOfR [("cached_tokens", nat n)])] | none => [])
    ++ (match u.reasoningTokens with
        | some n => [("completion_tokens_details", objOfR [("reasoning_tokens", nat n)])] | none => []))

theorem usageJsonR_eq : @_root_.Spec.Client.usageJsonR = @_root_.Spec.Client.usageJson := by
  first
  | (delta _root_.Spec.Client.usageJsonR; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Client.usageJsonR _root_.Spec.Client.usageJson; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Client.usageJsonR _root_.Spec.Client.usageJsonR._f _root_.Spec.Client.usageJson _root_.Spec.Client.usageJson._f; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Client.usageJsonR _root_.Spec.Client.usageJsonR._unary _root_.Spec.Client.usageJson _root_.Spec.Client.usageJson._unary; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)

def ofReplyR : Reply → Json × String × Usage
  | .turn t r u => (messageR t, finishReason r, u)
  | .refused why code =>
    (objOfR [("role", .str "assistant"), ("content", .str ""), ("provant", refusalJsonR why code)],
     "content_filter", Usage.none)

theorem ofReplyR_eq : @_root_.Spec.Client.ofReplyR = @_root_.Spec.Client.ofReply := by
  first
  | (delta _root_.Spec.Client.ofReplyR; (try simp only [Spec.Client.messageR_eq, Spec.Client.refusalJsonR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Client.ofReplyR _root_.Spec.Client.ofReply; (try simp only [Spec.Client.messageR_eq, Spec.Client.refusalJsonR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Client.ofReplyR _root_.Spec.Client.ofReplyR._f _root_.Spec.Client.ofReply _root_.Spec.Client.ofReply._f; (try simp only [Spec.Client.messageR_eq, Spec.Client.refusalJsonR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Client.ofReplyR _root_.Spec.Client.ofReplyR._unary _root_.Spec.Client.ofReply _root_.Spec.Client.ofReply._unary; (try simp only [Spec.Client.messageR_eq, Spec.Client.refusalJsonR_eq, Spec.Json.objOfR_eq]); (try rfl); done)

def wholeR (model : String) (st : ReplyMeta) (lp : Option Json) (r : Reply) : HttpReply :=
  let (m, fr, u) := _root_.Spec.Client.ofReplyR r
  ⟨200, json, objOfR (head model st "chat.completion"
    ++ [("choices", arrOfR [objOfR ([("index", nat 0), ("message", m)] ++ logprobsMember lp ++ [("finish_reason", .str fr)])]),
        ("usage", usageJsonR u)])⟩

theorem wholeR_eq : @_root_.Spec.Client.wholeR = @_root_.Spec.Client.whole := by
  first
  | (delta _root_.Spec.Client.wholeR; (try simp only [Spec.Client.ofReplyR_eq, Spec.Client.usageJsonR_eq, Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Client.wholeR _root_.Spec.Client.whole; (try simp only [Spec.Client.ofReplyR_eq, Spec.Client.usageJsonR_eq, Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Client.wholeR _root_.Spec.Client.wholeR._f _root_.Spec.Client.whole _root_.Spec.Client.whole._f; (try simp only [Spec.Client.ofReplyR_eq, Spec.Client.usageJsonR_eq, Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Client.wholeR _root_.Spec.Client.wholeR._unary _root_.Spec.Client.whole _root_.Spec.Client.whole._unary; (try simp only [Spec.Client.ofReplyR_eq, Spec.Client.usageJsonR_eq, Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)

def eventR (j : Json) : String := "data: " ++ j.compactR ++ "\n\n"

theorem eventR_eq : @_root_.Spec.Client.eventR = @_root_.Spec.Client.event := by
  first
  | (delta _root_.Spec.Client.eventR; (try simp only [Spec.Json.compactR_eq]); (try rfl); done)
  | (delta _root_.Spec.Client.eventR _root_.Spec.Client.event; (try simp only [Spec.Json.compactR_eq]); (try rfl); done)
  | (delta _root_.Spec.Client.eventR _root_.Spec.Client.eventR._f _root_.Spec.Client.event _root_.Spec.Client.event._f; (try simp only [Spec.Json.compactR_eq]); (try rfl); done)
  | (delta _root_.Spec.Client.eventR _root_.Spec.Client.eventR._unary _root_.Spec.Client.event _root_.Spec.Client.event._unary; (try simp only [Spec.Json.compactR_eq]); (try rfl); done)

def deltaR (m : Json) : Json :=
  match m with
  | .obj ms => .obj (Json.Members.ofListR (ms.toListR.map fun (k, v) =>
      if k = "tool_calls" then (k, arrOfR ((indexedR (v.items?R.getD [])).map fun (n, c) =>
        match c with
        | .obj cm => .obj (.cons "index" (nat n) cm)
        | c => c))
      else (k, v)))
  | m => m

theorem deltaR_eq : @_root_.Spec.Client.deltaR = @_root_.Spec.Client.delta := by
  first
  | (delta _root_.Spec.Client.deltaR; (try simp only [Spec.Json.Members.ofListR_eq, Spec.Json.Members.toListR_eq, Spec.Json.arrOfR_eq, Spec.Json.items?R_eq, Spec.indexedR_eq]); (try rfl); done)
  | (delta _root_.Spec.Client.deltaR _root_.Spec.Client.delta; (try simp only [Spec.Json.Members.ofListR_eq, Spec.Json.Members.toListR_eq, Spec.Json.arrOfR_eq, Spec.Json.items?R_eq, Spec.indexedR_eq]); (try rfl); done)
  | (delta _root_.Spec.Client.deltaR _root_.Spec.Client.deltaR._f _root_.Spec.Client.delta _root_.Spec.Client.delta._f; (try simp only [Spec.Json.Members.ofListR_eq, Spec.Json.Members.toListR_eq, Spec.Json.arrOfR_eq, Spec.Json.items?R_eq, Spec.indexedR_eq]); (try rfl); done)
  | (delta _root_.Spec.Client.deltaR _root_.Spec.Client.deltaR._unary _root_.Spec.Client.delta _root_.Spec.Client.delta._unary; (try simp only [Spec.Json.Members.ofListR_eq, Spec.Json.Members.toListR_eq, Spec.Json.arrOfR_eq, Spec.Json.items?R_eq, Spec.indexedR_eq]); (try rfl); done)

def streamTextR (model : String) (st : ReplyMeta) (usage : Bool) (lp : Option Json) (r : Reply) : String :=
  let (m, fr, u) := _root_.Spec.Client.ofReplyR r
  let chunk := fun (rest : List (String × Json)) => eventR (objOfR (head model st "chat.completion.chunk" ++ rest))
  chunk [("choices", arrOfR [objOfR ([("index", nat 0), ("delta", deltaR m)] ++ logprobsMember lp ++ [("finish_reason", .null)])])]
    ++ chunk [("choices", arrOfR [objOfR [("index", nat 0), ("delta", objOfR []), ("finish_reason", .str fr)]])]
    ++ (if usage then chunk [("choices", arrOfR []), ("usage", usageJsonR u)] else "")
    ++ "data: [DONE]\n\n"

theorem streamTextR_eq : @_root_.Spec.Client.streamTextR = @_root_.Spec.Client.streamText := by
  first
  | (delta _root_.Spec.Client.streamTextR; (try simp only [Spec.Client.deltaR_eq, Spec.Client.eventR_eq, Spec.Client.ofReplyR_eq, Spec.Client.usageJsonR_eq, Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Client.streamTextR _root_.Spec.Client.streamText; (try simp only [Spec.Client.deltaR_eq, Spec.Client.eventR_eq, Spec.Client.ofReplyR_eq, Spec.Client.usageJsonR_eq, Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Client.streamTextR _root_.Spec.Client.streamTextR._f _root_.Spec.Client.streamText _root_.Spec.Client.streamText._f; (try simp only [Spec.Client.deltaR_eq, Spec.Client.eventR_eq, Spec.Client.ofReplyR_eq, Spec.Client.usageJsonR_eq, Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Client.streamTextR _root_.Spec.Client.streamTextR._unary _root_.Spec.Client.streamText _root_.Spec.Client.streamText._unary; (try simp only [Spec.Client.deltaR_eq, Spec.Client.eventR_eq, Spec.Client.ofReplyR_eq, Spec.Client.usageJsonR_eq, Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)

end Spec.Client
