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

/-
Impl.Mirror.Anthropic: the definitions of Spec.Anthropic that reach a recursion whose depth grows
with the input, written again on loops. Each `f` is here as `fR`, which calls the R versions (the
loops themselves are in Impl/Prim and Impl/PrimI), and `fR_eq : @fR = @f` proves the two equal.
Maintained by hand: a change of `f` needs the same change here, and the proof fails until it is
made.
-/

namespace Spec.Anthropic

open Json

def allowedInR : Role → Block → Bool
  | .user, .text _ | .user, .image _ | .user, .document .. | .user, .toolResult .. => true
  | .assistant, .text _ | .assistant, .toolUse .. | .assistant, .thinking ..
  | .assistant, .redacted _ => true
  | .assistant, .raw j => ((j.members?.map (·.toListR)).getD []).lookup "type" != some (.str "tool_result")
  | .system _, .text _ => true
  | _, _ => false

theorem allowedInR_eq : @_root_.Spec.Anthropic.allowedInR = @_root_.Spec.Anthropic.allowedIn := by
  first
  | (delta _root_.Spec.Anthropic.allowedInR; (try simp only [Spec.Json.Members.toListR_eq]); (try rfl); done)
  | (delta _root_.Spec.Anthropic.allowedInR _root_.Spec.Anthropic.allowedIn; (try simp only [Spec.Json.Members.toListR_eq]); (try rfl); done)
  | (delta _root_.Spec.Anthropic.allowedInR _root_.Spec.Anthropic.allowedInR._f _root_.Spec.Anthropic.allowedIn _root_.Spec.Anthropic.allowedIn._f; (try simp only [Spec.Json.Members.toListR_eq]); (try rfl); done)
  | (delta _root_.Spec.Anthropic.allowedInR _root_.Spec.Anthropic.allowedInR._unary _root_.Spec.Anthropic.allowedIn _root_.Spec.Anthropic.allowedIn._unary; (try simp only [Spec.Json.Members.toListR_eq]); (try rfl); done)

def ValidR (r : Request) (body : Json) : Bool :=
  !r.messages.isEmpty
    && r.messages.all (fun m => !m.content.isEmpty && m.content.all (fun b => allowedInR m.role b.1))
    && systemPlaced none r.messages
    && _root_.Decidable.decide (Json.countKeyR "cache_control" body ≤ 4)

theorem ValidR_eq : @_root_.Spec.Anthropic.ValidR = @_root_.Spec.Anthropic.Valid := by
  first
  | (delta _root_.Spec.Anthropic.ValidR; (try simp only [Spec.Anthropic.allowedInR_eq, Spec.Json.countKeyR_eq]); (try rfl); done)
  | (delta _root_.Spec.Anthropic.ValidR _root_.Spec.Anthropic.Valid; (try simp only [Spec.Anthropic.allowedInR_eq, Spec.Json.countKeyR_eq]); (try rfl); done)
  | (delta _root_.Spec.Anthropic.ValidR _root_.Spec.Anthropic.ValidR._f _root_.Spec.Anthropic.Valid _root_.Spec.Anthropic.Valid._f; (try simp only [Spec.Anthropic.allowedInR_eq, Spec.Json.countKeyR_eq]); (try rfl); done)
  | (delta _root_.Spec.Anthropic.ValidR _root_.Spec.Anthropic.ValidR._unary _root_.Spec.Anthropic.Valid _root_.Spec.Anthropic.Valid._unary; (try simp only [Spec.Anthropic.allowedInR_eq, Spec.Json.countKeyR_eq]); (try rfl); done)

def sourceR : Media → Json
  | .url _ u => objOfR [("type", .str "url"), ("url", .str u)]
  | .inline m d => objOfR [("type", .str "base64"), ("media_type", .str m), ("data", .str d)]

theorem sourceR_eq : @_root_.Spec.Anthropic.sourceR = @_root_.Spec.Anthropic.source := by
  first
  | (delta _root_.Spec.Anthropic.sourceR; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Anthropic.sourceR _root_.Spec.Anthropic.source; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Anthropic.sourceR _root_.Spec.Anthropic.sourceR._f _root_.Spec.Anthropic.source _root_.Spec.Anthropic.source._f; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Anthropic.sourceR _root_.Spec.Anthropic.sourceR._unary _root_.Spec.Anthropic.source _root_.Spec.Anthropic.source._unary; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)

def imageMembersR (i : Media) : List (String × Json) := [("type", .str "image"), ("source", sourceR i)]

theorem imageMembersR_eq : @_root_.Spec.Anthropic.imageMembersR = @_root_.Spec.Anthropic.imageMembers := by
  first
  | (delta _root_.Spec.Anthropic.imageMembersR; (try simp only [Spec.Anthropic.sourceR_eq]); (try rfl); done)
  | (delta _root_.Spec.Anthropic.imageMembersR _root_.Spec.Anthropic.imageMembers; (try simp only [Spec.Anthropic.sourceR_eq]); (try rfl); done)
  | (delta _root_.Spec.Anthropic.imageMembersR _root_.Spec.Anthropic.imageMembersR._f _root_.Spec.Anthropic.imageMembers _root_.Spec.Anthropic.imageMembers._f; (try simp only [Spec.Anthropic.sourceR_eq]); (try rfl); done)
  | (delta _root_.Spec.Anthropic.imageMembersR _root_.Spec.Anthropic.imageMembersR._unary _root_.Spec.Anthropic.imageMembers _root_.Spec.Anthropic.imageMembers._unary; (try simp only [Spec.Anthropic.sourceR_eq]); (try rfl); done)

def itemJsonR : ResultItem → Json
  | .text s => objOfR [("type", .str "text"), ("text", .str s)]
  | .image i => objOfR (imageMembersR i)
  | .json v => objOfR [("type", .str "text"), ("text", .str v.compactR)]

theorem itemJsonR_eq : @_root_.Spec.Anthropic.itemJsonR = @_root_.Spec.Anthropic.itemJson := by
  first
  | (delta _root_.Spec.Anthropic.itemJsonR; (try simp only [Spec.Anthropic.imageMembersR_eq, Spec.Json.compactR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Anthropic.itemJsonR _root_.Spec.Anthropic.itemJson; (try simp only [Spec.Anthropic.imageMembersR_eq, Spec.Json.compactR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Anthropic.itemJsonR _root_.Spec.Anthropic.itemJsonR._f _root_.Spec.Anthropic.itemJson _root_.Spec.Anthropic.itemJson._f; (try simp only [Spec.Anthropic.imageMembersR_eq, Spec.Json.compactR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Anthropic.itemJsonR _root_.Spec.Anthropic.itemJsonR._unary _root_.Spec.Anthropic.itemJson _root_.Spec.Anthropic.itemJson._unary; (try simp only [Spec.Anthropic.imageMembersR_eq, Spec.Json.compactR_eq, Spec.Json.objOfR_eq]); (try rfl); done)

def Block.membersR : Block → List (String × Json)
  | .text s => [("type", .str "text"), ("text", .str s)]
  | .image i => imageMembersR i
  | .document d t => [("type", .str "document"), ("source", sourceR d)]
      ++ (match t with | some n => [("title", .str n)] | none => [])
  | .toolUse id n a => [("type", .str "tool_use"), ("id", .str id), ("name", .str n), ("input", .obj a)]
  | .toolResult id cs e => [("type", .str "tool_result"), ("tool_use_id", .str id),
      ("content", arrOfR (cs.map itemJsonR)), ("is_error", .bool e)]
  | .thinking t g => [("type", .str "thinking"), ("thinking", .str t), ("signature", .str g)]
  | .redacted d => [("type", .str "redacted_thinking"), ("data", .str d)]
  | .raw j => (j.members?.map Json.Members.toListR).getD []

theorem Block.membersR_eq : @_root_.Spec.Anthropic.Block.membersR = @_root_.Spec.Anthropic.Block.members := by
  first
  | (delta _root_.Spec.Anthropic.Block.membersR; (try simp only [Spec.Anthropic.imageMembersR_eq, Spec.Anthropic.itemJsonR_eq, Spec.Anthropic.sourceR_eq, Spec.Json.Members.toListR_eq, Spec.Json.arrOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Anthropic.Block.membersR _root_.Spec.Anthropic.Block.members; (try simp only [Spec.Anthropic.imageMembersR_eq, Spec.Anthropic.itemJsonR_eq, Spec.Anthropic.sourceR_eq, Spec.Json.Members.toListR_eq, Spec.Json.arrOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Anthropic.Block.membersR _root_.Spec.Anthropic.Block.membersR._f _root_.Spec.Anthropic.Block.members _root_.Spec.Anthropic.Block.members._f; (try simp only [Spec.Anthropic.imageMembersR_eq, Spec.Anthropic.itemJsonR_eq, Spec.Anthropic.sourceR_eq, Spec.Json.Members.toListR_eq, Spec.Json.arrOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Anthropic.Block.membersR _root_.Spec.Anthropic.Block.membersR._unary _root_.Spec.Anthropic.Block.members _root_.Spec.Anthropic.Block.members._unary; (try simp only [Spec.Anthropic.imageMembersR_eq, Spec.Anthropic.itemJsonR_eq, Spec.Anthropic.sourceR_eq, Spec.Json.Members.toListR_eq, Spec.Json.arrOfR_eq]); (try rfl); done)

def blockJsonR (b : Block) (cache : Bool) : Json :=
  objOfR (b.membersR ++ if cache then [("cache_control", objOfR [("type", .str "ephemeral")])] else [])

theorem blockJsonR_eq : @_root_.Spec.Anthropic.blockJsonR = @_root_.Spec.Anthropic.blockJson := by
  first
  | (delta _root_.Spec.Anthropic.blockJsonR; (try simp only [Spec.Anthropic.Block.membersR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Anthropic.blockJsonR _root_.Spec.Anthropic.blockJson; (try simp only [Spec.Anthropic.Block.membersR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Anthropic.blockJsonR _root_.Spec.Anthropic.blockJsonR._f _root_.Spec.Anthropic.blockJson _root_.Spec.Anthropic.blockJson._f; (try simp only [Spec.Anthropic.Block.membersR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Anthropic.blockJsonR _root_.Spec.Anthropic.blockJsonR._unary _root_.Spec.Anthropic.blockJson _root_.Spec.Anthropic.blockJson._unary; (try simp only [Spec.Anthropic.Block.membersR_eq, Spec.Json.objOfR_eq]); (try rfl); done)

def messageJsonR (m : Message) : Json :=
  objOfR ([("role", .str (roleName m.role)), ("content", arrOfR (m.content.map fun (b, k) => blockJsonR b k))]
    ++ match m.role with
      | .system (some .nextUserMessage) => [("clear_at", .str "next_user_message")]
      | _ => [])

theorem messageJsonR_eq : @_root_.Spec.Anthropic.messageJsonR = @_root_.Spec.Anthropic.messageJson := by
  first
  | (delta _root_.Spec.Anthropic.messageJsonR; (try simp only [Spec.Anthropic.blockJsonR_eq, Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Anthropic.messageJsonR _root_.Spec.Anthropic.messageJson; (try simp only [Spec.Anthropic.blockJsonR_eq, Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Anthropic.messageJsonR _root_.Spec.Anthropic.messageJsonR._f _root_.Spec.Anthropic.messageJson _root_.Spec.Anthropic.messageJson._f; (try simp only [Spec.Anthropic.blockJsonR_eq, Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Anthropic.messageJsonR _root_.Spec.Anthropic.messageJsonR._unary _root_.Spec.Anthropic.messageJson _root_.Spec.Anthropic.messageJson._unary; (try simp only [Spec.Anthropic.blockJsonR_eq, Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)

def toolJsonR (t : Tool) : Json :=
  objOfR ([("name", .str t.name), ("description", .str t.description), ("input_schema", t.inputSchema)]
    ++ strictMember t.strict)

theorem toolJsonR_eq : @_root_.Spec.Anthropic.toolJsonR = @_root_.Spec.Anthropic.toolJson := by
  first
  | (delta _root_.Spec.Anthropic.toolJsonR; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Anthropic.toolJsonR _root_.Spec.Anthropic.toolJson; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Anthropic.toolJsonR _root_.Spec.Anthropic.toolJsonR._f _root_.Spec.Anthropic.toolJson _root_.Spec.Anthropic.toolJson._f; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Anthropic.toolJsonR _root_.Spec.Anthropic.toolJsonR._unary _root_.Spec.Anthropic.toolJson _root_.Spec.Anthropic.toolJson._unary; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)

def choiceJsonR (parallel : Bool) : ToolChoice → Json
  | .none => objOfR [("type", .str "none")]
  | ch => objOfR ((match ch with
      | .named n => [("type", .str "tool"), ("name", .str n)]
      | .required => [("type", .str "any")]
      | _ => [("type", .str "auto")])
    ++ if parallel then [] else [("disable_parallel_tool_use", .bool true)])

theorem choiceJsonR_eq : @_root_.Spec.Anthropic.choiceJsonR = @_root_.Spec.Anthropic.choiceJson := by
  first
  | (delta _root_.Spec.Anthropic.choiceJsonR; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Anthropic.choiceJsonR _root_.Spec.Anthropic.choiceJson; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Anthropic.choiceJsonR _root_.Spec.Anthropic.choiceJsonR._f _root_.Spec.Anthropic.choiceJson _root_.Spec.Anthropic.choiceJson._f; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Anthropic.choiceJsonR _root_.Spec.Anthropic.choiceJsonR._unary _root_.Spec.Anthropic.choiceJson _root_.Spec.Anthropic.choiceJson._unary; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)

def Request.membersR (r : Request) : List (String × Json) :=
  [("model", .str r.model)]
    ++ (if r.tools.isEmpty then [] else [("tools", arrOfR (r.tools.map toolJsonR))])
    ++ (if r.system.isEmpty then [] else
          [("system", arrOfR (r.system.map fun (s, k) => blockJsonR (.text s) k))])
    ++ [("messages", arrOfR (r.messages.map messageJsonR))]
    ++ (if r.tools.isEmpty then [] else [("tool_choice", choiceJsonR r.parallel r.toolChoice)])
    ++ [("max_tokens", nat r.maxTokens)]
    ++ (if r.level = "" then [] else if r.effort = .none then [("thinking", objOfR [("type", .str "disabled")])]
        else [("thinking", objOfR [("type", .str "adaptive")]),
              ("output_config", objOfR [("effort", .str r.level)])])
    ++ [("stream", .bool r.stream)]
    ++ r.sampling

theorem Request.membersR_eq : @_root_.Spec.Anthropic.Request.membersR = @_root_.Spec.Anthropic.Request.members := by
  first
  | (delta _root_.Spec.Anthropic.Request.membersR; (try simp only [Spec.Anthropic.blockJsonR_eq, Spec.Anthropic.choiceJsonR_eq, Spec.Anthropic.messageJsonR_eq, Spec.Anthropic.toolJsonR_eq, Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Anthropic.Request.membersR _root_.Spec.Anthropic.Request.members; (try simp only [Spec.Anthropic.blockJsonR_eq, Spec.Anthropic.choiceJsonR_eq, Spec.Anthropic.messageJsonR_eq, Spec.Anthropic.toolJsonR_eq, Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Anthropic.Request.membersR _root_.Spec.Anthropic.Request.membersR._f _root_.Spec.Anthropic.Request.members _root_.Spec.Anthropic.Request.members._f; (try simp only [Spec.Anthropic.blockJsonR_eq, Spec.Anthropic.choiceJsonR_eq, Spec.Anthropic.messageJsonR_eq, Spec.Anthropic.toolJsonR_eq, Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Anthropic.Request.membersR _root_.Spec.Anthropic.Request.membersR._unary _root_.Spec.Anthropic.Request.members _root_.Spec.Anthropic.Request.members._unary; (try simp only [Spec.Anthropic.blockJsonR_eq, Spec.Anthropic.choiceJsonR_eq, Spec.Anthropic.messageJsonR_eq, Spec.Anthropic.toolJsonR_eq, Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)

def Request.jsonR (r : Request) : Json := objOfR r.membersR

theorem Request.jsonR_eq : @_root_.Spec.Anthropic.Request.jsonR = @_root_.Spec.Anthropic.Request.json := by
  first
  | (delta _root_.Spec.Anthropic.Request.jsonR; (try simp only [Spec.Anthropic.Request.membersR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Anthropic.Request.jsonR _root_.Spec.Anthropic.Request.json; (try simp only [Spec.Anthropic.Request.membersR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Anthropic.Request.jsonR _root_.Spec.Anthropic.Request.jsonR._f _root_.Spec.Anthropic.Request.json _root_.Spec.Anthropic.Request.json._f; (try simp only [Spec.Anthropic.Request.membersR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Anthropic.Request.jsonR _root_.Spec.Anthropic.Request.jsonR._unary _root_.Spec.Anthropic.Request.json _root_.Spec.Anthropic.Request.json._unary; (try simp only [Spec.Anthropic.Request.membersR_eq, Spec.Json.objOfR_eq]); (try rfl); done)

def envelopeR (h : AnthropicHost) (r : Request) : NativeRequest :=
  let bs := betas r
  let betaHeader := if bs.isEmpty then [] else [("anthropic-beta", ",".intercalate bs)]
  match h with
  | .vertex =>
    ⟨"/models/" ++ r.model ++ (if r.stream then ":streamRawPredict" else ":rawPredict"), betaHeader,
     objOfR (("anthropic_version", .str "vertex-2023-10-16") :: r.membersR.filter (·.1 ≠ "model"))⟩
  | .bedrockInvoke =>
    ⟨"/model/" ++ r.model ++ (if r.stream then "/invoke-with-response-stream" else "/invoke"), [],
     objOfR (("anthropic_version", .str "bedrock-2023-05-31")
       :: r.membersR.filter (fun m => m.1 ≠ "model" && m.1 ≠ "stream")
       ++ (if bs.isEmpty then [] else [("anthropic_beta", arrOfR (bs.map Json.str))]))⟩
  | _ => ⟨"/v1/messages", [("anthropic-version", "2023-06-01")] ++ betaHeader, r.jsonR⟩

theorem envelopeR_eq : @_root_.Spec.Anthropic.envelopeR = @_root_.Spec.Anthropic.envelope := by
  first
  | (delta _root_.Spec.Anthropic.envelopeR; (try simp only [Spec.Anthropic.Request.jsonR_eq, Spec.Anthropic.Request.membersR_eq, Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Anthropic.envelopeR _root_.Spec.Anthropic.envelope; (try simp only [Spec.Anthropic.Request.jsonR_eq, Spec.Anthropic.Request.membersR_eq, Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Anthropic.envelopeR _root_.Spec.Anthropic.envelopeR._f _root_.Spec.Anthropic.envelope _root_.Spec.Anthropic.envelope._f; (try simp only [Spec.Anthropic.Request.jsonR_eq, Spec.Anthropic.Request.membersR_eq, Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Anthropic.envelopeR _root_.Spec.Anthropic.envelopeR._unary _root_.Spec.Anthropic.envelope _root_.Spec.Anthropic.envelope._unary; (try simp only [Spec.Anthropic.Request.jsonR_eq, Spec.Anthropic.Request.membersR_eq, Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)

def rawBlockR (g : String) : Option Json :=
  (readJsonR g).bind fun j => if (j.getStr "type").isSome then some j else none

theorem rawBlockR_eq : @_root_.Spec.Anthropic.rawBlockR = @_root_.Spec.Anthropic.rawBlock := by
  first
  | (delta _root_.Spec.Anthropic.rawBlockR; (try simp only [Spec.readJsonR_eq]); (try rfl); done)
  | (delta _root_.Spec.Anthropic.rawBlockR _root_.Spec.Anthropic.rawBlock; (try simp only [Spec.readJsonR_eq]); (try rfl); done)
  | (delta _root_.Spec.Anthropic.rawBlockR _root_.Spec.Anthropic.rawBlockR._f _root_.Spec.Anthropic.rawBlock _root_.Spec.Anthropic.rawBlock._f; (try simp only [Spec.readJsonR_eq]); (try rfl); done)
  | (delta _root_.Spec.Anthropic.rawBlockR _root_.Spec.Anthropic.rawBlockR._unary _root_.Spec.Anthropic.rawBlock _root_.Spec.Anthropic.rawBlock._unary; (try simp only [Spec.readJsonR_eq]); (try rfl); done)

def redactedOrRawR (g : String) : Block :=
  match g.toList with
  | 'r' :: d => .redacted (strOf d)
  | _ => (rawBlockR g).elim (.redacted g) .raw

theorem redactedOrRawR_eq : @_root_.Spec.Anthropic.redactedOrRawR = @_root_.Spec.Anthropic.redactedOrRaw := by
  first
  | (delta _root_.Spec.Anthropic.redactedOrRawR; (try simp only [Spec.Anthropic.rawBlockR_eq]); (try rfl); done)
  | (delta _root_.Spec.Anthropic.redactedOrRawR _root_.Spec.Anthropic.redactedOrRaw; (try simp only [Spec.Anthropic.rawBlockR_eq]); (try rfl); done)
  | (delta _root_.Spec.Anthropic.redactedOrRawR _root_.Spec.Anthropic.redactedOrRawR._f _root_.Spec.Anthropic.redactedOrRaw _root_.Spec.Anthropic.redactedOrRaw._f; (try simp only [Spec.Anthropic.rawBlockR_eq]); (try rfl); done)
  | (delta _root_.Spec.Anthropic.redactedOrRawR _root_.Spec.Anthropic.redactedOrRawR._unary _root_.Spec.Anthropic.redactedOrRaw _root_.Spec.Anthropic.redactedOrRaw._unary; (try simp only [Spec.Anthropic.rawBlockR_eq]); (try rfl); done)

def blockR (role : Role) (own : Option String) (k j : Nat) (x : Part) : Except Reject (Option Block) :=
  match x.common, own with
  | .text s, _ => pure (some (.text s))
  | .image i, _ =>
    if role == .user then pure (some (.image i)) else unsupported "an image outside a user turn" (some (.part k j))
  | .file d t, _ =>
    if role != .user then unsupported "a file outside a user turn" (some (.part k j))
    else if documentTypes.contains d.mediaType then pure (some (.document d t))
    else unsupported ("a file of type " ++ d.mediaType) (some (.part k j))
  | .toolCall id n a, some g => pure (some ((rawBlockR g).elim (.toolUse id n a) .raw))
  | .toolCall id n a, none =>
    if role == .assistant then pure (some (.toolUse id n a))
    else invalid "a tool call outside an assistant turn" (some (.part k j))
  | .toolResult id cs e, some g => pure (some ((rawBlockR g).elim (.toolResult id cs e) .raw))
  | .toolResult id cs e, none => pure (some (.toolResult id cs e))
  | .reasoning s, some g => pure (some (.thinking s g))
  | .reasoning _, none => pure none
  | .artifact, some d => pure (some (redactedOrRawR d))
  | .artifact, none => pure none

theorem blockR_eq : @_root_.Spec.Anthropic.blockR = @_root_.Spec.Anthropic.block := by
  first
  | (delta _root_.Spec.Anthropic.blockR; (try simp only [Spec.Anthropic.rawBlockR_eq, Spec.Anthropic.redactedOrRawR_eq]); (try rfl); done)
  | (delta _root_.Spec.Anthropic.blockR _root_.Spec.Anthropic.block; (try simp only [Spec.Anthropic.rawBlockR_eq, Spec.Anthropic.redactedOrRawR_eq]); (try rfl); done)
  | (delta _root_.Spec.Anthropic.blockR _root_.Spec.Anthropic.blockR._f _root_.Spec.Anthropic.block _root_.Spec.Anthropic.block._f; (try simp only [Spec.Anthropic.rawBlockR_eq, Spec.Anthropic.redactedOrRawR_eq]); (try rfl); done)
  | (delta _root_.Spec.Anthropic.blockR _root_.Spec.Anthropic.blockR._unary _root_.Spec.Anthropic.block _root_.Spec.Anthropic.block._unary; (try simp only [Spec.Anthropic.rawBlockR_eq, Spec.Anthropic.redactedOrRawR_eq]); (try rfl); done)

def saidR (bs : List (Block × Bool)) : List (Block × Bool) :=
  if bs.all (fun b => match b.1 with | .text s => blankR s | _ => false) then []
  else bs.filter (fun b => match b.1 with | .text s => s != "" | _ => true)

theorem saidR_eq : @_root_.Spec.Anthropic.saidR = @_root_.Spec.Anthropic.said := by
  funext bs; rw [saidR, Spec.blankR_eq]; rfl

def messageR (x : Ctx) (k : Nat) (t : Turn) : Except Reject Message := do
  let content ← (indexedR t.parts).mapM fun (j, part) =>
    (blockR t.role (own part) k j part).map fun b => b.map (·, part.cacheBreakpoint)
  pure ⟨t.role, withThinking x.p.module (saidR (content.filterMap id))⟩

theorem messageR_eq : @_root_.Spec.Anthropic.messageR = @_root_.Spec.Anthropic.message := by
  first
  | (delta _root_.Spec.Anthropic.messageR; (try simp only [Spec.Anthropic.blockR_eq, Spec.indexedR_eq, Spec.Anthropic.saidR_eq]); (try rfl); done)
  | (delta _root_.Spec.Anthropic.messageR _root_.Spec.Anthropic.message; (try simp only [Spec.Anthropic.blockR_eq, Spec.indexedR_eq, Spec.Anthropic.saidR_eq]); (try rfl); done)
  | (delta _root_.Spec.Anthropic.messageR _root_.Spec.Anthropic.messageR._f _root_.Spec.Anthropic.message _root_.Spec.Anthropic.message._f; (try simp only [Spec.Anthropic.blockR_eq, Spec.indexedR_eq, Spec.Anthropic.saidR_eq]); (try rfl); done)
  | (delta _root_.Spec.Anthropic.messageR _root_.Spec.Anthropic.messageR._unary _root_.Spec.Anthropic.message _root_.Spec.Anthropic.message._unary; (try simp only [Spec.Anthropic.blockR_eq, Spec.indexedR_eq, Spec.Anthropic.saidR_eq]); (try rfl); done)

def samplingR (h : AnthropicHost) (s : Settings) : List (String × Json) :=
  (match s.temperature with | some d => [("temperature", dec d)] | none => [])
  ++ (match s.topP with | some d => [("top_p", dec d)] | none => [])
  ++ (if s.stopSequences.isEmpty then [] else [("stop_sequences", arrOfR (s.stopSequences.map Json.str))])
  ++ (match h, s.endUser with
      | .anthropic, some u => [("metadata", objOfR [("user_id", .str u)])]
      | _, _ => [])

theorem samplingR_eq : @_root_.Spec.Anthropic.samplingR = @_root_.Spec.Anthropic.sampling := by
  first
  | (delta _root_.Spec.Anthropic.samplingR; (try simp only [Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Anthropic.samplingR _root_.Spec.Anthropic.sampling; (try simp only [Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Anthropic.samplingR _root_.Spec.Anthropic.samplingR._f _root_.Spec.Anthropic.sampling _root_.Spec.Anthropic.sampling._f; (try simp only [Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Anthropic.samplingR _root_.Spec.Anthropic.samplingR._unary _root_.Spec.Anthropic.sampling _root_.Spec.Anthropic.sampling._unary; (try simp only [Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)

def encodeR (x : Ctx) : Except Reject NativeRequest :=
  match x.s.maxOutputTokens.or x.p.maxOutput with
  | none => invalid "an output limit (max_tokens) is required" (some (.setting "max_tokens"))
  | some maxTokens => do
    let system ← (indexedR x.system).mapM fun (j, part) =>
      match part.common with
      | .text t => pure (t, part.cacheBreakpoint)
      | _ => unsupported "a top system prompt that is not text" (some (.system j))
    if x.p.module == .anthropic .deepseek && x.s.effort != .none && forced x.s.toolChoice && !x.tools.isEmpty then
      unsupported "a forced tool choice with thinking on" (some (.setting "tool_choice"))
    match thinkingBreaks x.s with
    | some k => refuse k
    | none => pure ()
    let messages ← x.turns.mapM fun (k, t) => messageR x k t
    let placed := place (messages.filter (!·.content.isEmpty))
    if !systemPlaced none placed || !resultsTogether false placed then
      unsupported "a system message without a user anchor preserving clear_at" none
    let r : Request := ⟨x.p.model, x.tools, system.filter (!blankR ·.1), placed,
      x.s.toolChoice, maxTokens, x.s.parallelToolCalls, x.s.effort, x.level, x.s.stream,
      samplingR (host x.p.module) x.s⟩
    if ValidR r r.jsonR then pure (autoCache x.p.module (envelopeR (host x.p.module) r))
    else invalid "the Messages request rules (no message, a block its role does not allow, or more than 4 cache breakpoints)" none

theorem encodeR_eq : @_root_.Spec.Anthropic.encodeR = @_root_.Spec.Anthropic.encode := by
  first
  | (delta _root_.Spec.Anthropic.encodeR; (try simp only [Spec.Anthropic.Request.jsonR_eq, Spec.Anthropic.ValidR_eq, Spec.Anthropic.envelopeR_eq, Spec.Anthropic.messageR_eq, Spec.Anthropic.samplingR_eq, Spec.indexedR_eq, Spec.blankR_eq]); (try rfl); done)
  | (delta _root_.Spec.Anthropic.encodeR _root_.Spec.Anthropic.encode; (try simp only [Spec.Anthropic.Request.jsonR_eq, Spec.Anthropic.ValidR_eq, Spec.Anthropic.envelopeR_eq, Spec.Anthropic.messageR_eq, Spec.Anthropic.samplingR_eq, Spec.indexedR_eq, Spec.blankR_eq]); (try rfl); done)
  | (delta _root_.Spec.Anthropic.encodeR _root_.Spec.Anthropic.encodeR._f _root_.Spec.Anthropic.encode _root_.Spec.Anthropic.encode._f; (try simp only [Spec.Anthropic.Request.jsonR_eq, Spec.Anthropic.ValidR_eq, Spec.Anthropic.envelopeR_eq, Spec.Anthropic.messageR_eq, Spec.Anthropic.samplingR_eq, Spec.indexedR_eq, Spec.blankR_eq]); (try rfl); done)
  | (delta _root_.Spec.Anthropic.encodeR _root_.Spec.Anthropic.encodeR._unary _root_.Spec.Anthropic.encode _root_.Spec.Anthropic.encode._unary; (try simp only [Spec.Anthropic.Request.jsonR_eq, Spec.Anthropic.ValidR_eq, Spec.Anthropic.envelopeR_eq, Spec.Anthropic.messageR_eq, Spec.Anthropic.samplingR_eq, Spec.indexedR_eq, Spec.blankR_eq]); (try rfl); done)

def visibleR (content : Json) : List ResultItem :=
  match content with
  | .str s => [.text s]
  | .arr is => is.toListR.filterMap fun i =>
      match i.getStr "text", i.getStr "url" with
      | some t, _ => some (.text t)
      | none, some u => some (.text (((i.getStr "title").map (· ++ " ")).getD "" ++ u))
      | none, none => none
  | .obj ms => [.json (.obj ms)]
  | _ => []

theorem visibleR_eq : @_root_.Spec.Anthropic.visibleR = @_root_.Spec.Anthropic.visible := by
  first
  | (delta _root_.Spec.Anthropic.visibleR; (try simp only [Spec.Json.Items.toListR_eq]); (try rfl); done)
  | (delta _root_.Spec.Anthropic.visibleR _root_.Spec.Anthropic.visible; (try simp only [Spec.Json.Items.toListR_eq]); (try rfl); done)
  | (delta _root_.Spec.Anthropic.visibleR _root_.Spec.Anthropic.visibleR._f _root_.Spec.Anthropic.visible _root_.Spec.Anthropic.visible._f; (try simp only [Spec.Json.Items.toListR_eq]); (try rfl); done)
  | (delta _root_.Spec.Anthropic.visibleR _root_.Spec.Anthropic.visibleR._unary _root_.Spec.Anthropic.visible _root_.Spec.Anthropic.visible._unary; (try simp only [Spec.Json.Items.toListR_eq]); (try rfl); done)

def rawCommonR (j : Json) : Common :=
  match j.getStr "type" with
  | some "server_tool_use" =>
    match j.getStr "id", j.getStr "name", j.getObj "input" with
    | some i, some n, some a => .toolCall i n a
    | _, _, _ => .artifact
  | some ty =>
    if "_tool_result".toList.isSuffixOf ty.toList then
      match j.getStr "tool_use_id" with
      | some i => .toolResult i (visibleR ((j.field? "content").getD .null)) false
      | none => .artifact
    else .artifact
  | none => .artifact

theorem rawCommonR_eq : @_root_.Spec.Anthropic.rawCommonR = @_root_.Spec.Anthropic.rawCommon := by
  first
  | (delta _root_.Spec.Anthropic.rawCommonR; (try simp only [Spec.Anthropic.visibleR_eq]); (try rfl); done)
  | (delta _root_.Spec.Anthropic.rawCommonR _root_.Spec.Anthropic.rawCommon; (try simp only [Spec.Anthropic.visibleR_eq]); (try rfl); done)
  | (delta _root_.Spec.Anthropic.rawCommonR _root_.Spec.Anthropic.rawCommonR._f _root_.Spec.Anthropic.rawCommon _root_.Spec.Anthropic.rawCommon._f; (try simp only [Spec.Anthropic.visibleR_eq]); (try rfl); done)
  | (delta _root_.Spec.Anthropic.rawCommonR _root_.Spec.Anthropic.rawCommonR._unary _root_.Spec.Anthropic.rawCommon _root_.Spec.Anthropic.rawCommon._unary; (try simp only [Spec.Anthropic.visibleR_eq]); (try rfl); done)

def partR (tag : Tag) : Block → Part
  | .thinking t g => ⟨.reasoning t, some ⟨tag, g⟩, false⟩
  | .redacted d => ⟨.artifact, some ⟨tag, "r" ++ d⟩, false⟩
  | .raw j => ⟨rawCommonR j, some ⟨tag, j.compactR⟩, false⟩
  | .text s => ⟨.text s, none, false⟩
  | .image i => ⟨.image i, none, false⟩
  | .document d t => ⟨.file d t, none, false⟩
  | .toolUse id n a => ⟨.toolCall id n a, none, false⟩
  | .toolResult id cs e => ⟨.toolResult id cs e, none, false⟩

theorem partR_eq : @_root_.Spec.Anthropic.partR = @_root_.Spec.Anthropic.part := by
  first
  | (delta _root_.Spec.Anthropic.partR; (try simp only [Spec.Anthropic.rawCommonR_eq, Spec.Json.compactR_eq]); (try rfl); done)
  | (delta _root_.Spec.Anthropic.partR _root_.Spec.Anthropic.part; (try simp only [Spec.Anthropic.rawCommonR_eq, Spec.Json.compactR_eq]); (try rfl); done)
  | (delta _root_.Spec.Anthropic.partR _root_.Spec.Anthropic.partR._f _root_.Spec.Anthropic.part _root_.Spec.Anthropic.part._f; (try simp only [Spec.Anthropic.rawCommonR_eq, Spec.Json.compactR_eq]); (try rfl); done)
  | (delta _root_.Spec.Anthropic.partR _root_.Spec.Anthropic.partR._unary _root_.Spec.Anthropic.part _root_.Spec.Anthropic.part._unary; (try simp only [Spec.Anthropic.rawCommonR_eq, Spec.Json.compactR_eq]); (try rfl); done)

def classifyR : NativeError → ErrorClass := classifyWithR (anthropicTable ++ awsTable ++ googleTable)

theorem classifyR_eq : @_root_.Spec.Anthropic.classifyR = @_root_.Spec.Anthropic.classify := by
  first
  | (delta _root_.Spec.Anthropic.classifyR; (try simp only [Spec.classifyWithR_eq]); (try rfl); done)
  | (delta _root_.Spec.Anthropic.classifyR _root_.Spec.Anthropic.classify; (try simp only [Spec.classifyWithR_eq]); (try rfl); done)
  | (delta _root_.Spec.Anthropic.classifyR _root_.Spec.Anthropic.classifyR._f _root_.Spec.Anthropic.classify _root_.Spec.Anthropic.classify._f; (try simp only [Spec.classifyWithR_eq]); (try rfl); done)
  | (delta _root_.Spec.Anthropic.classifyR _root_.Spec.Anthropic.classifyR._unary _root_.Spec.Anthropic.classify _root_.Spec.Anthropic.classify._unary; (try simp only [Spec.classifyWithR_eq]); (try rfl); done)

def decodeR (m : Module) (r : Json) : Except Fail Reply :=
  if r.getStr "type" = some "error" then .error (Fail.inBand classifyR r) else
  if r.getStr "stop_reason" = some "refusal" then
    .ok (.refused .policy ((r.path ["stop_details", "category"]).bind str?)) else
  match (do pure ((← (← r.getArrR "content").mapM responseBlock), (← r.getStr "stop_reason"))) with
  | some (blocks, sr) =>
    .ok (.turn ⟨.assistant, blocks.map (partR (sealTag m))⟩ (stopReason sr) (usage r))
  | none => .error (.malformed "a message without content and stop_reason")

theorem decodeR_eq : @_root_.Spec.Anthropic.decodeR = @_root_.Spec.Anthropic.decode := by
  first
  | (delta _root_.Spec.Anthropic.decodeR; (try simp only [Spec.Anthropic.classifyR_eq, Spec.Anthropic.partR_eq, Spec.Json.getArrR_eq]); (try rfl); done)
  | (delta _root_.Spec.Anthropic.decodeR _root_.Spec.Anthropic.decode; (try simp only [Spec.Anthropic.classifyR_eq, Spec.Anthropic.partR_eq, Spec.Json.getArrR_eq]); (try rfl); done)
  | (delta _root_.Spec.Anthropic.decodeR _root_.Spec.Anthropic.decodeR._f _root_.Spec.Anthropic.decode _root_.Spec.Anthropic.decode._f; (try simp only [Spec.Anthropic.classifyR_eq, Spec.Anthropic.partR_eq, Spec.Json.getArrR_eq]); (try rfl); done)
  | (delta _root_.Spec.Anthropic.decodeR _root_.Spec.Anthropic.decodeR._unary _root_.Spec.Anthropic.decode _root_.Spec.Anthropic.decode._unary; (try simp only [Spec.Anthropic.classifyR_eq, Spec.Anthropic.partR_eq, Spec.Json.getArrR_eq]); (try rfl); done)

def addUsageR (acc : Json) (u : Option Json) : Json :=
  match u.bind members? with
  | some ms => ms.toListR.foldl (fun a (k, v) => setMemberR k v a) acc
  | none => acc

theorem addUsageR_eq : @_root_.Spec.Anthropic.addUsageR = @_root_.Spec.Anthropic.addUsage := by
  first
  | (delta _root_.Spec.Anthropic.addUsageR; (try simp only [Spec.Json.Members.toListR_eq, Spec.setMemberR_eq]); (try rfl); done)
  | (delta _root_.Spec.Anthropic.addUsageR _root_.Spec.Anthropic.addUsage; (try simp only [Spec.Json.Members.toListR_eq, Spec.setMemberR_eq]); (try rfl); done)
  | (delta _root_.Spec.Anthropic.addUsageR _root_.Spec.Anthropic.addUsageR._f _root_.Spec.Anthropic.addUsage _root_.Spec.Anthropic.addUsage._f; (try simp only [Spec.Json.Members.toListR_eq, Spec.setMemberR_eq]); (try rfl); done)
  | (delta _root_.Spec.Anthropic.addUsageR _root_.Spec.Anthropic.addUsageR._unary _root_.Spec.Anthropic.addUsage _root_.Spec.Anthropic.addUsage._unary; (try simp only [Spec.Json.Members.toListR_eq, Spec.setMemberR_eq]); (try rfl); done)

def finishR : Block × String → Block
  | (.toolUse i n a, x) => .toolUse i n (if x = "" then a else argsObjectR x)
  | (.raw j, x) => if x = "" then .raw j else .raw (setMemberR "input" (.obj (argsObjectR x)) j)
  | (b, _) => b

theorem finishR_eq : @_root_.Spec.Anthropic.finishR = @_root_.Spec.Anthropic.finish := by
  first
  | (delta _root_.Spec.Anthropic.finishR; (try simp only [Spec.argsObjectR_eq, Spec.setMemberR_eq]); (try rfl); done)
  | (delta _root_.Spec.Anthropic.finishR _root_.Spec.Anthropic.finish; (try simp only [Spec.argsObjectR_eq, Spec.setMemberR_eq]); (try rfl); done)
  | (delta _root_.Spec.Anthropic.finishR _root_.Spec.Anthropic.finishR._f _root_.Spec.Anthropic.finish _root_.Spec.Anthropic.finish._f; (try simp only [Spec.argsObjectR_eq, Spec.setMemberR_eq]); (try rfl); done)
  | (delta _root_.Spec.Anthropic.finishR _root_.Spec.Anthropic.finishR._unary _root_.Spec.Anthropic.finish _root_.Spec.Anthropic.finish._unary; (try simp only [Spec.argsObjectR_eq, Spec.setMemberR_eq]); (try rfl); done)

def eventsR (m : Module) (s : StreamInput) : Except Fail (List Json) :=
  match m, s with
  | .anthropic .bedrockInvoke, .events fs => fs.mapM fun f =>
    match frameError f with
    | some e => .error (.native (classifyR e) e)
    | none =>
      match ((f.payload.getStr "bytes").bind base64TextR).bind readJsonR with
      | some j => .ok j
      | none => .error (.malformed "an event-stream frame without a base64 JSON event")
  | .anthropic .bedrockInvoke, .text _ => .error (.malformed "a text stream where an AWS event-stream was expected")
  | _, s => sseJsonR s

theorem eventsR_eq : @_root_.Spec.Anthropic.eventsR = @_root_.Spec.Anthropic.events := by
  first
  | (delta _root_.Spec.Anthropic.eventsR; (try simp only [Spec.Anthropic.classifyR_eq, Spec.base64TextR_eq, Spec.readJsonR_eq, Spec.sseJsonR_eq]); (try rfl); done)
  | (delta _root_.Spec.Anthropic.eventsR _root_.Spec.Anthropic.events; (try simp only [Spec.Anthropic.classifyR_eq, Spec.base64TextR_eq, Spec.readJsonR_eq, Spec.sseJsonR_eq]); (try rfl); done)
  | (delta _root_.Spec.Anthropic.eventsR _root_.Spec.Anthropic.eventsR._f _root_.Spec.Anthropic.events _root_.Spec.Anthropic.events._f; (try simp only [Spec.Anthropic.classifyR_eq, Spec.base64TextR_eq, Spec.readJsonR_eq, Spec.sseJsonR_eq]); (try rfl); done)
  | (delta _root_.Spec.Anthropic.eventsR _root_.Spec.Anthropic.eventsR._unary _root_.Spec.Anthropic.events _root_.Spec.Anthropic.events._unary; (try simp only [Spec.Anthropic.classifyR_eq, Spec.base64TextR_eq, Spec.readJsonR_eq, Spec.sseJsonR_eq]); (try rfl); done)

end Spec.Anthropic
