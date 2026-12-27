import Impl.Core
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
import Impl.Mirror.Client
import Impl.Prim.Client
import Impl.Mirror.ClientB
import Impl.Prim.Routed
import Impl.Mirror.RoutedB
import Impl.Mirror.Config
import Impl.Prim.Config
import Impl.Mirror.ConfigB
import Impl.Mirror.Router
import Impl.Mirror.Usage
import Impl.Mirror.Explain
import Impl.Mirror.StreamCore
import Impl.Prim.StreamCore
import Impl.Mirror.StreamCoreB
import Impl.Mirror.StreamEvents
import Impl.Prim.StreamEvents
import Impl.Mirror.StreamEventsB
import Impl.Mirror.Stream
import Impl.Prim.Stream
import Impl.Mirror.StreamB
import Impl.Mirror.Billing
import Impl.Prim.Billing
import Impl.Mirror.BillingB
import Impl.Prim.Ledger
import Impl.Mirror.LedgerB
import Impl.Prim.Handle
import Impl.Mirror.HandleB
import Impl.Prim.Report
import Impl.Mirror.ReportB
import Impl.Mirror.ReportMerge
import Impl.Mirror.Embeddings
import Impl.Mirror.ResponsesApi
import Impl.Mirror.ResponsesStream
import Impl.Prim.ResponsesStream
import Impl.Mirror.ResponsesStreamB
import Impl.Mirror.Answer
import Impl.Mirror.Top
import Impl.Prim.Lenient
import Impl.MirrorI.Sha256
import Impl.MirrorI.Seal
import Impl.MirrorI.Json
import Impl.PrimI.Json
import Impl.PrimI.Encode
import Impl.MirrorI.Encode

/-
Impl.MirrorI.EncodeB: the definitions of Impl.Encode that reach a recursion whose depth grows with
the input, written again on loops. Each `f` is here as `fR`, which calls the R versions (the loops
themselves are in Impl/Prim and Impl/PrimI), and `fR_eq : @fR = @f` proves the two equal. Maintained
by hand: a change of `f` needs the same change here, and the proof fails until it is made.
-/

namespace Impl.Ids

open Std

end Impl.Ids

namespace Impl.Gem

open Spec Spec.Gemini Std

def encodeWithR (co : Co) (look : Nat → Option Turn) (x : Ctx) : Except Reject NativeRequest := do
  let system ← (indexedR x.system).mapM fun (j, y) =>
    match y.common with
    | .text t => pure t
    | _ => unsupported "a top system prompt that is not text" (some (.system j))
  let contents ← Spec.Gemini.project look (fun k ps => _root_.Impl.Gem.partsR co k false (indexedR ps)) x.turns
  if x.s.asks "response_format" && (jsonFormat x.s).isNone then refuse "response_format"
  let strict ← globalStrict x.tools true
  let r : Request := ⟨system, x.s.effort != .none, x.tools, contents.filter (!·.parts.isEmpty),
    x.s.toolChoice, strict.getD x.s.strictTools, x.s.maxOutputTokens, x.s.textOnly, x.level, x.s⟩
  if Valid r then
    pure ⟨"/models/" ++ x.p.model ++ (if x.s.stream then ":streamGenerateContent?alt=sse" else ":generateContent"),
          [], r.jsonR⟩
  else invalid "the generateContent request rules (no content, a part its role does not allow, or an unsigned functionCall in the current turn)" none

theorem encodeWithR_eq : @_root_.Impl.Gem.encodeWithR = @_root_.Impl.Gem.encodeWith := by
  first
  | (delta _root_.Impl.Gem.encodeWithR; (try simp only [Impl.Gem.partsR_eq, Spec.Gemini.Request.jsonR_eq, Spec.indexedR_eq]); (try rfl); done)
  | (delta _root_.Impl.Gem.encodeWithR _root_.Impl.Gem.encodeWith; (try simp only [Impl.Gem.partsR_eq, Spec.Gemini.Request.jsonR_eq, Spec.indexedR_eq]); (try rfl); done)
  | (delta _root_.Impl.Gem.encodeWithR _root_.Impl.Gem.encodeWithR._f _root_.Impl.Gem.encodeWith _root_.Impl.Gem.encodeWith._f; (try simp only [Impl.Gem.partsR_eq, Spec.Gemini.Request.jsonR_eq, Spec.indexedR_eq]); (try rfl); done)
  | (delta _root_.Impl.Gem.encodeWithR _root_.Impl.Gem.encodeWithR._unary _root_.Impl.Gem.encodeWith _root_.Impl.Gem.encodeWith._unary; (try simp only [Impl.Gem.partsR_eq, Spec.Gemini.Request.jsonR_eq, Spec.indexedR_eq]); (try rfl); done)

end Impl.Gem

namespace Impl.ChatF

open Spec Spec.Chat Spec.Json

def turnMessagesR (cn : Cn) (x : Ctx) (k : Nat) (t : Turn) : Except Reject (List Json) :=
  match t.role with
  | .user => _root_.Impl.ChatF.userMessagesR cn x k (indexedR t.parts) []
  | .assistant => do
    let a ← collectR x k (indexedR t.parts)
    pure [assistantMessageR (flavor x.p.module) (sendsReasoning (flavor x.p.module) x.tools) a]
  | .system none => pure (t.parts.filterMap fun y => match y.common with
      | .text s => some (objOfR [("role", .str "system"), ("content", .str s)])
      | _ => none)
  | .system (some _) => unsupported "a system message cleared at the next user message" (some (.turn k))

theorem turnMessagesR_eq : @_root_.Impl.ChatF.turnMessagesR = @_root_.Impl.ChatF.turnMessages := by
  first
  | (delta _root_.Impl.ChatF.turnMessagesR; (try simp only [Impl.ChatF.userMessagesR_eq, Spec.Chat.assistantMessageR_eq, Spec.Chat.collectR_eq, Spec.Json.objOfR_eq, Spec.indexedR_eq]); (try rfl); done)
  | (delta _root_.Impl.ChatF.turnMessagesR _root_.Impl.ChatF.turnMessages; (try simp only [Impl.ChatF.userMessagesR_eq, Spec.Chat.assistantMessageR_eq, Spec.Chat.collectR_eq, Spec.Json.objOfR_eq, Spec.indexedR_eq]); (try rfl); done)
  | (delta _root_.Impl.ChatF.turnMessagesR _root_.Impl.ChatF.turnMessagesR._f _root_.Impl.ChatF.turnMessages _root_.Impl.ChatF.turnMessages._f; (try simp only [Impl.ChatF.userMessagesR_eq, Spec.Chat.assistantMessageR_eq, Spec.Chat.collectR_eq, Spec.Json.objOfR_eq, Spec.indexedR_eq]); (try rfl); done)
  | (delta _root_.Impl.ChatF.turnMessagesR _root_.Impl.ChatF.turnMessagesR._unary _root_.Impl.ChatF.turnMessages _root_.Impl.ChatF.turnMessages._unary; (try simp only [Impl.ChatF.userMessagesR_eq, Spec.Chat.assistantMessageR_eq, Spec.Chat.collectR_eq, Spec.Json.objOfR_eq, Spec.indexedR_eq]); (try rfl); done)

def encodeWithR (cn : Cn) (x : Ctx) : Except Reject NativeRequest := do
  let f := flavor x.p.module
  let tools := x.tools
  let system ← (indexedR x.system).mapM fun (j, y) =>
    match y.common with
    | .text t => pure (objOfR [("role", .str "system"), ("content", .str t)])
    | _ => unsupported "a top system prompt that is not text" (some (.system j))
  let messages ← (nativeTurns x.turns).mapM fun (k, t) => _root_.Impl.ChatF.turnMessagesR cn x k t
  let maxKey := match f with | .dialect .none _ => "max_completion_tokens" | _ => "max_tokens"
  pure ⟨"/chat/completions", [], objOfR ([("model", .str x.p.model), ("messages", arrOfR (system ++ messages.flatten))]
    ++ (if tools.isEmpty then [] else
          [("tools", arrOfR (tools.map fun t => objOfR [("type", .str "function"), ("function", objOfR
              ([("name", .str t.name), ("description", .str t.description), ("parameters", t.inputSchema)]
                ++ strictMember t.strict))])),
           ("tool_choice", choiceJsonR f x.s.toolChoice)]
          ++ (if x.s.parallelToolCalls then [] else [("parallel_tool_calls", .bool false)]))
    ++ (match x.s.maxOutputTokens with | some n => [(maxKey, nat n)] | none => [])
    ++ (if x.level = "" then [] else [("reasoning_effort", .str x.level)])
    ++ [("stream", .bool x.s.stream)]
    ++ (match f with
        | .mistral => []
        | _ => if x.s.stream then [("stream_options", objOfR [("include_usage", .bool true)])] else [])
    ++ (match x.s.temperature with | some d => [("temperature", dec d)] | none => [])
    ++ (match x.s.topP with | some d => [("top_p", dec d)] | none => [])
    ++ (if x.s.stopSequences.isEmpty then [] else [("stop", arrOfR (x.s.stopSequences.map Json.str))])
    ++ (match f, x.s.endUser with
        | .dialect .., some u => [("user", .str u)]
        | _, _ => [])
    ++ standard f x.s)⟩

theorem encodeWithR_eq : @_root_.Impl.ChatF.encodeWithR = @_root_.Impl.ChatF.encodeWith := by
  first
  | (delta _root_.Impl.ChatF.encodeWithR; (try simp only [Impl.ChatF.turnMessagesR_eq, Spec.Chat.choiceJsonR_eq, Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq, Spec.indexedR_eq]); (try rfl); done)
  | (delta _root_.Impl.ChatF.encodeWithR _root_.Impl.ChatF.encodeWith; (try simp only [Impl.ChatF.turnMessagesR_eq, Spec.Chat.choiceJsonR_eq, Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq, Spec.indexedR_eq]); (try rfl); done)
  | (delta _root_.Impl.ChatF.encodeWithR _root_.Impl.ChatF.encodeWithR._f _root_.Impl.ChatF.encodeWith _root_.Impl.ChatF.encodeWith._f; (try simp only [Impl.ChatF.turnMessagesR_eq, Spec.Chat.choiceJsonR_eq, Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq, Spec.indexedR_eq]); (try rfl); done)
  | (delta _root_.Impl.ChatF.encodeWithR _root_.Impl.ChatF.encodeWithR._unary _root_.Impl.ChatF.encodeWith _root_.Impl.ChatF.encodeWith._unary; (try simp only [Impl.ChatF.turnMessagesR_eq, Spec.Chat.choiceJsonR_eq, Spec.Json.arrOfR_eq, Spec.Json.objOfR_eq, Spec.indexedR_eq]); (try rfl); done)

end Impl.ChatF

namespace Impl.SealF

open Impl.Seal

end Impl.SealF

namespace Impl

open Spec in
/-- The module's encode; on Gemini the copy whose tool results find their call, and user turns
the system turn after them, in maps built once (`Gem.coOf_eq`, `Ids.mapOf_lookup`); on chat
completions and Mistral the copy whose tool messages find the name of their call in that map
(`ChatF.cnOf_eq`). -/
def wireEncodeR (m : Module) (x : Ctx) : Except Reject NativeRequest :=
  match m with
  | .gemini _ =>
    let cm := Gem.callMap x.turns
    let mt := Ids.mapOf x.turns
    Gem.encodeWithR (Gem.coOf cm) (fun n => mt[n]?) x
  | .chat _ _ =>
    let cm := Gem.callMap x.turns
    ChatF.encodeWithR (ChatF.cnOf cm) x
  | .mistral =>
    let cm := Gem.callMap x.turns
    ChatF.encodeWithR (ChatF.cnOf cm) x
  | _ => (wireR m).encode x

theorem wireEncodeR_eq : @_root_.Impl.wireEncodeR = @_root_.Impl.wireEncode := by
  first
  | (delta _root_.Impl.wireEncodeR; (try simp only [Impl.ChatF.encodeWithR_eq, Impl.Gem.encodeWithR_eq, Spec.wireR_eq]); (try rfl); done)
  | (delta _root_.Impl.wireEncodeR _root_.Impl.wireEncode; (try simp only [Impl.ChatF.encodeWithR_eq, Impl.Gem.encodeWithR_eq, Spec.wireR_eq]); (try rfl); done)
  | (delta _root_.Impl.wireEncodeR _root_.Impl.wireEncodeR._f _root_.Impl.wireEncode _root_.Impl.wireEncode._f; (try simp only [Impl.ChatF.encodeWithR_eq, Impl.Gem.encodeWithR_eq, Spec.wireR_eq]); (try rfl); done)
  | (delta _root_.Impl.wireEncodeR _root_.Impl.wireEncodeR._unary _root_.Impl.wireEncode _root_.Impl.wireEncode._unary; (try simp only [Impl.ChatF.encodeWithR_eq, Impl.Gem.encodeWithR_eq, Spec.wireR_eq]); (try rfl); done)

open Spec in
/-- `encodeWith H` with the prefix hashes read from the table. -/
def encodeFastR (p : Profile) (c : Conversation) (s : Settings)
    (path : Loc → String) : Except NeutralError NativeRequest :=
  let w := wireR p.module
  let no := fun (cls : ErrorClass) (rule : String) (param : Option String) =>
    Except.error (gatewayError p cls cls.status rule param none)
  if c.turns = [] then no .invalidRequest "a conversation with no turn" (some "turns") else
  if s.maxOutputTokens = some 0 then no .invalidRequest "an output limit of 0" (some "max_tokens") else
  if !choiceOk c.tools s.toolChoice then
    no .invalidRequest "a tool choice naming no tool of the request" (some "tool_choice") else
  match level p s.effort with
  | none => no .unsupportedFeature ("reasoning effort " ++ s.effort.name) (some "reasoning_effort")
  | some l =>
      match uncarriedMember p.module s with
      | some k => .error (rejectError p path ⟨true, unsupportedForTarget, some (.setting k)⟩)
      | none =>
      let tbl := table p c
      let mp := Ids.mapOf (Ids.idMapF c w.idOk)
      match wireEncodeR p.module ⟨p, s, l, prepareSystem c, c.tools,
          RequestTail.project p s.endUser c (renameF mp) (tailAt c tbl) indexedR
            (preparePartKR (hashAt c tbl) p s.endUser) (prepareKR (hashAt c tbl) p s.endUser c)⟩ with
      | .error r => .error (rejectError p path r)
      | .ok req => if requestSizeBR req ≤ p.contextLimit then .ok req else .error (overLimit p (requestSizeBR req))

theorem encodeFastR_eq : @_root_.Impl.encodeFastR = @_root_.Impl.encodeFast := by
  first
  | (delta _root_.Impl.encodeFastR; (try simp only [Impl.prepareKR_eq, Spec.indexedR_eq, Impl.preparePartKR_eq, Impl.requestSizeBR_eq, Impl.wireEncodeR_eq, Spec.wireR_eq]); (try rfl); done)
  | (delta _root_.Impl.encodeFastR _root_.Impl.encodeFast; (try simp only [Impl.prepareKR_eq, Spec.indexedR_eq, Impl.preparePartKR_eq, Impl.requestSizeBR_eq, Impl.wireEncodeR_eq, Spec.wireR_eq]); (try rfl); done)
  | (delta _root_.Impl.encodeFastR _root_.Impl.encodeFastR._f _root_.Impl.encodeFast _root_.Impl.encodeFast._f; (try simp only [Impl.prepareKR_eq, Spec.indexedR_eq, Impl.preparePartKR_eq, Impl.requestSizeBR_eq, Impl.wireEncodeR_eq, Spec.wireR_eq]); (try rfl); done)
  | (delta _root_.Impl.encodeFastR _root_.Impl.encodeFastR._unary _root_.Impl.encodeFast _root_.Impl.encodeFast._unary; (try simp only [Impl.prepareKR_eq, Spec.indexedR_eq, Impl.preparePartKR_eq, Impl.requestSizeBR_eq, Impl.wireEncodeR_eq, Spec.wireR_eq]); (try rfl); done)

def encodeR (p : Spec.Profile) (c : Spec.Conversation) (s : Spec.Settings)
    (path : Spec.Loc → String) : Except Spec.NeutralError Spec.NativeRequest :=
  encodeFastR p c s path

theorem encodeR_eq : @_root_.Impl.encodeR = @_root_.Impl.encode := by
  first
  | (delta _root_.Impl.encodeR; (try simp only [Impl.encodeFastR_eq]); (try rfl); done)
  | (delta _root_.Impl.encodeR _root_.Impl.encode; (try simp only [Impl.encodeFastR_eq]); (try rfl); done)
  | (delta _root_.Impl.encodeR _root_.Impl.encodeR._f _root_.Impl.encode _root_.Impl.encode._f; (try simp only [Impl.encodeFastR_eq]); (try rfl); done)
  | (delta _root_.Impl.encodeR _root_.Impl.encodeR._unary _root_.Impl.encode _root_.Impl.encode._unary; (try simp only [Impl.encodeFastR_eq]); (try rfl); done)

end Impl
