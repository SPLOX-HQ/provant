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
import Impl.Mirror.Config
import Impl.Prim.Config
import Impl.Mirror.ConfigB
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
import Impl.Mirror.Client
import Impl.Prim.Client
import Impl.Mirror.ClientB

/-
Impl.Mirror.Router: the definitions of Spec.Router that reach a recursion whose depth grows with the
input, written again on loops. Each `f` is here as `fR`, which calls the R versions (the loops
themselves are in Impl/Prim and Impl/PrimI), and `fR_eq : @fR = @f` proves the two equal. Maintained
by hand: a change of `f` needs the same change here, and the proof fails until it is made.
-/

namespace Spec

def hmacR (key msg : List Nat) : List Nat :=
  let k := if key.length > 64 then Sha256.digestR key else key
  let k := k ++ List.replicate (64 - k.length) 0
  Sha256.digestR (k.map (· ^^^ 0x5c) ++ Sha256.digestR (k.map (· ^^^ 0x36) ++ msg))

theorem hmacR_eq : @_root_.Spec.hmacR = @_root_.Spec.hmac := by
  first
  | (delta _root_.Spec.hmacR; (try simp only [Spec.Sha256.digestR_eq]); (try rfl); done)
  | (delta _root_.Spec.hmacR _root_.Spec.hmac; (try simp only [Spec.Sha256.digestR_eq]); (try rfl); done)
  | (delta _root_.Spec.hmacR _root_.Spec.hmacR._f _root_.Spec.hmac _root_.Spec.hmac._f; (try simp only [Spec.Sha256.digestR_eq]); (try rfl); done)
  | (delta _root_.Spec.hmacR _root_.Spec.hmacR._unary _root_.Spec.hmac _root_.Spec.hmac._unary; (try simp only [Spec.Sha256.digestR_eq]); (try rfl); done)

def RouteState.signR (secret : String) (s : RouteState) : String :=
  s.text ++ "." ++ Sha256.hex (hmacR (utf8Bytes secret) (utf8Bytes s.text))

theorem RouteState.signR_eq : @_root_.Spec.RouteState.signR = @_root_.Spec.RouteState.sign := by
  first
  | (delta _root_.Spec.RouteState.signR; (try simp only [Spec.hmacR_eq]); (try rfl); done)
  | (delta _root_.Spec.RouteState.signR _root_.Spec.RouteState.sign; (try simp only [Spec.hmacR_eq]); (try rfl); done)
  | (delta _root_.Spec.RouteState.signR _root_.Spec.RouteState.signR._f _root_.Spec.RouteState.sign _root_.Spec.RouteState.sign._f; (try simp only [Spec.hmacR_eq]); (try rfl); done)
  | (delta _root_.Spec.RouteState.signR _root_.Spec.RouteState.signR._unary _root_.Spec.RouteState.sign _root_.Spec.RouteState.sign._unary; (try simp only [Spec.hmacR_eq]); (try rfl); done)

namespace StateText

end StateText

def readStateR (secret : String) (x : String) : Option RouteState :=
  match StateText.parse x with
  | some s => if s.signR secret = x then some s else none
  | none => none

theorem readStateR_eq : @_root_.Spec.readStateR = @_root_.Spec.readState := by
  first
  | (delta _root_.Spec.readStateR; (try simp only [Spec.RouteState.signR_eq]); (try rfl); done)
  | (delta _root_.Spec.readStateR _root_.Spec.readState; (try simp only [Spec.RouteState.signR_eq]); (try rfl); done)
  | (delta _root_.Spec.readStateR _root_.Spec.readStateR._f _root_.Spec.readState _root_.Spec.readState._f; (try simp only [Spec.RouteState.signR_eq]); (try rfl); done)
  | (delta _root_.Spec.readStateR _root_.Spec.readStateR._unary _root_.Spec.readState _root_.Spec.readState._unary; (try simp only [Spec.RouteState.signR_eq]); (try rfl); done)

namespace Features

def messagesR (j : Json) : List Json := (j.getArrR "messages").getD []

theorem messagesR_eq : @_root_.Spec.Features.messagesR = @_root_.Spec.Features.messages := by
  first
  | (delta _root_.Spec.Features.messagesR; (try simp only [Spec.Json.getArrR_eq]); (try rfl); done)
  | (delta _root_.Spec.Features.messagesR _root_.Spec.Features.messages; (try simp only [Spec.Json.getArrR_eq]); (try rfl); done)
  | (delta _root_.Spec.Features.messagesR _root_.Spec.Features.messagesR._f _root_.Spec.Features.messages _root_.Spec.Features.messages._f; (try simp only [Spec.Json.getArrR_eq]); (try rfl); done)
  | (delta _root_.Spec.Features.messagesR _root_.Spec.Features.messagesR._unary _root_.Spec.Features.messages _root_.Spec.Features.messages._unary; (try simp only [Spec.Json.getArrR_eq]); (try rfl); done)

def partsR (m : Json) : List Json := ((m.field? "content").bind Json.items?R).getD []

theorem partsR_eq : @_root_.Spec.Features.partsR = @_root_.Spec.Features.parts := by
  first
  | (delta _root_.Spec.Features.partsR; (try simp only [Spec.Json.items?R_eq]); (try rfl); done)
  | (delta _root_.Spec.Features.partsR _root_.Spec.Features.parts; (try simp only [Spec.Json.items?R_eq]); (try rfl); done)
  | (delta _root_.Spec.Features.partsR _root_.Spec.Features.partsR._f _root_.Spec.Features.parts _root_.Spec.Features.parts._f; (try simp only [Spec.Json.items?R_eq]); (try rfl); done)
  | (delta _root_.Spec.Features.partsR _root_.Spec.Features.partsR._unary _root_.Spec.Features.parts _root_.Spec.Features.parts._unary; (try simp only [Spec.Json.items?R_eq]); (try rfl); done)

def imagesR (j : Json) : Nat :=
  ((messagesR j).flatMap partsR).countP (fun it => it.field? "type" == some (.str "image_url"))

theorem imagesR_eq : @_root_.Spec.Features.imagesR = @_root_.Spec.Features.images := by
  first
  | (delta _root_.Spec.Features.imagesR; (try simp only [Spec.Features.messagesR_eq, Spec.Features.partsR_eq]); (try rfl); done)
  | (delta _root_.Spec.Features.imagesR _root_.Spec.Features.images; (try simp only [Spec.Features.messagesR_eq, Spec.Features.partsR_eq]); (try rfl); done)
  | (delta _root_.Spec.Features.imagesR _root_.Spec.Features.imagesR._f _root_.Spec.Features.images _root_.Spec.Features.images._f; (try simp only [Spec.Features.messagesR_eq, Spec.Features.partsR_eq]); (try rfl); done)
  | (delta _root_.Spec.Features.imagesR _root_.Spec.Features.imagesR._unary _root_.Spec.Features.images _root_.Spec.Features.images._unary; (try simp only [Spec.Features.messagesR_eq, Spec.Features.partsR_eq]); (try rfl); done)

def textBytesR (m : Json) : Nat :=
  match m.field? "content" with
  | some (.str s) => s.utf8ByteSize
  | some (.arr is) => (is.toListR.map fun it => ((it.getStr "text").map String.utf8ByteSize).getD 0).sumR
  | _ => 0

theorem textBytesR_eq : @_root_.Spec.Features.textBytesR = @_root_.Spec.Features.textBytes := by
  first
  | (delta _root_.Spec.Features.textBytesR; (try simp only [List.sumR_eq, Spec.Json.Items.toListR_eq]); (try rfl); done)
  | (delta _root_.Spec.Features.textBytesR _root_.Spec.Features.textBytes; (try simp only [List.sumR_eq, Spec.Json.Items.toListR_eq]); (try rfl); done)
  | (delta _root_.Spec.Features.textBytesR _root_.Spec.Features.textBytesR._f _root_.Spec.Features.textBytes _root_.Spec.Features.textBytes._f; (try simp only [List.sumR_eq, Spec.Json.Items.toListR_eq]); (try rfl); done)
  | (delta _root_.Spec.Features.textBytesR _root_.Spec.Features.textBytesR._unary _root_.Spec.Features.textBytes _root_.Spec.Features.textBytes._unary; (try simp only [List.sumR_eq, Spec.Json.Items.toListR_eq]); (try rfl); done)

end Features

def featuresR (j : Json) : Features :=
  let ms := Features.messagesR j
  let last := (ms.getLast?.bind Features.role)
  let tools := !((j.getArrR "tools").getD []).isEmpty
    || ms.any (fun m => Features.role m == some "tool" || (Client.get m "tool_calls").isSome)
  let vision := Features.imagesR j > 0
  let effort := (j.getStr "reasoning_effort").bind Client.effortOf
  let reasoning := match j.getStr "reasoning_effort" with
    | some e => e != "none"
    | none => false
  { needs := [(Capability.tools, tools), (.vision, vision), (.reasoning, reasoning)].filterMap
      fun (c, b) => if b then some c else none
    estimate := ((ms.map Features.textBytesR).sumR + 3) / 4 + 1600 * Features.imagesR j
    turnBoundary := last == some "user"
    toolLoop := last == some "tool"
    maxTokens := (j.getNat "max_completion_tokens").or (j.getNat "max_tokens")
    effort }

theorem featuresR_eq : @_root_.Spec.featuresR = @_root_.Spec.features := by
  first
  | (delta _root_.Spec.featuresR; (try simp only [List.sumR_eq, Spec.Features.imagesR_eq, Spec.Features.messagesR_eq, Spec.Features.textBytesR_eq, Spec.Json.getArrR_eq]); (try rfl); done)
  | (delta _root_.Spec.featuresR _root_.Spec.features; (try simp only [List.sumR_eq, Spec.Features.imagesR_eq, Spec.Features.messagesR_eq, Spec.Features.textBytesR_eq, Spec.Json.getArrR_eq]); (try rfl); done)
  | (delta _root_.Spec.featuresR _root_.Spec.featuresR._f _root_.Spec.features _root_.Spec.features._f; (try simp only [List.sumR_eq, Spec.Features.imagesR_eq, Spec.Features.messagesR_eq, Spec.Features.textBytesR_eq, Spec.Json.getArrR_eq]); (try rfl); done)
  | (delta _root_.Spec.featuresR _root_.Spec.featuresR._unary _root_.Spec.features _root_.Spec.features._unary; (try simp only [List.sumR_eq, Spec.Features.imagesR_eq, Spec.Features.messagesR_eq, Spec.Features.textBytesR_eq, Spec.Json.getArrR_eq]); (try rfl); done)

def carriedStateR (j : Json) : Option String :=
  ((Features.messagesR j).reverse.find? (Features.role · == some "assistant")).bind fun m =>
    (m.field? "provant").bind (·.getStr "route")

theorem carriedStateR_eq : @_root_.Spec.carriedStateR = @_root_.Spec.carriedState := by
  first
  | (delta _root_.Spec.carriedStateR; (try simp only [Spec.Features.messagesR_eq]); (try rfl); done)
  | (delta _root_.Spec.carriedStateR _root_.Spec.carriedState; (try simp only [Spec.Features.messagesR_eq]); (try rfl); done)
  | (delta _root_.Spec.carriedStateR _root_.Spec.carriedStateR._f _root_.Spec.carriedState _root_.Spec.carriedState._f; (try simp only [Spec.Features.messagesR_eq]); (try rfl); done)
  | (delta _root_.Spec.carriedStateR _root_.Spec.carriedStateR._unary _root_.Spec.carriedState _root_.Spec.carriedState._unary; (try simp only [Spec.Features.messagesR_eq]); (try rfl); done)

namespace Overrides

def orderOfR (ms : Json.Members) : Except RouteError (Option (List String)) :=
  match ms.get? "order" with
  | Option.none => .ok Option.none
  | some v => match v.items?R.bind (·.mapM Json.str?) with
    | some ns => .ok (some ns)
    | Option.none => bad "provider.order" "an order that is not a list of provider names"

theorem orderOfR_eq : @_root_.Spec.Overrides.orderOfR = @_root_.Spec.Overrides.orderOf := by
  first
  | (delta _root_.Spec.Overrides.orderOfR; (try simp only [Spec.Json.items?R_eq]); (try rfl); done)
  | (delta _root_.Spec.Overrides.orderOfR _root_.Spec.Overrides.orderOf; (try simp only [Spec.Json.items?R_eq]); (try rfl); done)
  | (delta _root_.Spec.Overrides.orderOfR _root_.Spec.Overrides.orderOfR._f _root_.Spec.Overrides.orderOf _root_.Spec.Overrides.orderOf._f; (try simp only [Spec.Json.items?R_eq]); (try rfl); done)
  | (delta _root_.Spec.Overrides.orderOfR _root_.Spec.Overrides.orderOfR._unary _root_.Spec.Overrides.orderOf _root_.Spec.Overrides.orderOf._unary; (try simp only [Spec.Json.items?R_eq]); (try rfl); done)

def maxPricesR (ms : Json.Members) : Except RouteError (Option Ratio × Option Ratio) :=
  match ms.get? "max_price" with
  | Option.none => .ok (Option.none, Option.none)
  | some (.obj pm) =>
    if pm.toListR.all (fun kv => kv.1 == "prompt" || kv.1 == "completion") then
      match price pm "prompt", price pm "completion" with
      | .ok a, .ok b => .ok (a, b)
      | .error e, _ => .error e
      | _, .error e => .error e
    else bad "provider.max_price" "a max_price member that is not prompt or completion"
  | some _ => bad "provider.max_price" "a max_price that is not an object"

theorem maxPricesR_eq : @_root_.Spec.Overrides.maxPricesR = @_root_.Spec.Overrides.maxPrices := by
  first
  | (delta _root_.Spec.Overrides.maxPricesR; (try simp only [Spec.Json.Members.toListR_eq]); (try rfl); done)
  | (delta _root_.Spec.Overrides.maxPricesR _root_.Spec.Overrides.maxPrices; (try simp only [Spec.Json.Members.toListR_eq]); (try rfl); done)
  | (delta _root_.Spec.Overrides.maxPricesR _root_.Spec.Overrides.maxPricesR._f _root_.Spec.Overrides.maxPrices _root_.Spec.Overrides.maxPrices._f; (try simp only [Spec.Json.Members.toListR_eq]); (try rfl); done)
  | (delta _root_.Spec.Overrides.maxPricesR _root_.Spec.Overrides.maxPricesR._unary _root_.Spec.Overrides.maxPrices _root_.Spec.Overrides.maxPrices._unary; (try simp only [Spec.Json.Members.toListR_eq]); (try rfl); done)

def readR (perm : OverridesCfg) : Option Json → Except RouteError Overrides
  | Option.none | some .null => .ok Overrides.none
  | some (.obj ms) =>
    match ([errOf (checkMembers perm [] ms.toListR), errOf (orderOfR ms), errOf (_root_.Spec.Overrides.bool ms "allow_fallbacks" true),
        errOf (sortBy ms), errOf (maxPricesR ms), errOf (_root_.Spec.Overrides.bool ms "require_parameters" false),
        errOf (deny ms)].filterMap id).head? with
    | some e => .error e
    | Option.none => .ok ⟨val (orderOfR ms) Option.none, val (_root_.Spec.Overrides.bool ms "allow_fallbacks" true) true,
        val (sortBy ms) Option.none, (val (maxPricesR ms) (Option.none, Option.none)).1,
        (val (maxPricesR ms) (Option.none, Option.none)).2, val (_root_.Spec.Overrides.bool ms "require_parameters" false) false,
        val (deny ms) false⟩
  | some _ => bad "provider" "a provider member that is not an object"

theorem readR_eq : @_root_.Spec.Overrides.readR = @_root_.Spec.Overrides.read := by
  first
  | (delta _root_.Spec.Overrides.readR; (try simp only [Spec.Json.Members.toListR_eq, Spec.Overrides.maxPricesR_eq, Spec.Overrides.orderOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Overrides.readR _root_.Spec.Overrides.read; (try simp only [Spec.Json.Members.toListR_eq, Spec.Overrides.maxPricesR_eq, Spec.Overrides.orderOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Overrides.readR _root_.Spec.Overrides.readR._f _root_.Spec.Overrides.read _root_.Spec.Overrides.read._f; (try simp only [Spec.Json.Members.toListR_eq, Spec.Overrides.maxPricesR_eq, Spec.Overrides.orderOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Overrides.readR _root_.Spec.Overrides.readR._unary _root_.Spec.Overrides.read _root_.Spec.Overrides.read._unary; (try simp only [Spec.Json.Members.toListR_eq, Spec.Overrides.maxPricesR_eq, Spec.Overrides.orderOfR_eq]); (try rfl); done)

end Overrides

def RouteError.replyR (e : RouteError) : HttpReply :=
  match e with
  | .exhausted _ last => Client.errorReplyR last
  | _ =>
    let (status, type, rule) := e.shown
    let param := match e with
      | .invalidRequest p _ => Json.str p
      | .overrideNotAllowed f => .str ("provider." ++ f)
      | _ => .null
    ⟨status, Client.json, Json.objOfR [("error", Json.objOfR [("message", .str rule), ("type", .str type),
      ("code", .null), ("param", param),
      ("provant", Json.objOfR [("origin", .str "gateway"), ("rule", .str rule), ("retryable", .bool (status = 429))])])]⟩

theorem RouteError.replyR_eq : @_root_.Spec.RouteError.replyR = @_root_.Spec.RouteError.reply := by
  first
  | (delta _root_.Spec.RouteError.replyR; (try simp only [Spec.Client.errorReplyR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.RouteError.replyR _root_.Spec.RouteError.reply; (try simp only [Spec.Client.errorReplyR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.RouteError.replyR _root_.Spec.RouteError.replyR._f _root_.Spec.RouteError.reply _root_.Spec.RouteError.reply._f; (try simp only [Spec.Client.errorReplyR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.RouteError.replyR _root_.Spec.RouteError.replyR._unary _root_.Spec.RouteError.reply _root_.Spec.RouteError.reply._unary; (try simp only [Spec.Client.errorReplyR_eq, Spec.Json.objOfR_eq]); (try rfl); done)

def Decision.refuseR (e : RouteError) : Decision := .fail e e.replyR

theorem Decision.refuseR_eq : @_root_.Spec.Decision.refuseR = @_root_.Spec.Decision.refuse := by
  first
  | (delta _root_.Spec.Decision.refuseR; (try simp only [Spec.RouteError.replyR_eq]); (try rfl); done)
  | (delta _root_.Spec.Decision.refuseR _root_.Spec.Decision.refuse; (try simp only [Spec.RouteError.replyR_eq]); (try rfl); done)
  | (delta _root_.Spec.Decision.refuseR _root_.Spec.Decision.refuseR._f _root_.Spec.Decision.refuse _root_.Spec.Decision.refuse._f; (try simp only [Spec.RouteError.replyR_eq]); (try rfl); done)
  | (delta _root_.Spec.Decision.refuseR _root_.Spec.Decision.refuseR._unary _root_.Spec.Decision.refuse _root_.Spec.Decision.refuse._unary; (try simp only [Spec.RouteError.replyR_eq]); (try rfl); done)

def RouteQuery.knowBR (B : Scope → String → BudgetTest → Bool) (q : RouteQuery) (k : KeyCfg) (ov : Overrides)
    (feat : Json → Features := featuresR) : Know :=
  ⟨q.config, feat q.request, ov, k, q.classifier, q.health, q.now, B⟩

theorem RouteQuery.knowBR_eq : @_root_.Spec.RouteQuery.knowBR = @_root_.Spec.RouteQuery.knowB := by
  first
  | (delta _root_.Spec.RouteQuery.knowBR; (try simp only [Spec.featuresR_eq]); (try rfl); done)
  | (delta _root_.Spec.RouteQuery.knowBR _root_.Spec.RouteQuery.knowB; (try simp only [Spec.featuresR_eq]); (try rfl); done)
  | (delta _root_.Spec.RouteQuery.knowBR _root_.Spec.RouteQuery.knowBR._f _root_.Spec.RouteQuery.knowB _root_.Spec.RouteQuery.knowB._f; (try simp only [Spec.featuresR_eq]); (try rfl); done)
  | (delta _root_.Spec.RouteQuery.knowBR _root_.Spec.RouteQuery.knowBR._unary _root_.Spec.RouteQuery.knowB _root_.Spec.RouteQuery.knowB._unary; (try simp only [Spec.featuresR_eq]); (try rfl); done)

def RouteQuery.knowR (q : RouteQuery) (k : KeyCfg) (ov : Overrides) : Know := q.knowBR noBudget k ov

theorem RouteQuery.knowR_eq : @_root_.Spec.RouteQuery.knowR = @_root_.Spec.RouteQuery.know := by
  first
  | (delta _root_.Spec.RouteQuery.knowR; (try simp only [Spec.RouteQuery.knowBR_eq, Spec.featuresR_eq]); (try rfl); done)
  | (delta _root_.Spec.RouteQuery.knowR _root_.Spec.RouteQuery.know; (try simp only [Spec.RouteQuery.knowBR_eq, Spec.featuresR_eq]); (try rfl); done)
  | (delta _root_.Spec.RouteQuery.knowR _root_.Spec.RouteQuery.knowR._f _root_.Spec.RouteQuery.know _root_.Spec.RouteQuery.know._f; (try simp only [Spec.RouteQuery.knowBR_eq, Spec.featuresR_eq]); (try rfl); done)
  | (delta _root_.Spec.RouteQuery.knowR _root_.Spec.RouteQuery.knowR._unary _root_.Spec.RouteQuery.know _root_.Spec.RouteQuery.know._unary; (try simp only [Spec.RouteQuery.knowBR_eq, Spec.featuresR_eq]); (try rfl); done)

def RouteQuery.stateForR (q : RouteQuery) (rc : RouteCfg) (d : String) (feat : Json → Features := featuresR) : String :=
  RouteState.signR q.secret ⟨rc.name, d, (feat q.request).toolLoop⟩

theorem RouteQuery.stateForR_eq : @_root_.Spec.RouteQuery.stateForR = @_root_.Spec.RouteQuery.stateFor := by
  first
  | (delta _root_.Spec.RouteQuery.stateForR; (try simp only [Spec.RouteState.signR_eq, Spec.featuresR_eq]); (try rfl); done)
  | (delta _root_.Spec.RouteQuery.stateForR _root_.Spec.RouteQuery.stateFor; (try simp only [Spec.RouteState.signR_eq, Spec.featuresR_eq]); (try rfl); done)
  | (delta _root_.Spec.RouteQuery.stateForR _root_.Spec.RouteQuery.stateForR._f _root_.Spec.RouteQuery.stateFor _root_.Spec.RouteQuery.stateFor._f; (try simp only [Spec.RouteState.signR_eq, Spec.featuresR_eq]); (try rfl); done)
  | (delta _root_.Spec.RouteQuery.stateForR _root_.Spec.RouteQuery.stateForR._unary _root_.Spec.RouteQuery.stateFor _root_.Spec.RouteQuery.stateFor._unary; (try simp only [Spec.RouteState.signR_eq, Spec.featuresR_eq]); (try rfl); done)

def toTargetR (q : RouteQuery) (rc : RouteCfg) (mk : Target → String → Decision) (d : String)
    (feat : Json → Features := featuresR) : Decision :=
  match q.config.target? d with
  | some t => mk t (q.stateForR rc d feat)
  | none => Decision.refuseR (.noTarget [⟨d, .notInOrder⟩])

theorem toTargetR_eq : @_root_.Spec.toTargetR = @_root_.Spec.toTarget := by
  first
  | (delta _root_.Spec.toTargetR; (try simp only [Spec.Decision.refuseR_eq, Spec.RouteQuery.stateForR_eq, Spec.featuresR_eq]); (try rfl); done)
  | (delta _root_.Spec.toTargetR _root_.Spec.toTarget; (try simp only [Spec.Decision.refuseR_eq, Spec.RouteQuery.stateForR_eq, Spec.featuresR_eq]); (try rfl); done)
  | (delta _root_.Spec.toTargetR _root_.Spec.toTargetR._f _root_.Spec.toTarget _root_.Spec.toTarget._f; (try simp only [Spec.Decision.refuseR_eq, Spec.RouteQuery.stateForR_eq, Spec.featuresR_eq]); (try rfl); done)
  | (delta _root_.Spec.toTargetR _root_.Spec.toTargetR._unary _root_.Spec.toTarget _root_.Spec.toTarget._unary; (try simp only [Spec.Decision.refuseR_eq, Spec.RouteQuery.stateForR_eq, Spec.featuresR_eq]); (try rfl); done)

def RouteQuery.keptR (q : RouteQuery) (rc : RouteCfg) (feat : Json → Features := featuresR) : Option String :=
  let ls := (leaves (q.config.tree rc)).eraseDups
  (((carriedStateR q.request).bind (readStateR q.secret)).filter
    fun s => s.route == rc.name && ls.contains s.current).bind fun s =>
      if keeps rc.stick (feat q.request).turnBoundary then some s.current else none

theorem RouteQuery.keptR_eq : @_root_.Spec.RouteQuery.keptR = @_root_.Spec.RouteQuery.kept := by
  first
  | (delta _root_.Spec.RouteQuery.keptR; (try simp only [Spec.carriedStateR_eq, Spec.featuresR_eq, Spec.readStateR_eq]); (try rfl); done)
  | (delta _root_.Spec.RouteQuery.keptR _root_.Spec.RouteQuery.kept; (try simp only [Spec.carriedStateR_eq, Spec.featuresR_eq, Spec.readStateR_eq]); (try rfl); done)
  | (delta _root_.Spec.RouteQuery.keptR _root_.Spec.RouteQuery.keptR._f _root_.Spec.RouteQuery.kept _root_.Spec.RouteQuery.kept._f; (try simp only [Spec.carriedStateR_eq, Spec.featuresR_eq, Spec.readStateR_eq]); (try rfl); done)
  | (delta _root_.Spec.RouteQuery.keptR _root_.Spec.RouteQuery.keptR._unary _root_.Spec.RouteQuery.kept _root_.Spec.RouteQuery.kept._unary; (try simp only [Spec.carriedStateR_eq, Spec.featuresR_eq, Spec.readStateR_eq]); (try rfl); done)

def decideRouteBR (B : Scope → String → BudgetTest → Bool) (q : RouteQuery) (k : KeyCfg) (rc : RouteCfg) (ov : Overrides)
    (feat : Json → Features := featuresR) : Decision :=
  let K := q.knowBR B k ov feat
  let tree := q.config.tree rc
  let ls := (leaves tree).eraseDups
  match q.attempts.getLast? with
  | none =>
    match (q.keptR rc feat).filter fun d => (K.reason d).isNone with
    | some d => toTargetR q rc .send d feat
    | none =>
      match K.fresh (K.admits q.failed) q.u tree with
      | some d => toTargetR q rc .send d feat
      | none => .refuse (.noTarget (ls.filterMap fun d => (K.reason d).map (⟨d, ·⟩)))
  | some a =>
    if rc.on.contains a.error.cls.name then
      if !ov.allowFallbacks then .refuse (.exhausted q.attempts.length a.error)
      else match K.fresh (K.admits q.failed) q.u tree with
        | some d => toTargetR q rc (.next a.deployment) d feat
        | none => .refuse (.exhausted q.attempts.length a.error)
    else if a.error.retryable && (q.failed.count a.deployment ≤ rc.retries)
        && ls.contains a.deployment && (K.reason a.deployment).isNone then toTargetR q rc .retry a.deployment feat
    else .refuse (.exhausted q.attempts.length a.error)

theorem decideRouteBR_eq : @_root_.Spec.decideRouteBR = @_root_.Spec.decideRouteB := by
  first
  | (delta _root_.Spec.decideRouteBR; (try simp only [Spec.Decision.refuseR_eq, Spec.RouteQuery.keptR_eq, Spec.RouteQuery.knowBR_eq, Spec.featuresR_eq, Spec.toTargetR_eq]); (try rfl); done)
  | (delta _root_.Spec.decideRouteBR _root_.Spec.decideRouteB; (try simp only [Spec.Decision.refuseR_eq, Spec.RouteQuery.keptR_eq, Spec.RouteQuery.knowBR_eq, Spec.featuresR_eq, Spec.toTargetR_eq]); (try rfl); done)
  | (delta _root_.Spec.decideRouteBR _root_.Spec.decideRouteBR._f _root_.Spec.decideRouteB _root_.Spec.decideRouteB._f; (try simp only [Spec.Decision.refuseR_eq, Spec.RouteQuery.keptR_eq, Spec.RouteQuery.knowBR_eq, Spec.featuresR_eq, Spec.toTargetR_eq]); (try rfl); done)
  | (delta _root_.Spec.decideRouteBR _root_.Spec.decideRouteBR._unary _root_.Spec.decideRouteB _root_.Spec.decideRouteB._unary; (try simp only [Spec.Decision.refuseR_eq, Spec.RouteQuery.keptR_eq, Spec.RouteQuery.knowBR_eq, Spec.featuresR_eq, Spec.toTargetR_eq]); (try rfl); done)

def decideRouteR (q : RouteQuery) (k : KeyCfg) (rc : RouteCfg) (ov : Overrides) : Decision :=
  decideRouteBR noBudget q k rc ov

theorem decideRouteR_eq : @_root_.Spec.decideRouteR = @_root_.Spec.decideRoute := by
  first
  | (delta _root_.Spec.decideRouteR; (try simp only [Spec.decideRouteBR_eq, Spec.featuresR_eq]); (try rfl); done)
  | (delta _root_.Spec.decideRouteR _root_.Spec.decideRoute; (try simp only [Spec.decideRouteBR_eq, Spec.featuresR_eq]); (try rfl); done)
  | (delta _root_.Spec.decideRouteR _root_.Spec.decideRouteR._f _root_.Spec.decideRoute _root_.Spec.decideRoute._f; (try simp only [Spec.decideRouteBR_eq, Spec.featuresR_eq]); (try rfl); done)
  | (delta _root_.Spec.decideRouteR _root_.Spec.decideRouteR._unary _root_.Spec.decideRoute _root_.Spec.decideRoute._unary; (try simp only [Spec.decideRouteBR_eq, Spec.featuresR_eq]); (try rfl); done)

def decideBR (B : Scope → String → BudgetTest → Bool) (q : RouteQuery) (feat : Json → Features := featuresR) : Decision :=
  let c := q.config
  match c.key? q.key with
  | none => .refuse (.unknownKey q.key)
  | some k =>
    match k.expires with
    | some t => if t ≤ q.now then .refuse (.keyExpired t) else decideKey q k feat
    | none => decideKey q k feat
where
  decideKey (q : RouteQuery) (k : KeyCfg) (feat : Json → Features) : Decision :=
    match q.request.getStr "model" with
    | none => .refuse (.invalidRequest "model" "a request that names no route")
    | some r =>
      match q.config.route? r with
      | none => .refuse (.unknownRoute r)
      | some rc =>
        if !k.routes.contains r then .refuse (.routeNotAllowed r) else
        match Overrides.readR q.config.overrides (q.request.field? "provider") with
        | .error e => .refuse e
        | .ok ov =>
          match k.budget with
          | some b => if Ratio.le b.usd q.meter.spent then .refuse (.budgetExceeded q.meter.spent b.usd)
                      else limits q k rc ov feat
          | none => limits q k rc ov feat
  limits (q : RouteQuery) (k : KeyCfg) (rc : RouteCfg) (ov : Overrides) (feat : Json → Features) : Decision :=
    if k.rpm.any (· ≤ q.meter.requests) then .refuse (.keyRpmExceeded (k.rpm.getD 0))
    else if k.tpm.any (· ≤ q.meter.tokens) then .refuse (.keyTpmExceeded (k.tpm.getD 0))
    else decideRouteBR B q k rc ov feat

theorem decideBR.limits_eq : @_root_.Spec.decideBR.limits = @_root_.Spec.decideB.limits := by
  first
  | (delta _root_.Spec.decideBR.limits; (try simp only [Spec.Decision.refuseR_eq, Spec.Overrides.readR_eq, Spec.decideRouteBR_eq, Spec.featuresR_eq]); (try rfl); done)
  | (delta _root_.Spec.decideBR.limits _root_.Spec.decideB.limits; (try simp only [Spec.Decision.refuseR_eq, Spec.Overrides.readR_eq, Spec.decideRouteBR_eq, Spec.featuresR_eq]); (try rfl); done)
  | (delta _root_.Spec.decideBR.limits _root_.Spec.decideBR.limits._f _root_.Spec.decideB.limits _root_.Spec.decideB.limits._f; (try simp only [Spec.Decision.refuseR_eq, Spec.Overrides.readR_eq, Spec.decideRouteBR_eq, Spec.featuresR_eq]); (try rfl); done)
  | (delta _root_.Spec.decideBR.limits _root_.Spec.decideBR.limits._unary _root_.Spec.decideB.limits _root_.Spec.decideB.limits._unary; (try simp only [Spec.Decision.refuseR_eq, Spec.Overrides.readR_eq, Spec.decideRouteBR_eq, Spec.featuresR_eq]); (try rfl); done)

theorem decideBR.decideKey_eq : @_root_.Spec.decideBR.decideKey = @_root_.Spec.decideB.decideKey := by
  first
  | (delta _root_.Spec.decideBR.decideKey; (try simp only [Spec.Decision.refuseR_eq, Spec.Overrides.readR_eq, Spec.decideBR.limits_eq, Spec.decideRouteBR_eq, Spec.featuresR_eq]); (try rfl); done)
  | (delta _root_.Spec.decideBR.decideKey _root_.Spec.decideB.decideKey; (try simp only [Spec.Decision.refuseR_eq, Spec.Overrides.readR_eq, Spec.decideBR.limits_eq, Spec.decideRouteBR_eq, Spec.featuresR_eq]); (try rfl); done)
  | (delta _root_.Spec.decideBR.decideKey _root_.Spec.decideBR.decideKey._f _root_.Spec.decideB.decideKey _root_.Spec.decideB.decideKey._f; (try simp only [Spec.Decision.refuseR_eq, Spec.Overrides.readR_eq, Spec.decideBR.limits_eq, Spec.decideRouteBR_eq, Spec.featuresR_eq]); (try rfl); done)
  | (delta _root_.Spec.decideBR.decideKey _root_.Spec.decideBR.decideKey._unary _root_.Spec.decideB.decideKey _root_.Spec.decideB.decideKey._unary; (try simp only [Spec.Decision.refuseR_eq, Spec.Overrides.readR_eq, Spec.decideBR.limits_eq, Spec.decideRouteBR_eq, Spec.featuresR_eq]); (try rfl); done)

theorem decideBR_eq : @_root_.Spec.decideBR = @_root_.Spec.decideB := by
  first
  | (delta _root_.Spec.decideBR; (try simp only [Spec.Decision.refuseR_eq, Spec.Overrides.readR_eq, Spec.decideBR.decideKey_eq, Spec.decideBR.limits_eq, Spec.decideRouteBR_eq, Spec.featuresR_eq]); (try rfl); done)
  | (delta _root_.Spec.decideBR _root_.Spec.decideB; (try simp only [Spec.Decision.refuseR_eq, Spec.Overrides.readR_eq, Spec.decideBR.decideKey_eq, Spec.decideBR.limits_eq, Spec.decideRouteBR_eq, Spec.featuresR_eq]); (try rfl); done)
  | (delta _root_.Spec.decideBR _root_.Spec.decideBR._f _root_.Spec.decideB _root_.Spec.decideB._f; (try simp only [Spec.Decision.refuseR_eq, Spec.Overrides.readR_eq, Spec.decideBR.decideKey_eq, Spec.decideBR.limits_eq, Spec.decideRouteBR_eq, Spec.featuresR_eq]); (try rfl); done)
  | (delta _root_.Spec.decideBR _root_.Spec.decideBR._unary _root_.Spec.decideB _root_.Spec.decideB._unary; (try simp only [Spec.Decision.refuseR_eq, Spec.Overrides.readR_eq, Spec.decideBR.decideKey_eq, Spec.decideBR.limits_eq, Spec.decideRouteBR_eq, Spec.featuresR_eq]); (try rfl); done)

def decideR (q : RouteQuery) : Decision := decideBR noBudget q

theorem decideR_eq : @_root_.Spec.decideR = @_root_.Spec.decide := by
  first
  | (delta _root_.Spec.decideR; (try simp only [Spec.decideBR_eq, Spec.featuresR_eq]); (try rfl); done)
  | (delta _root_.Spec.decideR _root_.Spec.decide; (try simp only [Spec.decideBR_eq, Spec.featuresR_eq]); (try rfl); done)
  | (delta _root_.Spec.decideR _root_.Spec.decideR._f _root_.Spec.decide _root_.Spec.decide._f; (try simp only [Spec.decideBR_eq, Spec.featuresR_eq]); (try rfl); done)
  | (delta _root_.Spec.decideR _root_.Spec.decideR._unary _root_.Spec.decide _root_.Spec.decide._unary; (try simp only [Spec.decideBR_eq, Spec.featuresR_eq]); (try rfl); done)

def routeObsR (q : RouteQuery) : Obs :=
  match q.config.checkR with
  | some e => .invalidConfig e
  | none => .routed (decideR q)

theorem routeObsR_eq : @_root_.Spec.routeObsR = @_root_.Spec.routeObs := by
  first
  | (delta _root_.Spec.routeObsR; (try simp only [Spec.Config.checkR_eq, Spec.decideR_eq]); (try rfl); done)
  | (delta _root_.Spec.routeObsR _root_.Spec.routeObs; (try simp only [Spec.Config.checkR_eq, Spec.decideR_eq]); (try rfl); done)
  | (delta _root_.Spec.routeObsR _root_.Spec.routeObsR._f _root_.Spec.routeObs _root_.Spec.routeObs._f; (try simp only [Spec.Config.checkR_eq, Spec.decideR_eq]); (try rfl); done)
  | (delta _root_.Spec.routeObsR _root_.Spec.routeObsR._unary _root_.Spec.routeObs _root_.Spec.routeObs._unary; (try simp only [Spec.Config.checkR_eq, Spec.decideR_eq]); (try rfl); done)

end Spec
