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
import Impl.Mirror.Usage
import Impl.Prim.Lenient
import Impl.Mirror.Client
import Impl.Prim.Client
import Impl.Mirror.ClientB
import Impl.Mirror.Router

/-
Impl.Mirror.Billing: the definitions of Spec.Billing that reach a recursion whose depth grows with
the input, written again on loops. Each `f` is here as `fR`, which calls the R versions (the loops
themselves are in Impl/Prim and Impl/PrimI), and `fR_eq : @fR = @f` proves the two equal. Maintained
by hand: a change of `f` needs the same change here, and the proof fails until it is made.
-/

namespace Spec

namespace Billing

def _root_.Spec.BillingRefusal.replyR (r : BillingRefusal) : HttpReply :=
  let (status, type, code, rule, lim, reset) := r.shown
  ⟨status, Client.json, Json.objOfR [("error", Json.objOfR [("message", .str rule), ("type", .str type),
    ("code", .str code), ("param", .null),
    ("provant", Json.objOfR [("origin", .str "gateway"), ("rule", .str rule), ("retryable", .bool (status = 429)),
      ("limit", lim), ("resets_at", reset)])])]⟩

theorem _root_.Spec.BillingRefusal.replyR_eq : @_root_.Spec.BillingRefusal.replyR = @_root_.Spec.BillingRefusal.reply := by
  first
  | (delta _root_.Spec.BillingRefusal.replyR; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.BillingRefusal.replyR _root_.Spec.BillingRefusal.reply; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.BillingRefusal.replyR _root_.Spec.BillingRefusal.replyR._f _root_.Spec.BillingRefusal.reply _root_.Spec.BillingRefusal.reply._f; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.BillingRefusal.replyR _root_.Spec.BillingRefusal.replyR._unary _root_.Spec.BillingRefusal.reply _root_.Spec.BillingRefusal.reply._unary; (try simp only [Spec.Json.objOfR_eq]); (try rfl); done)

def admitCheckedR (c0 : Config) (q : RouteQuery) (bq : BillingQuery) (feat : Json → Features := featuresR) : Obs :=
  let b := bq.billing
  let refuse := fun (r : BillingRefusal) => Obs.billingRefused r r.replyR
  match who b bq.user with
  | .error r => refuse r
  | .ok w =>
    let route := q.request.getStr "model"
    if w.user.frozen then refuse (.frozen .user w.user.id) else
    match w.account.filter (·.frozen) with
    | some a => refuse (.frozen .account a.id)
    | none =>
    match route, w.plan.routes with
    | some r, some rs => if !rs.contains r then refuse (.routeNotInPlan r w.plan.name) else admitRest c0 q bq w feat
    | _, _ => admitRest c0 q bq w feat
where
  admitRest (c0 : Config) (q : RouteQuery) (bq : BillingQuery) (w : Who) (feat : Json → Features) : Obs :=
    let refuse := fun (r : BillingRefusal) => Obs.billingRefused r r.replyR
    match q.request.getStr "model", w.keyRoutes with
    | some r, some rs => if !rs.contains r then refuse (.routeNotInKey r) else admitMoney c0 q bq w feat
    | _, _ => admitMoney c0 q bq w feat
  admitMoney (c0 : Config) (q : RouteQuery) (bq : BillingQuery) (w : Who) (feat : Json → Features) : Obs :=
    let refuse := fun (r : BillingRefusal) => Obs.billingRefused r r.replyR
    if w.rpm.any (· ≤ bq.requests) then refuse (.rpmReached (w.rpm.getD 0) (q.now + 60)) else
    if w.tpm.any (· ≤ bq.tokens) then refuse (.tpmReached (w.tpm.getD 0) (q.now + 60)) else
    if !w.windowed q.now then refuse (.unknownUser w.user.id) else
    let ws := w.statuses bq.counters q.now
    let B := fun sc l t => routeHas c0 q.request readsBudget && budgetOf ws sc l t
    let d := decideBR B q feat
    match ws.find? fun s => s.reached && !((sentTo d).isSome && routeHas c0 q.request (readsLimit s.scope s.limit)) with
    | some s => refuse (.limitReached s)
    | none =>
      let owner := match w.user.account with
        | some a => (Scope.account, a)
        | none => (Scope.user, w.user.id)
      if w.plan.prepaid && !positive bq.balance w.plan.overdraft then
        refuse (.balanceExhausted owner.1 owner.2 ((bq.balance.filter (·.den != 0)).getD ⟨0, 1⟩) w.plan.overdraft)
      else .admitted w.user.id d ws

theorem admitCheckedR.admitMoney_eq : @_root_.Spec.Billing.admitCheckedR.admitMoney = @_root_.Spec.Billing.admitChecked.admitMoney := by
  first
  | (delta _root_.Spec.Billing.admitCheckedR.admitMoney; (try simp only [Spec.BillingRefusal.replyR_eq, Spec.decideBR_eq, Spec.featuresR_eq]); (try rfl); done)
  | (delta _root_.Spec.Billing.admitCheckedR.admitMoney _root_.Spec.Billing.admitChecked.admitMoney; (try simp only [Spec.BillingRefusal.replyR_eq, Spec.decideBR_eq, Spec.featuresR_eq]); (try rfl); done)
  | (delta _root_.Spec.Billing.admitCheckedR.admitMoney _root_.Spec.Billing.admitCheckedR.admitMoney._f _root_.Spec.Billing.admitChecked.admitMoney _root_.Spec.Billing.admitChecked.admitMoney._f; (try simp only [Spec.BillingRefusal.replyR_eq, Spec.decideBR_eq, Spec.featuresR_eq]); (try rfl); done)
  | (delta _root_.Spec.Billing.admitCheckedR.admitMoney _root_.Spec.Billing.admitCheckedR.admitMoney._unary _root_.Spec.Billing.admitChecked.admitMoney _root_.Spec.Billing.admitChecked.admitMoney._unary; (try simp only [Spec.BillingRefusal.replyR_eq, Spec.decideBR_eq, Spec.featuresR_eq]); (try rfl); done)

theorem admitCheckedR.admitRest_eq : @_root_.Spec.Billing.admitCheckedR.admitRest = @_root_.Spec.Billing.admitChecked.admitRest := by
  first
  | (delta _root_.Spec.Billing.admitCheckedR.admitRest; (try simp only [Spec.Billing.admitCheckedR.admitMoney_eq, Spec.BillingRefusal.replyR_eq, Spec.decideBR_eq, Spec.featuresR_eq]); (try rfl); done)
  | (delta _root_.Spec.Billing.admitCheckedR.admitRest _root_.Spec.Billing.admitChecked.admitRest; (try simp only [Spec.Billing.admitCheckedR.admitMoney_eq, Spec.BillingRefusal.replyR_eq, Spec.decideBR_eq, Spec.featuresR_eq]); (try rfl); done)
  | (delta _root_.Spec.Billing.admitCheckedR.admitRest _root_.Spec.Billing.admitCheckedR.admitRest._f _root_.Spec.Billing.admitChecked.admitRest _root_.Spec.Billing.admitChecked.admitRest._f; (try simp only [Spec.Billing.admitCheckedR.admitMoney_eq, Spec.BillingRefusal.replyR_eq, Spec.decideBR_eq, Spec.featuresR_eq]); (try rfl); done)
  | (delta _root_.Spec.Billing.admitCheckedR.admitRest _root_.Spec.Billing.admitCheckedR.admitRest._unary _root_.Spec.Billing.admitChecked.admitRest _root_.Spec.Billing.admitChecked.admitRest._unary; (try simp only [Spec.Billing.admitCheckedR.admitMoney_eq, Spec.BillingRefusal.replyR_eq, Spec.decideBR_eq, Spec.featuresR_eq]); (try rfl); done)

theorem admitCheckedR_eq : @_root_.Spec.Billing.admitCheckedR = @_root_.Spec.Billing.admitChecked := by
  first
  | (delta _root_.Spec.Billing.admitCheckedR; (try simp only [Spec.Billing.admitCheckedR.admitMoney_eq, Spec.Billing.admitCheckedR.admitRest_eq, Spec.BillingRefusal.replyR_eq, Spec.decideBR_eq, Spec.featuresR_eq]); (try rfl); done)
  | (delta _root_.Spec.Billing.admitCheckedR _root_.Spec.Billing.admitChecked; (try simp only [Spec.Billing.admitCheckedR.admitMoney_eq, Spec.Billing.admitCheckedR.admitRest_eq, Spec.BillingRefusal.replyR_eq, Spec.decideBR_eq, Spec.featuresR_eq]); (try rfl); done)
  | (delta _root_.Spec.Billing.admitCheckedR _root_.Spec.Billing.admitCheckedR._f _root_.Spec.Billing.admitChecked _root_.Spec.Billing.admitChecked._f; (try simp only [Spec.Billing.admitCheckedR.admitMoney_eq, Spec.Billing.admitCheckedR.admitRest_eq, Spec.BillingRefusal.replyR_eq, Spec.decideBR_eq, Spec.featuresR_eq]); (try rfl); done)
  | (delta _root_.Spec.Billing.admitCheckedR _root_.Spec.Billing.admitCheckedR._unary _root_.Spec.Billing.admitChecked _root_.Spec.Billing.admitChecked._unary; (try simp only [Spec.Billing.admitCheckedR.admitMoney_eq, Spec.Billing.admitCheckedR.admitRest_eq, Spec.BillingRefusal.replyR_eq, Spec.decideBR_eq, Spec.featuresR_eq]); (try rfl); done)

def admitObsR (q : RouteQuery) (bq : BillingQuery) (feat : Json → Features := featuresR) : Obs :=
  let c := q.config
  let q := { q with config := q.config.basis, random := q.random % 4294967296 }
  match q.config.checkR with
  | some e => .invalidConfig e
  | none =>
    match check q.config bq.billing with
    | some e => .invalidBilling e
    | none => admitCheckedR c q bq feat

theorem admitObsR_eq : @_root_.Spec.Billing.admitObsR = @_root_.Spec.Billing.admitObs := by
  first
  | (delta _root_.Spec.Billing.admitObsR; (try simp only [Spec.Billing.admitCheckedR_eq, Spec.Config.checkR_eq, Spec.featuresR_eq]); (try rfl); done)
  | (delta _root_.Spec.Billing.admitObsR _root_.Spec.Billing.admitObs; (try simp only [Spec.Billing.admitCheckedR_eq, Spec.Config.checkR_eq, Spec.featuresR_eq]); (try rfl); done)
  | (delta _root_.Spec.Billing.admitObsR _root_.Spec.Billing.admitObsR._f _root_.Spec.Billing.admitObs _root_.Spec.Billing.admitObs._f; (try simp only [Spec.Billing.admitCheckedR_eq, Spec.Config.checkR_eq, Spec.featuresR_eq]); (try rfl); done)
  | (delta _root_.Spec.Billing.admitObsR _root_.Spec.Billing.admitObsR._unary _root_.Spec.Billing.admitObs _root_.Spec.Billing.admitObs._unary; (try simp only [Spec.Billing.admitCheckedR_eq, Spec.Config.checkR_eq, Spec.featuresR_eq]); (try rfl); done)

def answerBodyR (m : Module) : NativeResponse → Except UsageError Json
  | .body b => .ok b
  | .stream s =>
    match (wireR m).events m (joined s) with
    | .error (.native _ _) => .error .noAnswer
    | .error _ => .error .notReported
    | .ok evs =>
      match (wireR m).assemble m evs with
      | .error (.native _ _) => .error .noAnswer
      | .error _ => .error .notReported
      | .ok b => .ok b
  | .failed _ | .transport _ => .error .noAnswer

theorem answerBodyR_eq : @_root_.Spec.Billing.answerBodyR = @_root_.Spec.Billing.answerBody := by
  first
  | (delta _root_.Spec.Billing.answerBodyR; (try simp only [Spec.wireR_eq]); (try rfl); done)
  | (delta _root_.Spec.Billing.answerBodyR _root_.Spec.Billing.answerBody; (try simp only [Spec.wireR_eq]); (try rfl); done)
  | (delta _root_.Spec.Billing.answerBodyR _root_.Spec.Billing.answerBodyR._f _root_.Spec.Billing.answerBody _root_.Spec.Billing.answerBody._f; (try simp only [Spec.wireR_eq]); (try rfl); done)
  | (delta _root_.Spec.Billing.answerBodyR _root_.Spec.Billing.answerBodyR._unary _root_.Spec.Billing.answerBody _root_.Spec.Billing.answerBody._unary; (try simp only [Spec.wireR_eq]); (try rfl); done)

def imagesR (m : Module) (b : Json) : Nat :=
  match m with
  | .gemini _ =>
    (((b.getArrR "candidates").getD []).flatMap fun c => ((c.field? "content").bind (·.getArrR "parts")).getD []).countP
      fun p => (((p.field? "inlineData").bind (·.getStr "mimeType")).map (·.startsWith "image/")).getD false
  | .responses _ => ((b.getArrR "output").getD []).countP fun o => o.getStr "type" == some "image_generation_call"
  | _ => 0

theorem imagesR_eq : @_root_.Spec.Billing.imagesR = @_root_.Spec.Billing.images := by
  first
  | (delta _root_.Spec.Billing.imagesR; (try simp only [Spec.Json.getArrR_eq]); (try rfl); done)
  | (delta _root_.Spec.Billing.imagesR _root_.Spec.Billing.images; (try simp only [Spec.Json.getArrR_eq]); (try rfl); done)
  | (delta _root_.Spec.Billing.imagesR _root_.Spec.Billing.imagesR._f _root_.Spec.Billing.images _root_.Spec.Billing.images._f; (try simp only [Spec.Json.getArrR_eq]); (try rfl); done)
  | (delta _root_.Spec.Billing.imagesR _root_.Spec.Billing.imagesR._unary _root_.Spec.Billing.images _root_.Spec.Billing.images._unary; (try simp only [Spec.Json.getArrR_eq]); (try rfl); done)

def isEmbeddingsR (m : Module) (r : NativeResponse) : Bool :=
  match answerBodyR m r with
  | .ok b => (Usage.embeddingsTokensR b).isSome
  | .error _ => false

theorem isEmbeddingsR_eq : @_root_.Spec.Billing.isEmbeddingsR = @_root_.Spec.Billing.isEmbeddings := by
  first
  | (delta _root_.Spec.Billing.isEmbeddingsR; (try simp only [Spec.Billing.answerBodyR_eq, Spec.Usage.embeddingsTokensR_eq]); (try rfl); done)
  | (delta _root_.Spec.Billing.isEmbeddingsR _root_.Spec.Billing.isEmbeddings; (try simp only [Spec.Billing.answerBodyR_eq, Spec.Usage.embeddingsTokensR_eq]); (try rfl); done)
  | (delta _root_.Spec.Billing.isEmbeddingsR _root_.Spec.Billing.isEmbeddingsR._f _root_.Spec.Billing.isEmbeddings _root_.Spec.Billing.isEmbeddings._f; (try simp only [Spec.Billing.answerBodyR_eq, Spec.Usage.embeddingsTokensR_eq]); (try rfl); done)
  | (delta _root_.Spec.Billing.isEmbeddingsR _root_.Spec.Billing.isEmbeddingsR._unary _root_.Spec.Billing.isEmbeddings _root_.Spec.Billing.isEmbeddings._unary; (try simp only [Spec.Billing.answerBodyR_eq, Spec.Usage.embeddingsTokensR_eq]); (try rfl); done)

end Billing

end Spec
