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
import Impl.Mirror.Billing
import Impl.Prim.Billing
import Impl.Mirror.BillingB
import Impl.Prim.Ledger

/-
Impl.Mirror.LedgerB: the definitions of Spec.Ledger that reach a recursion whose depth grows with
the input, written again on loops. Each `f` is here as `fR`, which calls the R versions (the loops
themselves are in Impl/Prim and Impl/PrimI), and `fR_eq : @fR = @f` proves the two equal. Maintained
by hand: a change of `f` needs the same change here, and the proof fails until it is made.
-/

namespace Spec

namespace Ledger

open Billing

def headersR (b : Billing) (r : ChargeRecord) (charged : Bool) (L : Ledger) : ChargeHeaders :=
  ⟨r.cost, r.charge, r.unit, charged, tightestR (recordUses b r L), r.balance.map (balAt L), r.deployment, r.user⟩

theorem headersR_eq : @_root_.Spec.Ledger.headersR = @_root_.Spec.Ledger.headers := by
  first
  | (delta _root_.Spec.Ledger.headersR; (try simp only [Spec.Ledger.tightestR_eq]); (try rfl); done)
  | (delta _root_.Spec.Ledger.headersR _root_.Spec.Ledger.headers; (try simp only [Spec.Ledger.tightestR_eq]); (try rfl); done)
  | (delta _root_.Spec.Ledger.headersR _root_.Spec.Ledger.headersR._f _root_.Spec.Ledger.headers _root_.Spec.Ledger.headers._f; (try simp only [Spec.Ledger.tightestR_eq]); (try rfl); done)
  | (delta _root_.Spec.Ledger.headersR _root_.Spec.Ledger.headersR._unary _root_.Spec.Ledger.headers _root_.Spec.Ledger.headers._unary; (try simp only [Spec.Ledger.tightestR_eq]); (try rfl); done)

def stepR (b : Billing) (s : LedgerCfg) (L : Ledger) :
    LedgerEvent → Ledger × List LedgerWrite × List Webhook × Option ChargeHeaders
  | .charged r t =>
    match recAt L r.requestId with
    | some _ => (L, [], [], some (headersR b r false L))
    | none =>
      let ws := chargeWrites b L r t
      (applyWs L ws, ws, chargeHooks b s L r t, some (headersR b r true (applyWs L ws)))
  | .balanceOp op =>
    match opAt L op.opId with
    | some _ => (L, [], [], none)
    | none =>
      let ws := [.insertOp op, .upsertBalance ⟨op.owner, norm (add (balAt L op.owner) op.amount)⟩]
      (applyWs L ws, ws, lowHook s op.opId op.owner (balAt L op.owner) (add (balAt L op.owner) op.amount) b.unit, none)
  | .refused rid user route refusal =>
    (L, [], [.requestRefused rid user route refusal.shown.1 refusal], none)

theorem stepR_eq : @_root_.Spec.Ledger.stepR = @_root_.Spec.Ledger.step := by
  first
  | (delta _root_.Spec.Ledger.stepR; (try simp only [Spec.Ledger.headersR_eq]); (try rfl); done)
  | (delta _root_.Spec.Ledger.stepR _root_.Spec.Ledger.step; (try simp only [Spec.Ledger.headersR_eq]); (try rfl); done)
  | (delta _root_.Spec.Ledger.stepR _root_.Spec.Ledger.stepR._f _root_.Spec.Ledger.step _root_.Spec.Ledger.step._f; (try simp only [Spec.Ledger.headersR_eq]); (try rfl); done)
  | (delta _root_.Spec.Ledger.stepR _root_.Spec.Ledger.stepR._unary _root_.Spec.Ledger.step _root_.Spec.Ledger.step._unary; (try simp only [Spec.Ledger.headersR_eq]); (try rfl); done)

def stepObsR (c : Config) (b : Billing) (s : LedgerCfg) (L : Ledger) (e : LedgerEvent) : Obs :=
  let c := c.basis
  match c.checkR with
  | some err => .invalidConfig err
  | none =>
    match check c b with
    | some err => .invalidBilling err
    | none =>
      match _root_.Spec.Ledger.malformed s L e with
      | some err => .ledgerError err
      | none => let (L', ws, hs, h) := stepR b s L e; .ledgerStepped L' ws hs h

theorem stepObsR_eq : @_root_.Spec.Ledger.stepObsR = @_root_.Spec.Ledger.stepObs := by
  first
  | (delta _root_.Spec.Ledger.stepObsR; (try simp only [Spec.Config.checkR_eq, Spec.Ledger.stepR_eq]); (try rfl); done)
  | (delta _root_.Spec.Ledger.stepObsR _root_.Spec.Ledger.stepObs; (try simp only [Spec.Config.checkR_eq, Spec.Ledger.stepR_eq]); (try rfl); done)
  | (delta _root_.Spec.Ledger.stepObsR _root_.Spec.Ledger.stepObsR._f _root_.Spec.Ledger.stepObs _root_.Spec.Ledger.stepObs._f; (try simp only [Spec.Config.checkR_eq, Spec.Ledger.stepR_eq]); (try rfl); done)
  | (delta _root_.Spec.Ledger.stepObsR _root_.Spec.Ledger.stepObsR._unary _root_.Spec.Ledger.stepObs _root_.Spec.Ledger.stepObs._unary; (try simp only [Spec.Config.checkR_eq, Spec.Ledger.stepR_eq]); (try rfl); done)

def viewObsR (c : Config) (b : Billing) (u : UserRef) (counters : List Counter) (bal : Option Amount) (now : Nat) : Obs :=
  let c := c.basis
  match c.checkR with
  | some err => .invalidConfig err
  | none =>
    match check c b with
    | some err => .invalidBilling err
    | none =>
      match who b u with
      | .error _ => .unknownBillingUser u
      | .ok wh =>
        if !wh.windowed now then .unknownBillingUser u else
        let ws := uses wh counters now
        .usageViewed wh.user.id ws (tightestR ws) (if wh.plan.prepaid then some (bal.getD zero) else none)

theorem viewObsR_eq : @_root_.Spec.Ledger.viewObsR = @_root_.Spec.Ledger.viewObs := by
  first
  | (delta _root_.Spec.Ledger.viewObsR; (try simp only [Spec.Config.checkR_eq, Spec.Ledger.tightestR_eq]); (try rfl); done)
  | (delta _root_.Spec.Ledger.viewObsR _root_.Spec.Ledger.viewObs; (try simp only [Spec.Config.checkR_eq, Spec.Ledger.tightestR_eq]); (try rfl); done)
  | (delta _root_.Spec.Ledger.viewObsR _root_.Spec.Ledger.viewObsR._f _root_.Spec.Ledger.viewObs _root_.Spec.Ledger.viewObs._f; (try simp only [Spec.Config.checkR_eq, Spec.Ledger.tightestR_eq]); (try rfl); done)
  | (delta _root_.Spec.Ledger.viewObsR _root_.Spec.Ledger.viewObsR._unary _root_.Spec.Ledger.viewObs _root_.Spec.Ledger.viewObs._unary; (try simp only [Spec.Config.checkR_eq, Spec.Ledger.tightestR_eq]); (try rfl); done)

end Ledger

end Spec
