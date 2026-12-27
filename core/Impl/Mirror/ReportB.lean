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
import Impl.Prim.Report

/-
Impl.Mirror.ReportB: the definitions of Spec.Report that reach a recursion whose depth grows with
the input, written again on loops. Each `f` is here as `fR`, which calls the R versions (the loops
themselves are in Impl/Prim and Impl/PrimI), and `fR_eq : @fR = @f` proves the two equal. Maintained
by hand: a change of `f` needs the same change here, and the proof fails until it is made.
-/

namespace Spec

namespace Report

def sortUniqR {α : Type} [DecidableEq α] (lt : α → α → Bool) (xs : List α) : List α :=
  xs.foldr (insertUniqR lt) []

theorem sortUniqR_eq : @_root_.Spec.Report.sortUniqR = @_root_.Spec.Report.sortUniq := by
  first
  | (delta _root_.Spec.Report.sortUniqR; (try simp only [Spec.Report.insertUniqR_eq]); (try rfl); done)
  | (delta _root_.Spec.Report.sortUniqR _root_.Spec.Report.sortUniq; (try simp only [Spec.Report.insertUniqR_eq]); (try rfl); done)
  | (delta _root_.Spec.Report.sortUniqR _root_.Spec.Report.sortUniqR._f _root_.Spec.Report.sortUniq _root_.Spec.Report.sortUniq._f; (try simp only [Spec.Report.insertUniqR_eq]); (try rfl); done)
  | (delta _root_.Spec.Report.sortUniqR _root_.Spec.Report.sortUniqR._unary _root_.Spec.Report.sortUniq _root_.Spec.Report.sortUniq._unary; (try simp only [Spec.Report.insertUniqR_eq]); (try rfl); done)

def sumsR (rows : List LedgerRecord) : ReportSums :=
  { requests := rows.length
    tokens := tokSum rows
    cost := (rsum (rows.map (·.record.cost))).norm
    charges := (sortUniqR unitLt (rows.map fun r => unitOf r.record.unit)).map fun u =>
      ⟨u, (rsum ((rows.filter fun r => sameUnit r.record.unit u).map (·.record.charge))).norm⟩ }

theorem sumsR_eq : @_root_.Spec.Report.sumsR = @_root_.Spec.Report.sums := by
  first
  | (delta _root_.Spec.Report.sumsR; (try simp only [Spec.Report.sortUniqR_eq]); (try rfl); done)
  | (delta _root_.Spec.Report.sumsR _root_.Spec.Report.sums; (try simp only [Spec.Report.sortUniqR_eq]); (try rfl); done)
  | (delta _root_.Spec.Report.sumsR _root_.Spec.Report.sumsR._f _root_.Spec.Report.sums _root_.Spec.Report.sums._f; (try simp only [Spec.Report.sortUniqR_eq]); (try rfl); done)
  | (delta _root_.Spec.Report.sumsR _root_.Spec.Report.sumsR._unary _root_.Spec.Report.sums _root_.Spec.Report.sums._unary; (try simp only [Spec.Report.sortUniqR_eq]); (try rfl); done)

def reportObsR (rows : List LedgerRecord) (start stop : Nat) (g : Grouping) : Obs :=
  match firstDefect 0 rows with
  | some e => .ledgerError e
  | none =>
    let rs := rows.filter (inPeriod start stop)
    .reported ((sortUniqR keyLt (rs.map (keyOf g))).map fun k =>
        ⟨k, sumsR (rs.filter fun r => keyOf g r == k)⟩)
      (sumsR rs)

theorem reportObsR_eq : @_root_.Spec.Report.reportObsR = @_root_.Spec.Report.reportObs := by
  first
  | (delta _root_.Spec.Report.reportObsR; (try simp only [Spec.Report.sortUniqR_eq, Spec.Report.sumsR_eq]); (try rfl); done)
  | (delta _root_.Spec.Report.reportObsR _root_.Spec.Report.reportObs; (try simp only [Spec.Report.sortUniqR_eq, Spec.Report.sumsR_eq]); (try rfl); done)
  | (delta _root_.Spec.Report.reportObsR _root_.Spec.Report.reportObsR._f _root_.Spec.Report.reportObs _root_.Spec.Report.reportObs._f; (try simp only [Spec.Report.sortUniqR_eq, Spec.Report.sumsR_eq]); (try rfl); done)
  | (delta _root_.Spec.Report.reportObsR _root_.Spec.Report.reportObsR._unary _root_.Spec.Report.reportObs _root_.Spec.Report.reportObs._unary; (try simp only [Spec.Report.sortUniqR_eq, Spec.Report.sumsR_eq]); (try rfl); done)

end Report

end Spec
