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
import Impl.Mirror.ReportB

/-
Impl.Mirror.ReportMerge: the definitions of Spec.ReportMerge that reach a recursion whose depth
grows with the input, written again on loops. Each `f` is here as `fR`, which calls the R versions
(the loops themselves are in Impl/Prim and Impl/PrimI), and `fR_eq : @fR = @f` proves the two equal.
Maintained by hand: a change of `f` needs the same change here, and the proof fails until it is
made.
-/

namespace Spec

namespace Report

def addSumsR (ss : List ReportSums) : ReportSums :=
  let cs := ss.flatMap (·.charges)
  { requests := (ss.map (·.requests)).foldr Nat.add 0
    tokens := ss.foldr (fun s acc => addTokens s.tokens acc) ⟨0, 0, 0, 0, 0⟩
    cost := (rsum (ss.map (·.cost))).norm
    charges := (sortUniqR unitLt (cs.map fun c => unitOf c.unit)).map fun u =>
      ⟨u, (rsum ((cs.filter fun c => sameUnit c.unit u).map (·.charge))).norm⟩ }

theorem addSumsR_eq : @_root_.Spec.Report.addSumsR = @_root_.Spec.Report.addSums := by
  first
  | (delta _root_.Spec.Report.addSumsR; (try simp only [Spec.Report.sortUniqR_eq]); (try rfl); done)
  | (delta _root_.Spec.Report.addSumsR _root_.Spec.Report.addSums; (try simp only [Spec.Report.sortUniqR_eq]); (try rfl); done)
  | (delta _root_.Spec.Report.addSumsR _root_.Spec.Report.addSumsR._f _root_.Spec.Report.addSums _root_.Spec.Report.addSums._f; (try simp only [Spec.Report.sortUniqR_eq]); (try rfl); done)
  | (delta _root_.Spec.Report.addSumsR _root_.Spec.Report.addSumsR._unary _root_.Spec.Report.addSums _root_.Spec.Report.addSums._unary; (try simp only [Spec.Report.sortUniqR_eq]); (try rfl); done)

def mergeObsR (parts : List ReportPart) : Obs :=
  match partsZero 0 parts with
  | some p => .ledgerError (.zeroDenominator p)
  | none =>
    let gs := parts.flatMap (·.groups)
    .reported ((sortUniqR keyLt (gs.map (·.key))).map fun k =>
        ⟨k, addSumsR ((gs.filter fun g => g.key == k).map (·.sums))⟩)
      (addSumsR (parts.map (·.total)))

theorem mergeObsR_eq : @_root_.Spec.Report.mergeObsR = @_root_.Spec.Report.mergeObs := by
  first
  | (delta _root_.Spec.Report.mergeObsR; (try simp only [Spec.Report.addSumsR_eq, Spec.Report.sortUniqR_eq]); (try rfl); done)
  | (delta _root_.Spec.Report.mergeObsR _root_.Spec.Report.mergeObs; (try simp only [Spec.Report.addSumsR_eq, Spec.Report.sortUniqR_eq]); (try rfl); done)
  | (delta _root_.Spec.Report.mergeObsR _root_.Spec.Report.mergeObsR._f _root_.Spec.Report.mergeObs _root_.Spec.Report.mergeObs._f; (try simp only [Spec.Report.addSumsR_eq, Spec.Report.sortUniqR_eq]); (try rfl); done)
  | (delta _root_.Spec.Report.mergeObsR _root_.Spec.Report.mergeObsR._unary _root_.Spec.Report.mergeObs _root_.Spec.Report.mergeObs._unary; (try simp only [Spec.Report.addSumsR_eq, Spec.Report.sortUniqR_eq]); (try rfl); done)

end Report

end Spec
