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

/-
Impl.MirrorI.Report: the definitions of Impl.Report that reach a recursion whose depth grows with
the input, written again on loops. Each `f` is here as `fR`, which calls the R versions (the loops
themselves are in Impl/Prim and Impl/PrimI), and `fR_eq : @fR = @f` proves the two equal. Maintained
by hand: a change of `f` needs the same change here, and the proof fails until it is made.
-/

namespace Impl

open Spec

open Spec.Report

namespace ReportFold

def stepR (g : Grouping) (acc : Groups × ReportSums) (r : LedgerRecord) : Groups × ReportSums :=
  (acc.1.alter (keyOf g r) (fun o => some (addRow (o.getD (sumsR [])) r)), addRow acc.2 r)

theorem stepR_eq : @_root_.Impl.ReportFold.stepR = @_root_.Impl.ReportFold.step := by
  first
  | (delta _root_.Impl.ReportFold.stepR; (try simp only [Spec.Report.sumsR_eq]); (try rfl); done)
  | (delta _root_.Impl.ReportFold.stepR _root_.Impl.ReportFold.step; (try simp only [Spec.Report.sumsR_eq]); (try rfl); done)
  | (delta _root_.Impl.ReportFold.stepR _root_.Impl.ReportFold.stepR._f _root_.Impl.ReportFold.step _root_.Impl.ReportFold.step._f; (try simp only [Spec.Report.sumsR_eq]); (try rfl); done)
  | (delta _root_.Impl.ReportFold.stepR _root_.Impl.ReportFold.stepR._unary _root_.Impl.ReportFold.step _root_.Impl.ReportFold.step._unary; (try simp only [Spec.Report.sumsR_eq]); (try rfl); done)

def stepIfR (start stop : Nat) (g : Grouping) (acc : Groups × ReportSums) (r : LedgerRecord) :
    Groups × ReportSums :=
  if inPeriod start stop r then stepR g acc r else acc

theorem stepIfR_eq : @_root_.Impl.ReportFold.stepIfR = @_root_.Impl.ReportFold.stepIf := by
  first
  | (delta _root_.Impl.ReportFold.stepIfR; (try simp only [Impl.ReportFold.stepR_eq]); (try rfl); done)
  | (delta _root_.Impl.ReportFold.stepIfR _root_.Impl.ReportFold.stepIf; (try simp only [Impl.ReportFold.stepR_eq]); (try rfl); done)
  | (delta _root_.Impl.ReportFold.stepIfR _root_.Impl.ReportFold.stepIfR._f _root_.Impl.ReportFold.stepIf _root_.Impl.ReportFold.stepIf._f; (try simp only [Impl.ReportFold.stepR_eq]); (try rfl); done)
  | (delta _root_.Impl.ReportFold.stepIfR _root_.Impl.ReportFold.stepIfR._unary _root_.Impl.ReportFold.stepIf _root_.Impl.ReportFold.stepIf._unary; (try simp only [Impl.ReportFold.stepR_eq]); (try rfl); done)

def InvR (g : Grouping) (p : List LedgerRecord) (acc : Groups × ReportSums) : Prop :=
  (∀ k, acc.1[k]? = if k ∈ p.map (keyOf g) then some (sumsR (p.filter fun r => keyOf g r == k)) else none)
  ∧ acc.2 = sumsR p

theorem InvR_eq : @_root_.Impl.ReportFold.InvR = @_root_.Impl.ReportFold.Inv := by
  first
  | (delta _root_.Impl.ReportFold.InvR; (try simp only [Spec.Report.sumsR_eq]); (try rfl); done)
  | (delta _root_.Impl.ReportFold.InvR _root_.Impl.ReportFold.Inv; (try simp only [Spec.Report.sumsR_eq]); (try rfl); done)
  | (delta _root_.Impl.ReportFold.InvR _root_.Impl.ReportFold.InvR._f _root_.Impl.ReportFold.Inv _root_.Impl.ReportFold.Inv._f; (try simp only [Spec.Report.sumsR_eq]); (try rfl); done)
  | (delta _root_.Impl.ReportFold.InvR _root_.Impl.ReportFold.InvR._unary _root_.Impl.ReportFold.Inv _root_.Impl.ReportFold.Inv._unary; (try simp only [Spec.Report.sumsR_eq]); (try rfl); done)

def mstepR (m : Groups) (g : ReportGroup) : Groups :=
  m.alter g.key (fun o => some (addSumsR [g.sums, o.getD (addSumsR [])]))

theorem mstepR_eq : @_root_.Impl.ReportFold.mstepR = @_root_.Impl.ReportFold.mstep := by
  first
  | (delta _root_.Impl.ReportFold.mstepR; (try simp only [Spec.Report.addSumsR_eq]); (try rfl); done)
  | (delta _root_.Impl.ReportFold.mstepR _root_.Impl.ReportFold.mstep; (try simp only [Spec.Report.addSumsR_eq]); (try rfl); done)
  | (delta _root_.Impl.ReportFold.mstepR _root_.Impl.ReportFold.mstepR._f _root_.Impl.ReportFold.mstep _root_.Impl.ReportFold.mstep._f; (try simp only [Spec.Report.addSumsR_eq]); (try rfl); done)
  | (delta _root_.Impl.ReportFold.mstepR _root_.Impl.ReportFold.mstepR._unary _root_.Impl.ReportFold.mstep _root_.Impl.ReportFold.mstep._unary; (try simp only [Spec.Report.addSumsR_eq]); (try rfl); done)

def MInvR (p : List ReportGroup) (m : Groups) : Prop :=
  ∀ k, m[k]? = if k ∈ p.map (·.key) then
    some (addSumsR ((p.reverse.filter fun g => g.key == k).map (·.sums))) else none

theorem MInvR_eq : @_root_.Impl.ReportFold.MInvR = @_root_.Impl.ReportFold.MInv := by
  first
  | (delta _root_.Impl.ReportFold.MInvR; (try simp only [Spec.Report.addSumsR_eq]); (try rfl); done)
  | (delta _root_.Impl.ReportFold.MInvR _root_.Impl.ReportFold.MInv; (try simp only [Spec.Report.addSumsR_eq]); (try rfl); done)
  | (delta _root_.Impl.ReportFold.MInvR _root_.Impl.ReportFold.MInvR._f _root_.Impl.ReportFold.MInv _root_.Impl.ReportFold.MInv._f; (try simp only [Spec.Report.addSumsR_eq]); (try rfl); done)
  | (delta _root_.Impl.ReportFold.MInvR _root_.Impl.ReportFold.MInvR._unary _root_.Impl.ReportFold.MInv _root_.Impl.ReportFold.MInv._unary; (try simp only [Spec.Report.addSumsR_eq]); (try rfl); done)

def tstepR (acc : ReportSums) (p : ReportPart) : ReportSums := addSumsR [p.total, acc]

theorem tstepR_eq : @_root_.Impl.ReportFold.tstepR = @_root_.Impl.ReportFold.tstep := by
  first
  | (delta _root_.Impl.ReportFold.tstepR; (try simp only [Spec.Report.addSumsR_eq]); (try rfl); done)
  | (delta _root_.Impl.ReportFold.tstepR _root_.Impl.ReportFold.tstep; (try simp only [Spec.Report.addSumsR_eq]); (try rfl); done)
  | (delta _root_.Impl.ReportFold.tstepR _root_.Impl.ReportFold.tstepR._f _root_.Impl.ReportFold.tstep _root_.Impl.ReportFold.tstep._f; (try simp only [Spec.Report.addSumsR_eq]); (try rfl); done)
  | (delta _root_.Impl.ReportFold.tstepR _root_.Impl.ReportFold.tstepR._unary _root_.Impl.ReportFold.tstep _root_.Impl.ReportFold.tstep._unary; (try simp only [Spec.Report.addSumsR_eq]); (try rfl); done)

end ReportFold

open ReportFold in
/-- The `report` command in one pass: the rows checked by a tail loop, then the rows of the period
folded into the map from key to sums and the total, the map read in key order. -/
def reportFastR (rows : List LedgerRecord) (start stop : Nat) (g : Grouping) : Obs :=
  match defectLoop 0 rows with
  | some e => .ledgerError e
  | none =>
    let acc := rows.foldl (stepIfR start stop g) ((∅ : Groups), sumsR [])
    .reported (acc.1.toList.map fun p => ⟨p.1, p.2⟩) acc.2

theorem reportFastR_eq : @_root_.Impl.reportFastR = @_root_.Impl.reportFast := by
  first
  | (delta _root_.Impl.reportFastR; (try simp only [Impl.ReportFold.stepIfR_eq, Spec.Report.sumsR_eq]); (try rfl); done)
  | (delta _root_.Impl.reportFastR _root_.Impl.reportFast; (try simp only [Impl.ReportFold.stepIfR_eq, Spec.Report.sumsR_eq]); (try rfl); done)
  | (delta _root_.Impl.reportFastR _root_.Impl.reportFastR._f _root_.Impl.reportFast _root_.Impl.reportFast._f; (try simp only [Impl.ReportFold.stepIfR_eq, Spec.Report.sumsR_eq]); (try rfl); done)
  | (delta _root_.Impl.reportFastR _root_.Impl.reportFastR._unary _root_.Impl.reportFast _root_.Impl.reportFast._unary; (try simp only [Impl.ReportFold.stepIfR_eq, Spec.Report.sumsR_eq]); (try rfl); done)

def reportR (rows : List LedgerRecord) (start stop : Nat) (g : Grouping) : Obs :=
  reportFastR rows start stop g

theorem reportR_eq : @_root_.Impl.reportR = @_root_.Impl.report := by
  first
  | (delta _root_.Impl.reportR; (try simp only [Impl.reportFastR_eq]); (try rfl); done)
  | (delta _root_.Impl.reportR _root_.Impl.report; (try simp only [Impl.reportFastR_eq]); (try rfl); done)
  | (delta _root_.Impl.reportR _root_.Impl.reportR._f _root_.Impl.report _root_.Impl.report._f; (try simp only [Impl.reportFastR_eq]); (try rfl); done)
  | (delta _root_.Impl.reportR _root_.Impl.reportR._unary _root_.Impl.report _root_.Impl.report._unary; (try simp only [Impl.reportFastR_eq]); (try rfl); done)

open ReportFold in
/-- The `reportMerge` command in one pass: the amounts checked by a loop (the path of a defect
from `mergeObs` itself); the groups of the parts folded, from the last, into the map from key to
sums, each added to the sums so far; the totals the same way; the map read in key order. -/
def mergeFastR (parts : List ReportPart) : Obs :=
  if parts.all okP then
    let m := (parts.flatMap (·.groups)).reverse.foldl mstepR (∅ : Groups)
    .reported (m.toList.map fun p => ⟨p.1, p.2⟩) (parts.reverse.foldl tstepR (addSumsR []))
  else Report.mergeObsR parts

theorem mergeFastR_eq : @_root_.Impl.mergeFastR = @_root_.Impl.mergeFast := by
  first
  | (delta _root_.Impl.mergeFastR; (try simp only [Impl.ReportFold.mstepR_eq, Impl.ReportFold.tstepR_eq, Spec.Report.addSumsR_eq, Spec.Report.mergeObsR_eq]); (try rfl); done)
  | (delta _root_.Impl.mergeFastR _root_.Impl.mergeFast; (try simp only [Impl.ReportFold.mstepR_eq, Impl.ReportFold.tstepR_eq, Spec.Report.addSumsR_eq, Spec.Report.mergeObsR_eq]); (try rfl); done)
  | (delta _root_.Impl.mergeFastR _root_.Impl.mergeFastR._f _root_.Impl.mergeFast _root_.Impl.mergeFast._f; (try simp only [Impl.ReportFold.mstepR_eq, Impl.ReportFold.tstepR_eq, Spec.Report.addSumsR_eq, Spec.Report.mergeObsR_eq]); (try rfl); done)
  | (delta _root_.Impl.mergeFastR _root_.Impl.mergeFastR._unary _root_.Impl.mergeFast _root_.Impl.mergeFast._unary; (try simp only [Impl.ReportFold.mstepR_eq, Impl.ReportFold.tstepR_eq, Spec.Report.addSumsR_eq, Spec.Report.mergeObsR_eq]); (try rfl); done)

def reportMergeR (parts : List ReportPart) : Obs :=
  mergeFastR parts

theorem reportMergeR_eq : @_root_.Impl.reportMergeR = @_root_.Impl.reportMerge := by
  first
  | (delta _root_.Impl.reportMergeR; (try simp only [Impl.mergeFastR_eq]); (try rfl); done)
  | (delta _root_.Impl.reportMergeR _root_.Impl.reportMerge; (try simp only [Impl.mergeFastR_eq]); (try rfl); done)
  | (delta _root_.Impl.reportMergeR _root_.Impl.reportMergeR._f _root_.Impl.reportMerge _root_.Impl.reportMerge._f; (try simp only [Impl.mergeFastR_eq]); (try rfl); done)
  | (delta _root_.Impl.reportMergeR _root_.Impl.reportMergeR._unary _root_.Impl.reportMerge _root_.Impl.reportMerge._unary; (try simp only [Impl.mergeFastR_eq]); (try rfl); done)

end Impl
