import Impl.Mirror.Billing
/-
Impl.Prim.Billing: `Spec.Billing.chargeChecked` with the answer of a streamed response read once.

The specification reads the response three times: `Usage.ofResponse`, then `answerBody` in
`metered` and again in `isEmbeddings`; for a stream each reading splits the whole raw stream into
events, reads every event and assembles them. Here the answer is read once (`answerBodyR`), and
the usage is the usage of the answer (`ofResponse_bind`: `Usage.ofResponse` is `Usage.ofBody` of
`answerBody`, error for error).
Contract: `chargeCheckedR_eq : @chargeCheckedR = @chargeChecked`.
-/
namespace Spec

namespace Billing

theorem ofResponse_bind (m : Module) (r : NativeResponse) :
    Usage.ofResponse m r = (answerBody m r).bind (Usage.ofBody m) := by
  cases r with
  | body b => rfl
  | stream s =>
    simp only [Usage.ofResponse, answerBody]
    generalize (wire m).events m (joined s) = x
    cases x with
    | error f => cases f <;> rfl
    | ok evs =>
      simp only []
      generalize (wire m).assemble m evs = y
      cases y with
      | error f => cases f <;> rfl
      | ok b => rfl
  | failed _ => rfl
  | transport _ => rfl

/-- `tally` of `a` copies of `x` followed by `b` copies of `y` (`x ≠ y`), without making them:
Anthropic's server tool counts are numbers of the answer, and the specification's
`List.replicate` of them makes a list as long as the number says. -/
def tally2 (x y : String) (a b : Nat) : List ToolCount :=
  (if a = 0 then [] else [⟨x, a⟩]) ++ (if b = 0 then [] else [⟨y, b⟩])

theorem eraseDups_replicate (x : String) : ∀ a : Nat,
    (List.replicate a x).eraseDups = if a = 0 then [] else [x]
  | 0 => rfl
  | a + 1 => by
    rw [List.replicate_succ, List.eraseDups_cons, List.filter_replicate]
    simp

theorem tally_two (x y : String) (hxy : x ≠ y) (a b : Nat) :
    tally (List.replicate a x ++ List.replicate b y) = tally2 x y a b := by
  have hyx : y ≠ x := fun h => hxy h.symm
  have hr : (List.replicate b y).removeAll (List.replicate a x) = List.replicate b y := by
    rw [List.removeAll, List.filter_replicate]
    simp [List.mem_replicate, hyx]
  simp only [tally, tally2, List.eraseDups_append, hr, eraseDups_replicate]
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;>
    simp [ha, hb, List.count_replicate, hxy, hyx, beq_iff_eq]

def toolCallsR (m : Module) (b : Json) : List ToolCount :=
  match m with
  | .anthropic _ =>
    tally2 "web_search" "web_fetch" (Usage.n b ["usage", "server_tool_use", "web_search_requests"])
      (Usage.n b ["usage", "server_tool_use", "web_fetch_requests"])
  | .responses _ =>
    tally (((b.getArrR "output").getD []).filterMap fun o =>
      match o.getStr "type" with
      | some "web_search_call" => some "web_search"
      | some "file_search_call" => some "file_search"
      | some "code_interpreter_call" => some "code_execution"
      | _ => none)
  | .gemini _ =>
    tally (if ((b.getArrR "candidates").getD []).any (fun c => (c.field? "groundingMetadata").isSome)
      then ["google_search"] else [])
  | _ => []

theorem toolCallsR_eq : @toolCallsR = @toolCalls := by
  funext m b
  have h := tally_two "web_search" "web_fetch" (by decide)
  cases m <;> simp only [toolCallsR, toolCalls, Spec.Json.getArrR_eq, h] <;> rfl

/-- `metered` of the answer read once. -/
def meteredA (m : Module) (ab : Except UsageError Json) : Except UsageError Metered :=
  match ab.bind (Usage.ofBodyR m), ab with
  | .error e, _ => .error e
  | .ok u, .ok b => .ok ⟨u, imagesR m b, Ratio.zero, toolCallsR m b⟩
  | .ok u, .error _ => .ok ⟨u, 0, Ratio.zero, []⟩

theorem meteredA_eq (m : Module) (r : NativeResponse) : meteredA m (answerBodyR m r) = metered m r := by
  simp only [meteredA, metered, answerBodyR_eq, Usage.ofBodyR_eq, imagesR_eq, toolCallsR_eq, ofResponse_bind]
  rfl

/-- `isEmbeddings` of the answer read once. -/
def isEmbA (ab : Except UsageError Json) : Bool :=
  match ab with
  | .ok b => (Usage.embeddingsTokensR b).isSome
  | .error _ => false

theorem isEmbA_eq (m : Module) (r : NativeResponse) : isEmbA (answerBodyR m r) = isEmbeddings m r := by
  simp only [isEmbA, isEmbeddings, answerBodyR_eq, Usage.embeddingsTokensR_eq]
  rfl

def chargeCheckedR (c : Config) (b : Billing) (q : ChargeQuery) : Obs :=
  recordOf c b q.user q.route q.deployment q.requestId q.time q.labels fun mod _ =>
    let ab := answerBodyR mod q.response
    (meteredA mod ab).map fun x => (x, isEmbA ab, ⟨false, false⟩)

theorem chargeCheckedR_eq : @chargeCheckedR = @chargeChecked := by
  funext c b q
  simp only [chargeCheckedR, chargeChecked, meteredA_eq, isEmbA_eq]

end Billing

end Spec
