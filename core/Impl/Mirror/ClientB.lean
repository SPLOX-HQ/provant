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
import Impl.Prim.Client
import Impl.Mirror.Client

/-
Impl.Mirror.ClientB: the definitions of Spec.Client that reach a recursion whose depth grows with
the input, written again on loops. Each `f` is here as `fR`, which calls the R versions (the loops
themselves are in Impl/Prim and Impl/PrimI), and `fR_eq : @fR = @f` proves the two equal. Maintained
by hand: a change of `f` needs the same change here, and the proof fails until it is made.
-/

namespace Spec.Client

open Json

def assistantPartsR (i : Nat) (m : Json) : R (List Part) := do
  let text ← assistantTextR (at' i ".content") (get m "content")
  let tcs ← match get m "tool_calls" with
    | some (.arr is) => (indexedR is.toListR).mapM fun (n, x) => callParts (at' i (".tool_calls[" ++ toString n ++ "]")) x
    | none => pure []
    | some _ => bad "tool_calls that is not an array" (at' i ".tool_calls")
  match get m "provant" with
  | none =>
    let calls := tcs.map fun (id, name, a) => (⟨.toolCall id name (argsObjectR a), none, false⟩ : Part)
    let rs ← unsigned i (get m "reasoning_content") (get m "reasoning")
    pure (rs ++ (if text = "" then [] else [⟨.text text, none, false⟩]) ++ calls)
  | some x =>
    match rebuildR ((x.getArrR "parts").getD []) text.toList tcs with
    | some ps => pure ps
    | none => bad "a provant member that does not fit the message's content and tool_calls" (at' i ".provant")

theorem assistantPartsR_eq : @_root_.Spec.Client.assistantPartsR = @_root_.Spec.Client.assistantParts := by
  first
  | (delta _root_.Spec.Client.assistantPartsR; (try simp only [Spec.argsObjectR_eq, Spec.Client.assistantTextR_eq, Spec.Client.rebuildR_eq, Spec.Json.Items.toListR_eq, Spec.Json.getArrR_eq, Spec.indexedR_eq]); (try rfl); done)
  | (delta _root_.Spec.Client.assistantPartsR _root_.Spec.Client.assistantParts; (try simp only [Spec.argsObjectR_eq, Spec.Client.assistantTextR_eq, Spec.Client.rebuildR_eq, Spec.Json.Items.toListR_eq, Spec.Json.getArrR_eq, Spec.indexedR_eq]); (try rfl); done)
  | (delta _root_.Spec.Client.assistantPartsR _root_.Spec.Client.assistantPartsR._f _root_.Spec.Client.assistantParts _root_.Spec.Client.assistantParts._f; (try simp only [Spec.argsObjectR_eq, Spec.Client.assistantTextR_eq, Spec.Client.rebuildR_eq, Spec.Json.Items.toListR_eq, Spec.Json.getArrR_eq, Spec.indexedR_eq]); (try rfl); done)
  | (delta _root_.Spec.Client.assistantPartsR _root_.Spec.Client.assistantPartsR._unary _root_.Spec.Client.assistantParts _root_.Spec.Client.assistantParts._unary; (try simp only [Spec.argsObjectR_eq, Spec.Client.assistantTextR_eq, Spec.Client.rebuildR_eq, Spec.Json.Items.toListR_eq, Spec.Json.getArrR_eq, Spec.indexedR_eq]); (try rfl); done)

def turnOfR (i : Nat) (m : Json) : R (Option (Bool × Turn)) :=
  let some' := fun (b : Bool) (r : Role) (ps : List Part) =>
    if ps.isEmpty then none else some (b, (⟨r, ps⟩ : Turn))
  match m.getStr "role" with
  | some "user" => do
    let ps ← contentPartsR (at' i ".content") (get m "content")
    pure (some' false .user ps)
  | some "assistant" => do pure (some' false .assistant (← assistantPartsR i m))
  | some "tool" =>
    match m.getStr "tool_call_id" with
    | some id => do
      let items ← toolItemsR (at' i ".content") (get m "content")
      pure (some (true, ⟨.user, [⟨.toolResult id items false, none, false⟩]⟩))
    | none => bad "a tool message without tool_call_id" (at' i ".tool_call_id")
  | some "system" | some "developer" => do
    let ps ← onlyText (at' i ".content") (← contentPartsR (at' i ".content") (get m "content"))
    let clear := if ((get m "provant").bind (·.getStr "clear_at")) = some "next_user_message"
      then some ClearAt.nextUserMessage else none
    pure (some' false (.system clear) ps)
  | _ => bad "a message of unknown role" (at' i ".role")

theorem turnOfR_eq : @_root_.Spec.Client.turnOfR = @_root_.Spec.Client.turnOf := by
  first
  | (delta _root_.Spec.Client.turnOfR; (try simp only [Spec.Client.assistantPartsR_eq, Spec.Client.contentPartsR_eq, Spec.Client.toolItemsR_eq]); (try rfl); done)
  | (delta _root_.Spec.Client.turnOfR _root_.Spec.Client.turnOf; (try simp only [Spec.Client.assistantPartsR_eq, Spec.Client.contentPartsR_eq, Spec.Client.toolItemsR_eq]); (try rfl); done)
  | (delta _root_.Spec.Client.turnOfR _root_.Spec.Client.turnOfR._f _root_.Spec.Client.turnOf _root_.Spec.Client.turnOf._f; (try simp only [Spec.Client.assistantPartsR_eq, Spec.Client.contentPartsR_eq, Spec.Client.toolItemsR_eq]); (try rfl); done)
  | (delta _root_.Spec.Client.turnOfR _root_.Spec.Client.turnOfR._unary _root_.Spec.Client.turnOf _root_.Spec.Client.turnOf._unary; (try simp only [Spec.Client.assistantPartsR_eq, Spec.Client.contentPartsR_eq, Spec.Client.toolItemsR_eq]); (try rfl); done)

def conversationR (msgs : List Json) : R (List Part × List (Turn × Nat)) := do
  let (system, rest) ← match msgs with
    | m :: ms =>
      if isSystem m then do
        let ps ← contentPartsR (at' 0 ".content") (get m "content")
        let ps ← onlyText (at' 0 ".content") ps
        let more := ms.takeWhile isSystem
        if more.isEmpty then pure (ps, (indexedR ms 1))
        else do
          let qs ← (indexedR more 1).mapM fun (i, x) => do
            onlyText (at' i ".content") (← contentPartsR (at' i ".content") (get x "content"))
          let all := ps :: qs
          pure ([⟨.text ("\n\n".intercalate (all.map partsText)), none,
              all.any (·.any (·.cacheBreakpoint))⟩],
            indexedR (ms.drop more.length) (more.length + 1))
      else pure ([], indexedR msgs)
    | [] => bad "an empty message list" "messages"
  let ts ← rest.mapM fun (i, m) => (turnOfR i m).map fun o => o.map fun (b, t) => (b, t, i)
  pure (system, (groupTools ts.reduceOption).map fun (_, t, i) => (t, i))

theorem conversationR_eq : @_root_.Spec.Client.conversationR = @_root_.Spec.Client.conversation := by
  first
  | (delta _root_.Spec.Client.conversationR; (try simp only [Spec.Client.contentPartsR_eq, Spec.Client.turnOfR_eq, Spec.indexedR_eq]); (try rfl); done)
  | (delta _root_.Spec.Client.conversationR _root_.Spec.Client.conversation; (try simp only [Spec.Client.contentPartsR_eq, Spec.Client.turnOfR_eq, Spec.indexedR_eq]); (try rfl); done)
  | (delta _root_.Spec.Client.conversationR _root_.Spec.Client.conversationR._f _root_.Spec.Client.conversation _root_.Spec.Client.conversation._f; (try simp only [Spec.Client.contentPartsR_eq, Spec.Client.turnOfR_eq, Spec.indexedR_eq]); (try rfl); done)
  | (delta _root_.Spec.Client.conversationR _root_.Spec.Client.conversationR._unary _root_.Spec.Client.conversation _root_.Spec.Client.conversation._unary; (try simp only [Spec.Client.contentPartsR_eq, Spec.Client.turnOfR_eq, Spec.indexedR_eq]); (try rfl); done)

def requestBodyR (j : Json) : R (String × Conversation × Option Effort × Settings × List Nat) := do
  let ms ← match j with
    | .obj ms => pure ms
    | _ => bad "a request that is not a JSON object" ""
  match ms.toListR.find? (fun (k, _) => !known.contains k) with
  | some (k, _) => bad unsupportedForTarget k
  | none => pure ()
  let model ← match j.getStr "model" with
    | some m => pure m
    | none => bad "a request without model" "model"
  let msgs ← match get j "messages" with
    | some (.arr is) => pure is.toListR
    | _ => bad "a request without a messages array" "messages"
  let (system, turns) ← conversationR msgs
  let tools ← match get j "tools" with
    | some (.arr is) => (indexedR is.toListR).mapM fun (n, x) => toolR ("tools[" ++ toString n ++ "]") x
    | none => pure []
    | some _ => bad "tools that is not an array" "tools"
  let effort ← opt j "reasoning_effort" fun v => v.str?.bind effortOf
  let choice ← opt j "tool_choice" choiceOf
  let maxC ← opt j "max_completion_tokens" nat?
  let maxT ← opt j "max_tokens" nat?
  let stream ← opt j "stream" bool?
  let usage ← opt j "stream_options" fun v => some ((v.getBool "include_usage").getD false)
  let parallel ← opt j "parallel_tool_calls" bool?
  let temperature ← opt j "temperature" decimal?
  let topP ← opt j "top_p" decimal?
  let stop ← opt j "stop" fun v => match v with
    | .str s => some [s]
    | v => v.items?R.bind fun l => l.mapM str?
  let user ← opt j "user" str?
  let safety ← opt j "safety_identifier" str?
  let seed ← opt j "seed" int?
  let n ← opt j "n" fun v => v.nat?.filter (· ≥ 1)
  let format ← opt j "response_format" fun v => v.members?.map Json.obj
  let logprobs ← opt j "logprobs" bool?
  let topLogprobs ← opt j "top_logprobs" nat?
  let presence ← opt j "presence_penalty" decimal?
  let frequency ← opt j "frequency_penalty" decimal?
  let bias ← opt j "logit_bias" fun v => v.members?.map Json.obj
  match user, safety with
  | some u, some s => if u ≠ s then bad "a user that differs from safety_identifier" "user" else pure ()
  | _, _ => pure ()
  match n with
  | some k => if k > 1 then bad unsupportedForTarget "n" else pure ()
  | none => pure ()
  let limit := match maxC, maxT with
    | some a, some b => some (min a b)
    | a, b => a.or b
  pure (model, ⟨system, tools, turns.map (·.1)⟩, effort,
    ⟨.none, choice.getD .auto, limit,
     stream.getD false, parallel.getD true, false, false, temperature, topP, stop.getD [],
     safety.or user, usage.getD false, seed, n, format, logprobs, topLogprobs, presence, frequency,
     bias⟩,
    turns.map (·.2))

theorem requestBodyR_eq : @requestBodyR = @requestBody := by
  delta requestBodyR requestBody
  simp only [conversationR_eq, toolR_eq, Spec.Json.Items.toListR_eq, Spec.Json.Members.toListR_eq,
    Spec.Json.items?R_eq, Spec.indexedR_eq]
  <;> rfl

def requestR (j : Json) : R (String × Conversation × Option Effort × Settings × List Nat) :=
  let ms := (j.getArr "messages").getD []
  if ms.all historyMessage then requestBodyR j else bad unsupportedForTarget (historyPath ms)

theorem requestR_eq : @requestR = @request := by
  unfold requestR request
  rw [requestBodyR_eq]

end Spec.Client
