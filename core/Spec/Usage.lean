import Spec.Config
import Spec.Gateway
/-
Usage and cost. Each module's documented usage fields, read from a response body or from the body
a stream adds up to (the module's own event reader and assembler, as `decodeStream` uses them),
made one neutral record of disjoint counts; cost = Σ count × the price of the tier that applies,
exact. In words: docs/SPEC.md, section "Usage and cost".
-/
namespace Spec

namespace Usage

/-- A count at a path, 0 when absent. -/
def n (u : Json) (path : List String) : Nat := ((u.path path).bind Json.nat?).getD 0

def present (u : Json) (keys : List String) : Bool := keys.any fun k => (u.field? k).isSome

/-- The input tokens of an OpenAI embeddings answer: `usage.prompt_tokens` of a body with
`"object": "list"` and a `data` array. -/
def embeddingsTokens (b : Json) : Option Nat :=
  if b.getStr "object" = some "list" ∧ (b.getArr "data").isSome then
    (b.path ["usage", "prompt_tokens"]).bind Json.nat?
  else Option.none

/-- `{prompt total, cached part, cache-write part, output total, reasoning part}` of totals that
include their parts, split into disjoint counts; a part above its total is a contradiction. -/
def split (fieldIn fieldOut : String) (pin cr cw pout r : Nat) : Except UsageError UsageRecord :=
  if pin < cr + cw then .error (.inconsistent fieldIn)
  else if pout < r then .error (.inconsistent fieldOut)
  else .ok ⟨pin - cr - cw, cr, cw, pout - r, r⟩

/-- The documented usage of a module's response body.
- Anthropic: `usage.{input_tokens, cache_read_input_tokens, cache_creation_input_tokens,
  output_tokens}`, already disjoint; thinking is part of output_tokens (no reasoning count).
- Gemini: `usageMetadata.{promptTokenCount (with cachedContentTokenCount), cachedContentTokenCount,
  toolUsePromptTokenCount, candidatesTokenCount, thoughtsTokenCount}`; tool-use prompt tokens are
  input.
- Gemini Interactions: `usage.{total_input_tokens (with total_cached_tokens), total_cached_tokens,
  total_tool_use_tokens, total_output_tokens, total_thought_tokens}`, as Gemini.
- Responses: `usage.{input_tokens (with input_tokens_details.cached_tokens), output_tokens (with
  output_tokens_details.reasoning_tokens)}`.
- Bedrock Converse: `usage.{inputTokens, cacheReadInputTokens, cacheWriteInputTokens,
  outputTokens}`, already disjoint.
- Chat completions (and Mistral): `usage.{prompt_tokens (with prompt_tokens_details.cached_tokens,
  or DeepSeek's prompt_cache_hit_tokens, and prompt_tokens_details.cache_write_tokens),
  completion_tokens (with completion_tokens_details.reasoning_tokens)}`.
- Cohere: `usage.tokens.{input_tokens, output_tokens}`.
- Ollama: `prompt_eval_count`, `eval_count`.
None of a module's fields (or no usage object): not reported. A count that is absent or not a
whole number is read as 0 here; `ofBody` refuses the invalid ones first.
Ollama's embeddings answer is read by its own fields above. -/
def fields (m : Module) (b : Json) : Except UsageError UsageRecord :=
  let obj := fun (k : String) (f : Json → Except UsageError UsageRecord) =>
    match b.field? k with
    | some u => f u
    | Option.none => Except.error UsageError.notReported
  match m with
  | .anthropic _ => obj "usage" fun u =>
    if !present u ["input_tokens", "output_tokens", "cache_read_input_tokens", "cache_creation_input_tokens"]
    then .error .notReported
    else .ok ⟨n u ["input_tokens"], n u ["cache_read_input_tokens"], n u ["cache_creation_input_tokens"],
      n u ["output_tokens"], 0⟩
  | .gemini _ => obj "usageMetadata" fun u =>
    if !present u ["promptTokenCount", "candidatesTokenCount", "cachedContentTokenCount",
      "toolUsePromptTokenCount", "thoughtsTokenCount"] then .error .notReported
    else if n u ["promptTokenCount"] < n u ["cachedContentTokenCount"]
    then .error (.inconsistent "usageMetadata.cachedContentTokenCount")
    else .ok ⟨n u ["promptTokenCount"] - n u ["cachedContentTokenCount"] + n u ["toolUsePromptTokenCount"],
      n u ["cachedContentTokenCount"], 0, n u ["candidatesTokenCount"], n u ["thoughtsTokenCount"]⟩
  | .geminiInteractions => obj "usage" fun u =>
    if !present u ["total_input_tokens", "total_output_tokens", "total_cached_tokens",
      "total_tool_use_tokens", "total_thought_tokens"] then .error .notReported
    else if n u ["total_input_tokens"] < n u ["total_cached_tokens"]
    then .error (.inconsistent "usage.total_cached_tokens")
    else .ok ⟨n u ["total_input_tokens"] - n u ["total_cached_tokens"] + n u ["total_tool_use_tokens"],
      n u ["total_cached_tokens"], 0, n u ["total_output_tokens"], n u ["total_thought_tokens"]⟩
  | .responses _ => obj "usage" fun u =>
    if !present u ["input_tokens", "output_tokens"] then .error .notReported
    else split "usage.input_tokens_details.cached_tokens" "usage.output_tokens_details.reasoning_tokens"
      (n u ["input_tokens"]) (n u ["input_tokens_details", "cached_tokens"]) 0
      (n u ["output_tokens"]) (n u ["output_tokens_details", "reasoning_tokens"])
  | .bedrockConverse => obj "usage" fun u =>
    if !present u ["inputTokens", "outputTokens", "cacheReadInputTokens", "cacheWriteInputTokens"]
    then .error .notReported
    else .ok ⟨n u ["inputTokens"], n u ["cacheReadInputTokens"], n u ["cacheWriteInputTokens"],
      n u ["outputTokens"], 0⟩
  | .chat _ _ | .mistral => obj "usage" fun u =>
    if !present u ["prompt_tokens", "completion_tokens"] then .error .notReported
    else split "usage.prompt_tokens_details" "usage.completion_tokens_details.reasoning_tokens"
      (n u ["prompt_tokens"])
      (if ((u.path ["prompt_tokens_details", "cached_tokens"]).bind Json.nat?).isSome
       then n u ["prompt_tokens_details", "cached_tokens"] else n u ["prompt_cache_hit_tokens"])
      (n u ["prompt_tokens_details", "cache_write_tokens"])
      (n u ["completion_tokens"]) (n u ["completion_tokens_details", "reasoning_tokens"])
  | .cohere =>
    match b.path ["usage", "tokens"] with
    | some u => if !present u ["input_tokens", "output_tokens"] then .error .notReported
                else .ok ⟨n u ["input_tokens"], 0, 0, n u ["output_tokens"], 0⟩
    | Option.none => .error .notReported
  | .ollama =>
    if !present b ["prompt_eval_count", "eval_count"] then .error .notReported
    else .ok ⟨n b ["prompt_eval_count"], 0, 0, n b ["eval_count"], 0⟩

/-! ## Valid counts (`usage_invalid`) -/

/-- Every token count is a whole number below this: 2^53. -/
def limit : Nat := 2 ^ 53

/-- The token count at a path of the body: `none` when it is absent (no member there, or `null`);
`some (some n)` when it is a whole number `n < 2^53` (`12`, `12.0`, `1.2e1`); `some none` when it
is anything else -- negative, fractional, 2^53 or more, a `numLit`, a string, a boolean, an array
or an object: invalid. -/
def countOf : Option Json → Option (Option Nat)
  | Option.none => Option.none
  | some .null => Option.none
  | some v => some (v.nat?.filter (· < limit))

def count? (b : Json) (path : List String) : Option (Option Nat) := countOf (b.path path)

/-- The paths of the token counts a module's fields are read from (`fields`), in order: the input
total, its cached and cache-write parts (Gemini's: its tool-use prompt), the output total, its
reasoning part. Chat's cached part is DeepSeek's `prompt_cache_hit_tokens` only when
`prompt_tokens_details.cached_tokens` is absent, as `fields` reads it. -/
def counts (m : Module) (b : Json) : List (List String) :=
  match m with
  | .anthropic _ => [["usage", "input_tokens"], ["usage", "cache_read_input_tokens"],
      ["usage", "cache_creation_input_tokens"], ["usage", "output_tokens"]]
  | .gemini _ => [["usageMetadata", "promptTokenCount"], ["usageMetadata", "cachedContentTokenCount"],
      ["usageMetadata", "toolUsePromptTokenCount"], ["usageMetadata", "candidatesTokenCount"],
      ["usageMetadata", "thoughtsTokenCount"]]
  | .geminiInteractions => [["usage", "total_input_tokens"], ["usage", "total_cached_tokens"],
      ["usage", "total_tool_use_tokens"], ["usage", "total_output_tokens"], ["usage", "total_thought_tokens"]]
  | .responses _ => [["usage", "input_tokens"], ["usage", "input_tokens_details", "cached_tokens"],
      ["usage", "output_tokens"], ["usage", "output_tokens_details", "reasoning_tokens"]]
  | .bedrockConverse => [["usage", "inputTokens"], ["usage", "cacheReadInputTokens"],
      ["usage", "cacheWriteInputTokens"], ["usage", "outputTokens"]]
  | .chat _ _ | .mistral => [["usage", "prompt_tokens"],
      (if (count? b ["usage", "prompt_tokens_details", "cached_tokens"]).isSome
       then ["usage", "prompt_tokens_details", "cached_tokens"] else ["usage", "prompt_cache_hit_tokens"]),
      ["usage", "prompt_tokens_details", "cache_write_tokens"], ["usage", "completion_tokens"],
      ["usage", "completion_tokens_details", "reasoning_tokens"]]
  | .cohere => [["usage", "tokens", "input_tokens"], ["usage", "tokens", "output_tokens"]]
  | .ollama => [["prompt_eval_count"], ["eval_count"]]

/-- The first of the paths whose count is invalid, written as the error names it
(`usage.prompt_tokens`). -/
def invalid? (b : Json) (paths : List (List String)) : Option String :=
  (paths.find? fun p => count? b p = some Option.none).map (String.intercalate ".")

/-- The count of an OpenAI embeddings answer (`"object": "list"` and a `data` array):
`usage.prompt_tokens`, as `count?` sees it; none for any other body. -/
def embeddingsCount (b : Json) : Option (Option Nat) :=
  if b.getStr "object" = some "list" ∧ (b.getArr "data").isSome then count? b ["usage", "prompt_tokens"]
  else Option.none

/-- The usage of a response body. An embeddings answer of the OpenAI shape (`"object": "list"`, a
`data` array, `usage.prompt_tokens`), whatever the module, is `prompt_tokens` input tokens and
nothing else, when that count is valid, and `invalid` when it is not. Any other body is read by the
module's `fields`; when they report a usage (not `notReported`), the first of their `counts` that is
present and invalid makes the usage `invalid`, before any `inconsistent` check; when every count is
valid the usage is what `fields` read. -/
def ofBody (m : Module) (b : Json) : Except UsageError UsageRecord :=
  match embeddingsCount b with
  | some (some k) => .ok ⟨k, 0, 0, 0, 0⟩
  | some Option.none => .error (.invalid "usage.prompt_tokens")
  | Option.none =>
    match fields m b with
    | .error .notReported => .error .notReported
    | r =>
      match invalid? b (counts m b) with
      | some f => .error (.invalid f)
      | Option.none => r

/-- The usage of whatever a module's deployment answered: a body's; a stream's, of the body it
adds up to (an error inside it: no answer; cut short or unreadable: not reported); an HTTP error
or no answer: nothing to bill. -/
def ofResponse (m : Module) : NativeResponse → Except UsageError UsageRecord
  | .body b => ofBody m b
  | .stream s =>
    match (wire m).events m (joined s) with
    | .error (.native _ _) => .error .noAnswer
    | .error _ => .error .notReported
    | .ok evs =>
      match (wire m).assemble m evs with
      | .error (.native _ _) => .error .noAnswer
      | .error _ => .error .notReported
      | .ok b => ofBody m b
  | .failed _ | .transport _ => .error .noAnswer

end Usage

/-- The tier that applies: the last (highest) one whose `above_input_tokens` is below the input
`total` (input + cache_read + cache_write); none: the base price. -/
def Price.tierGo (total : Nat) : List PriceTier → Nat → Option Nat → Option Nat
  | [], _, acc => acc
  | t :: ts, i, acc => Price.tierGo total ts (i + 1) (if t.aboveInputTokens < total then some i else acc)

def Price.tier (p : Price) (u : UsageRecord) : Option Nat :=
  Price.tierGo (u.input + u.cacheRead + u.cacheWrite) p.tiers 0 none

/-- The per-1M prices of a tier (none: the base): input, output, cache read, cache write,
reasoning. A tier's absent field is the base's; an absent reasoning price is the output price. -/
def Price.rates (p : Price) : Option Nat → Ratio × Ratio × Ratio × Ratio × Ratio
  | none => (p.input, p.output, p.cacheRead, p.cacheWrite, p.reasoning.getD p.output)
  | some i =>
    match p.tiers[i]? with
    | some t => (t.input, t.output, t.cacheRead.getD p.cacheRead, t.cacheWrite.getD p.cacheWrite,
                 t.reasoning.getD (p.reasoning.getD t.output))
    | none => (p.input, p.output, p.cacheRead, p.cacheWrite, p.reasoning.getD p.output)

/-- `n · a`. -/
def Ratio.scale (n : Nat) (a : Ratio) : Ratio := ⟨n * a.num, a.den⟩

/-- cost = (input·in + cache_read·cache_read + cache_write·cache_write + output·out +
reasoning·reasoning) / 10⁶ at the tier that applies, in lowest terms; with that tier. -/
def Price.cost (p : Price) (u : UsageRecord) : Ratio × Option Nat :=
  let t := p.tier u
  match p.rates t with
  | (pi, po, pr, pw, ps) =>
    let s := Ratio.add (Ratio.scale u.input pi) (Ratio.add (Ratio.scale u.cacheRead pr)
      (Ratio.add (Ratio.scale u.cacheWrite pw) (Ratio.add (Ratio.scale u.output po) (Ratio.scale u.reasoning ps))))
    (Ratio.norm ⟨s.num, s.den * 1000000⟩, t)

/-- The `usage` command: the config checked; the deployment's module reads the usage; its model's
price gives the cost. -/
def usageObs (c : Config) (d : String) (r : NativeResponse) : Obs :=
  match c.check with
  | some e => .invalidConfig e
  | none =>
    match c.info d with
    | none => .usageError (.unknownDeployment d)
    | some (_, p, m) =>
      match Usage.ofResponse p.module r with
      | .error e => .usageError e
      | .ok u => let (cost, t) := m.price.cost u; .usage u cost t

end Spec
