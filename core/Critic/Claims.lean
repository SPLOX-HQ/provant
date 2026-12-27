import Forma
import Spec.Types

/-!
# What the specification is checked against

A specification of the core is a relation `S` between inputs (`Input`, one constructor per command)
and observations (`Obs`): `S i o` says that `S` allows the answer `o` to the input `i`. This file
says what an acceptable specification must do, and imports only the types of `Spec`, not its
definitions:
- `allowed` and `forbidden` are fixed observations that it must allow and must refuse;
- each of the 145 laws is a proposition about `S`, and `Laws`, at the end, is their conjunction.

`Critic.holds` (Critic/Holds.lean) proves all of it for the project's specification `Spec.spec`.
`Final.correct` (Final.lean) proves that the function the binary runs answers only what `Spec.spec`
allows, so a law about every allowed answer is true of the binary's answers.

A law speaks of all inputs, unless its comment names a restriction. A comment that begins with
"Checked on fixed cases" marks a law that evaluates the specification on a finite list written in
this file; it says nothing about other inputs. `core/docs/LAWS.md` lists the scope of every law.
-/

namespace Critic

open Spec

/-! ### JSON helpers -/

/-- Object members from a list. -/
def mems : List (String × Json) → Json.Members
  | [] => Json.Members.nil
  | (k, v) :: t => Json.Members.cons k v (mems t)

/-- Array items from a list. -/
def items : List Json → Json.Items
  | [] => Json.Items.nil
  | x :: t => Json.Items.cons x (items t)

def obj (ms : List (String × Json)) : Json := Json.obj (mems ms)
def arr (xs : List Json) : Json := Json.arr (items xs)
def str (s : String) : Json := Json.str s
def num (n : Nat) : Json := Json.num (Int.ofNat n) 0

/-- The value of the first member named `k`. -/
def findM (k : String) : Json.Members → Option Json
  | Json.Members.nil => none
  | Json.Members.cons k' v t => if k' = k then some v else findM k t

/-- The value of member `k` of an object (none: not an object, or no such member). -/
def get (j : Json) (k : String) : Option Json :=
  match j with
  | Json.obj ms => findM k ms
  | _ => none

/-- The items of an array as a list. -/
def itemsList : Json.Items → List Json
  | Json.Items.nil => []
  | Json.Items.cons x t => x :: itemsList t

/-- A chat message with string content. -/
def msg (role content : String) : Json := obj [("role", str role), ("content", str content)]

/-! ### Configuration helpers -/

/-- The id of a deployment: `provider/name`. -/
def depId (d : DeploymentCfg) : String := d.provider ++ "/" ++ d.name

/-- The wire family of a provider module (Mistral's is chat). -/
def dialectOfModule : Module → Dialect
  | Module.anthropic _ => Dialect.anthropic
  | Module.gemini _ => Dialect.gemini
  | Module.geminiInteractions => Dialect.interactions
  | Module.responses _ => Dialect.responses
  | Module.bedrockConverse => Dialect.converse
  | Module.chat _ _ => Dialect.chat
  | Module.cohere => Dialect.cohere
  | Module.mistral => Dialect.chat
  | Module.ollama => Dialect.ollama

/-- An OpenAI chat.completions-compatible provider module. -/
def isChatModule : Module → Bool
  | Module.chat _ _ => true
  | _ => false

/-- The deployment `id` exists in the config and its model has `embeddings`. -/
def Embeds (c : Config) (id : String) : Prop :=
  ∃ d ∈ c.deployments, depId d = id ∧
    ∃ m ∈ c.models, m.name = d.model ∧ m.capabilities.embeddings = true

def targetOf : Decision → Option Target
  | Decision.send t _ => some t
  | Decision.retry t _ => some t
  | Decision.next _ t _ => some t
  | Decision.fail _ _ => none

def queryOf (c : Config) (a : RouteAsk) : RouteQuery :=
  { config := c, secret := a.secret, key := a.key, request := a.request, attempts := a.attempts,
    health := a.health, meter := a.meter, now := a.now, random := a.random,
    classifier := a.classifier }

def billingOf (b : Billing) (a : BillingAsk) : BillingQuery :=
  { billing := b, user := a.user, counters := a.counters, balance := a.balance,
    requests := a.requests, tokens := a.tokens }

/-! ### The example config -/

def prov (n : String) (m : Module) : ProviderCfg :=
  { name := n, module := m, endpoint := Endpoint.url "https://example.test", key := "KEY",
    dataCollection := true }

def caps (emb : Bool) : Capabilities :=
  { tools := false, vision := false, reasoning := false, context := 8000, maxOutput := 1000,
    embeddings := emb }

def price0 : Price :=
  { input := ⟨1, 1⟩, output := ⟨2, 1⟩, cacheRead := ⟨0, 1⟩, cacheWrite := ⟨0, 1⟩,
    reasoning := none, tiers := [] }

def mdl (n : String) (emb : Bool) : ModelCfg :=
  { name := n, capabilities := caps emb, efforts := [], price := price0, bytesPerToken := none }

def dep (model provider name : String) : DeploymentCfg :=
  { model := model, provider := provider, name := name, issuer := "iss", accountBound := false,
    rpm := none, tpm := none, timeout := none, ttftTimeout := none }

def overrides0 : OverridesCfg :=
  { order := false, allowFallbacks := false, sort := false, maxPrice := false,
    requireParameters := false, dataCollection := false }

/-- A config with one provider of every wire family, a chat model and an embeddings model. -/
def c0 : Config :=
  { version := 1,
    providers :=
      [ prov "oai" (Module.chat ReasoningCarrier.none PassBack.never),
        prov "resp" (Module.responses ResponsesHost.openai),
        prov "anth" (Module.anthropic AnthropicHost.anthropic),
        prov "gem" (Module.gemini GeminiHost.aiStudio),
        prov "inter" Module.geminiInteractions,
        { name := "conv", module := Module.bedrockConverse,
          endpoint := Endpoint.cloud "proj" "us-east-1", key := "KEY", dataCollection := true },
        prov "coh" Module.cohere,
        prov "mis" Module.mistral,
        prov "oll" Module.ollama ],
    models := [ mdl "chatm" false, mdl "embed" true ],
    deployments :=
      [ dep "chatm" "oai" "gpt", dep "embed" "oai" "text-embedding-small",
        dep "chatm" "resp" "x", dep "chatm" "anth" "x", dep "chatm" "gem" "x",
        dep "chatm" "inter" "x", dep "chatm" "conv" "x", dep "chatm" "coh" "x",
        dep "chatm" "mis" "x", dep "chatm" "oll" "x" ],
    routes := [],
    health := ⟨3, 60⟩,
    keys := [],
    overrides := overrides0 }

/-- The same config with an unsupported version: it fails its check. -/
def cBad : Config := { c0 with version := 2 }

/-! ### Embeddings requests -/

def embReq : Json :=
  obj [("model", str "embed"), ("input", arr [str "a", str "b"]), ("dimensions", num 256),
       ("encoding_format", str "base64")]

/-- An OpenAI embeddings answer reporting `n` prompt tokens. -/
def embBody (n : Nat) : Json :=
  obj [("object", str "list"),
       ("data", arr [obj [("object", str "embedding"), ("index", num 0),
                          ("embedding", arr [Json.num 5 1, Json.num 25 2])]]),
       ("model", str "text-embedding-small"),
       ("usage", obj [("prompt_tokens", num n), ("total_tokens", num n)])]

/-! ### Responses requests and replies -/

/-- A Responses request with `instructions`, an output limit and a reasoning effort, and the chat
request it is read into. -/
def respExample : Json :=
  obj [("model", str "smart"), ("instructions", str "be brief"), ("input", str "hi"),
       ("max_output_tokens", num 300), ("stream", Json.bool true),
       ("reasoning", obj [("effort", str "low")])]

def chatExample : Json :=
  obj [("model", str "smart"), ("messages", arr [msg "system" "be brief", msg "user" "hi"]),
       ("max_tokens", num 300), ("stream", Json.bool true), ("reasoning_effort", str "low")]

def respMin : Json := obj [("model", str "smart"), ("input", str "hi")]
def chatMin : Json := obj [("model", str "smart"), ("messages", arr [msg "user" "hi"])]

def respInstr : Json :=
  obj [("model", str "m"), ("instructions", str "sys"), ("input", str "q")]
def chatInstr : Json :=
  obj [("model", str "m"), ("messages", arr [msg "system" "sys", msg "user" "q"])]

def respMax : Json := obj [("model", str "m"), ("input", str "q"), ("max_output_tokens", num 1)]
def chatMax : Json :=
  obj [("model", str "m"), ("messages", arr [msg "user" "q"]), ("max_tokens", num 1)]

def respPrev : Json :=
  obj [("model", str "m"), ("input", str "q"), ("previous_response_id", str "resp_1")]

def respBuiltin : Json :=
  obj [("model", str "m"), ("input", str "q"), ("tools", arr [obj [("type", str "web_search")]])]

def errBody : Json :=
  obj [("error", obj [("message", str "bad"), ("type", str "invalid_request_error"),
                      ("param", Json.null), ("code", Json.null)])]

def reply400 : HttpReply := ⟨400, [], errBody⟩
def reply429 : HttpReply := ⟨429, [("retry-after", "3")], errBody⟩

/-- A chat.completions reply with text `t` and usage `p`, `q`. -/
def chatBody (id : String) (created : Nat) (model t : String) (p q : Nat) : Json :=
  obj [("id", str id), ("object", str "chat.completion"), ("created", num created),
       ("model", str model),
       ("choices", arr [obj [("index", num 0), ("message", msg "assistant" t),
                             ("finish_reason", str "stop")]]),
       ("usage", obj [("prompt_tokens", num p), ("completion_tokens", num q),
                      ("total_tokens", num (p + q))])]

def partText (p : Json) : String :=
  if get p "type" = some (str "output_text") then
    match get p "text" with
    | some (Json.str s) => s
    | _ => ""
  else ""

def itemText (it : Json) : String :=
  match get it "content" with
  | some (Json.arr ps) => String.join ((itemsList ps).map partText)
  | _ => ""

/-- The output text of a Responses answer: its `output_text` parts in order. -/
def outputText (body : Json) : String :=
  match get body "output" with
  | some (Json.arr xs) => String.join ((itemsList xs).map itemText)
  | _ => ""

/-- An SSE piece is the event `name` (with an `event:` line, or a data line whose first member is
the type). -/
def isEvent (name piece : String) : Bool :=
  ("event: " ++ name ++ "\n").isPrefixOf piece ||
    ("data: {\"type\":\"" ++ name ++ "\"").isPrefixOf piece

/-! ### Meter values -/

/-- `amount` (USD) in the unit, as an unreduced fraction; none: the unit has no USD value. -/
def conv : BillingUnit → Ratio → Option (Nat × Nat)
  | BillingUnit.usd, a => some (a.num, a.den)
  | BillingUnit.credits r, a =>
    if r.num = 0 ∨ r.den = 0 then none else some (a.num * r.den, a.den * r.num)
  | _, _ => none

/-- The sum of the converted amounts, unreduced (`(0, 1)` for none). -/
def sumConv (u : BillingUnit) : List Ratio → Nat × Nat
  | [] => (0, 1)
  | a :: as =>
    match conv u a, sumConv u as with
    | some (x, y), (n, d) => (x * d + n * y, y * d)
    | none, s => s

/-- A run of `meterValue` over amounts `as`, each step given the carry the previous one answered,
answering values `vs`. -/
def Runs (S : Forma.System Input Obs) (u : BillingUnit) : Ratio → List Ratio → List Nat → Prop
  | _, [], [] => True
  | c, a :: as, v :: vs =>
    ∃ c', S (Input.meterValue a u c Rounding.floor) (Obs.meterValue v c') ∧ Runs S u c' as vs
  | _, _, _ => False

/-- A stream after its start: feeds of `bs` in order, then the finish `e`; no step falls back;
`ps` the pieces of all those steps in order. -/
def StreamRun (S : Forma.System Input Obs) : StreamState → List ByteArray → StreamEnd →
    List String → Prop
  | st, [], e, ps => ∃ st', S (Input.streamFinish st e) (Obs.streamed st' ps none)
  | st, b :: bs, e, ps =>
    ∃ st' p1 p2, S (Input.streamFeed st b) (Obs.streamed st' p1 none) ∧
      StreamRun S st' bs e p2 ∧ ps = p1 ++ p2

/-! ### Constants -/

def zero : Ratio := ⟨0, 1⟩
def cent : BillingUnit := BillingUnit.credits ⟨1, 100⟩

/-! ## Helpers: number literals, usage counts, `convert` -/

/-! ### More JSON helpers -/

/-- A number literal kept as its text. -/
def lit (s : String) : Json := Json.numLit s

/-- `p` is a prefix of `s`. -/
def startsL : List Char → List Char → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => a == b && startsL as bs

/-- `p` occurs in `s`. -/
def occursL (p : List Char) : List Char → Bool
  | [] => p.isEmpty
  | c :: cs => startsL p (c :: cs) || occursL p cs

/-- The text `p` occurs in the string `s`. -/
def occurs (p s : String) : Bool := occursL p.toList s.toList

mutual
/-- The text `t` is somewhere in `j`: a number literal written `t`, or a string that contains `t`
(a tool call's arguments written as a string). -/
def textIn (t : String) : Json → Bool
  | Json.numLit s => s == t
  | Json.str s => occurs t s
  | Json.arr xs => textInItems t xs
  | Json.obj ms => textInMembers t ms
  | _ => false

def textInItems (t : String) : Json.Items → Bool
  | Json.Items.nil => false
  | Json.Items.cons x rest => textIn t x || textInItems t rest

def textInMembers (t : String) : Json.Members → Bool
  | Json.Members.nil => false
  | Json.Members.cons _ v rest => textIn t v || textInMembers t rest
end

mutual
/-- The number literal written `t` is somewhere in `j`, as a JSON value (not inside a string). -/
def litIn (t : String) : Json → Bool
  | Json.numLit s => s == t
  | Json.arr xs => litInItems t xs
  | Json.obj ms => litInMembers t ms
  | _ => false

def litInItems (t : String) : Json.Items → Bool
  | Json.Items.nil => false
  | Json.Items.cons x rest => litIn t x || litInItems t rest

def litInMembers (t : String) : Json.Members → Bool
  | Json.Members.nil => false
  | Json.Members.cons _ v rest => litIn t v || litInMembers t rest
end

/-- The text `t` is in what is observed: in the body of a native request or of a client reply, in a
piece of a client stream, in a chat request read from a Responses request. -/
def carries (t : String) : Obs → Bool
  | Obs.request r => textIn t r.body
  | Obs.client r => textIn t r.body
  | Obs.clientStream ps => ps.any (occurs t)
  | Obs.streamed _ ps _ => ps.any (occurs t)
  | Obs.chatRequest j => textIn t j
  | _ => false

/-- The number literal written `t` is in the body of a native request, as a JSON value. -/
def carriesLit (t : String) : Obs → Bool
  | Obs.request r => litIn t r.body
  | _ => false

/-! ### Kinds of answers -/

/-- Whatever `S` answers to `i` satisfies `p`. -/
def Answers (S : Forma.System Input Obs) (i : Input) (p : Obs → Bool) : Prop :=
  ∀ o, S i o → p o = true

def isRequest : Obs → Bool
  | Obs.request _ => true
  | _ => false

def isClient200 : Obs → Bool
  | Obs.client r => r.status == 200
  | _ => false

def isClientStream : Obs → Bool
  | Obs.clientStream _ => true
  | _ => false

def isTurn : Obs → Bool
  | Obs.turn _ _ _ => true
  | _ => false

def isChatRequest : Obs → Bool
  | Obs.chatRequest _ => true
  | _ => false

def isLoaded : Obs → Bool
  | Obs.loaded _ => true
  | _ => false

/-- `usage_invalid` of `usage`, whatever the path. -/
def isInvalid : Obs → Bool
  | Obs.usageError (UsageError.invalid _) => true
  | _ => false

/-- `usage_invalid` of `charge`, whatever the path. -/
def isChargeInvalid : Obs → Bool
  | Obs.chargeError (ChargeError.usage (UsageError.invalid _)) => true
  | _ => false

/-- A usage record whose input count is `n`. -/
def inputIs (n : Nat) : Obs → Bool
  | Obs.usage u _ _ => u.input == n
  | _ => false

/-- A charge record whose metered input count is `n`. -/
def chargedInput (n : Nat) : Obs → Bool
  | Obs.charged r => r.metered.tokens.input == n
  | _ => false

/-- A `usageError (inconsistent _)`. -/
def isInconsistent : Obs → Bool
  | Obs.usageError (UsageError.inconsistent _) => true
  | _ => false

/-- The `param` of an OpenAI-shaped error body `{"error": {..., "param": ...}}`. -/
def errParam (body : Json) : Option Json :=
  match get body "error" with
  | some e => get e "param"
  | none => none

/-- The 400 error naming the member `k`: a client reply whose error body names it, or a neutral
error with status 400 and that `param`. -/
def is400Param (k : String) : Obs → Bool
  | Obs.client r => r.status == 400 && decide (errParam r.body = some (str k))
  | Obs.error e => e.status == 400 && decide (e.param = some k)
  | _ => false

/-- A turn with a call of tool `f` whose arguments are exactly `args`. -/
def callsWith (args : Json.Members) : Obs → Bool
  | Obs.turn tu _ _ => tu.parts.any fun p =>
      match p.common with
      | Common.toolCall _ name a => name == "f" && decide (a = args)
      | _ => false
  | _ => false

/-! ### Token counts -/

/-- `x` is the whole number `n` as a usage reading reads it: `null` (an absent or null count is
read as 0), or `num (n * 10^e) e` (`12`, `12.0`, `1.2e1` are read as 12). -/
def Denotes (x : Json) (n : Nat) : Prop :=
  (x = Json.null ∧ n = 0) ∨ ∃ e : Nat, x = Json.num (Int.ofNat (n * 10 ^ e)) e

/-- A count that is present and is not a whole number below 2^53: negative, fractional, 2^53 or
more, a number literal kept as text, a string, a boolean, an array or an object. `null` is not. -/
def invalidCount (x : Json) : Prop :=
  x ≠ Json.null ∧ ∀ n : Nat, n < 2 ^ 53 → ∀ e : Nat, x ≠ Json.num (Int.ofNat (n * 10 ^ e)) e

/-- Counts that are not whole numbers below 2^53. -/
def badCounts : List Json :=
  [ Json.num (-1) 0, Json.num (-1000000) 0, Json.num 125 1, Json.num 1 3,
    num 9007199254740992, Json.num 90071992547409920 1, Json.num (10 ^ 30) 0,
    lit "1e99999", lit "1e-10000", lit "0e99999", str "10", Json.bool true, Json.bool false,
    arr [], arr [num 10], obj [], obj [("n", num 10)] ]

/-- Counts that are whole numbers below 2^53, with the number each is read as. -/
def goodCounts : List (Json × Nat) :=
  [ (num 0, 0), (num 10, 10), (Json.num 120 1, 12), (Json.num 0 7, 0),
    (num 9007199254740991, 9007199254740991), (Json.num 90071992547409910 1, 9007199254740991) ]

/-- Invalid counts as a provider writes them in a stream's text. -/
def badTexts : List String :=
  [ "-1", "12.5", "0.001", "9007199254740992", "9007199254740992.0", "1E16", "1e30", "1e99999",
    "1e999999", "0e99999", "1e-10000", "\"10\"", "true", "[]", "{}" ]

/-- Valid counts as written in a stream's text, with the number each is read as. -/
def goodTexts : List (String × Nat) :=
  [ ("0", 0), ("10", 10), ("12.0", 12), ("1.2e1", 12), ("-0", 0), ("1e3", 1000),
    ("9007199254740991", 9007199254740991), ("9.007199254740991e15", 9007199254740991) ]

/-! ### Billing section, profiles, conversation -/

def plan0 : PlanCfg :=
  { name := "free", limits := [], rpm := none, tpm := none, routes := none, overdraft := ⟨0, 1⟩,
    prepaid := false }

def user0 : UserCfg :=
  { id := "u1", plan := "free", account := none, limits := [], rpm := none, tpm := none,
    frozen := false, anchor := 0 }

/-- A billing section in USD with one plan without limits and one user of it. -/
def b0 : Billing :=
  { unit := BillingUnit.usd, plans := [plan0], accounts := [], users := [user0], keys := [],
    defaultPlan := none, prices := { markupPercent := ⟨0, 1⟩, models := [], routes := [] },
    costs := [] }

/-- The charge query of user `u1` for what deployment `d` answered. -/
def qOn (d : String) (r : NativeResponse) : ChargeQuery :=
  { user := UserRef.id "u1", route := "smart", deployment := d, response := r,
    requestId := "req-1", time := 0, labels := [] }

def q0 (r : NativeResponse) : ChargeQuery := qOn "oai/gpt" r

/-- A plain OpenAI chat-completions target (the neutral effort `none`, which a request without
`reasoning_effort` asks for, is mapped: without it every request is refused). -/
def p0 : Profile :=
  { module := Module.chat ReasoningCarrier.none PassBack.never, issuer := "openai",
    account := "acct", model := "gpt", modelFamily := "gpt", accountBound := false,
    modelRule := ModelRule.any, efforts := [(Effort.none, "none")],
    foreignReasoning := ForeignReasoning.drop, hideProvider := false, contextLimit := 1000000 }

/-- Anthropic's own Messages API. -/
def pA : Profile :=
  { module := Module.anthropic AnthropicHost.anthropic, issuer := "anthropic",
    account := "acct", model := "claude", modelFamily := "claude", accountBound := false,
    modelRule := ModelRule.any, efforts := [(Effort.none, "none")],
    foreignReasoning := ForeignReasoning.drop, hideProvider := false, contextLimit := 1000000 }

def stamp0 : ReplyMeta := { id := "chatcmpl-gw1", created := 1700000000 }

def toolF : Tool := { name := "f", description := "d", inputSchema := obj [("type", str "object")] }

/-- The conversation the decoded answers answer: one user turn, tool `f` declared. -/
def conv0 : Conversation :=
  { system := [], tools := [toolF],
    turns := [{ role := Role.user,
                parts := [{ common := Common.text "hi", sealed := none, cacheBreakpoint := false }] }] }

/-! ### Provider answers with usage -/

/-- An OpenAI chat completion with usage object `u`. -/
def chatBodyU (u : Json) : Json :=
  obj [("id", str "chatcmpl-1"), ("object", str "chat.completion"), ("created", num 0),
       ("model", str "gpt"),
       ("choices", arr [obj [("index", num 0), ("message", msg "assistant" "hi"),
                             ("finish_reason", str "stop")]]),
       ("usage", u)]

/-- Prompt and completion counts `p`, `c`. -/
def chatU (p c : Json) : Json := chatBodyU (obj [("prompt_tokens", p), ("completion_tokens", c)])

/-- The same with a `total_tokens` member `t`. -/
def chatT (p c t : Json) : Json :=
  chatBodyU (obj [("prompt_tokens", p), ("completion_tokens", c), ("total_tokens", t)])

/-- An OpenAI chat completion that reports no usage. -/
def chatNoUsage : Json :=
  obj [("id", str "chatcmpl-1"), ("object", str "chat.completion"), ("created", num 0),
       ("model", str "gpt"),
       ("choices", arr [obj [("index", num 0), ("message", msg "assistant" "hi"),
                             ("finish_reason", str "stop")]])]

/-- An Anthropic message with usage object `u`. -/
def anthBody (u : Json) : Json :=
  obj [("id", str "msg_1"), ("type", str "message"), ("role", str "assistant"),
       ("model", str "claude"), ("content", arr [obj [("type", str "text"), ("text", str "hi")]]),
       ("stop_reason", str "end_turn"), ("stop_sequence", Json.null), ("usage", u)]

def anthU (i o : Json) : Json := anthBody (obj [("input_tokens", i), ("output_tokens", o)])

/-- Anthropic usage with its cache counts: input `i`, cache writes `w`
(`cache_creation_input_tokens`), cache reads `r` (`cache_read_input_tokens`), output `o`. -/
def anthC (i w r o : Json) : Json :=
  anthBody (obj [("input_tokens", i), ("cache_creation_input_tokens", w),
                 ("cache_read_input_tokens", r), ("output_tokens", o)])

/-- A Gemini generateContent answer with `usageMetadata` `u`. -/
def gemBody (u : Json) : Json :=
  obj [("candidates", arr [obj [("content", obj [("role", str "model"),
                                                 ("parts", arr [obj [("text", str "hi")]])]),
                                ("finishReason", str "STOP"), ("index", num 0)]]),
       ("usageMetadata", u), ("modelVersion", str "x")]

/-- Each module's answer with input count `i`, output count `o` and total `t` where the module
writes a total. -/
def gemU (i o t : Json) : Json :=
  gemBody (obj [("promptTokenCount", i), ("candidatesTokenCount", o), ("totalTokenCount", t)])

/-- An OpenAI Responses answer with usage object `u`. -/
def respBody (u : Json) : Json :=
  obj [("id", str "resp_1"), ("object", str "response"), ("created_at", num 0),
       ("status", str "completed"), ("model", str "x"),
       ("output", arr [obj [("type", str "message"), ("id", str "msg_1"),
                            ("status", str "completed"), ("role", str "assistant"),
                            ("content", arr [obj [("type", str "output_text"), ("text", str "hi"),
                                                  ("annotations", arr [])]])]]),
       ("usage", u)]

def respU (i o t : Json) : Json :=
  respBody (obj [("input_tokens", i), ("output_tokens", o), ("total_tokens", t)])

def convU (i o t : Json) : Json :=
  obj [("output", obj [("message", obj [("role", str "assistant"),
                                        ("content", arr [obj [("text", str "hi")]])])]),
       ("stopReason", str "end_turn"),
       ("usage", obj [("inputTokens", i), ("outputTokens", o), ("totalTokens", t)]),
       ("metrics", obj [("latencyMs", num 100)])]

/-- A Cohere v2 chat answer (the counts in both of its usage objects). -/
def cohU (i o _t : Json) : Json :=
  obj [("id", str "c1"), ("finish_reason", str "COMPLETE"),
       ("message", obj [("role", str "assistant"),
                        ("content", arr [obj [("type", str "text"), ("text", str "hi")]])]),
       ("usage", obj [("billed_units", obj [("input_tokens", i), ("output_tokens", o)]),
                      ("tokens", obj [("input_tokens", i), ("output_tokens", o)])])]

def ollU (i o _t : Json) : Json :=
  obj [("model", str "x"), ("created_at", str "2026-01-01T00:00:00Z"),
       ("message", msg "assistant" "hi"), ("done", Json.bool true), ("done_reason", str "stop"),
       ("prompt_eval_count", i), ("eval_count", o)]

def interU (i o t : Json) : Json :=
  obj [("id", str "int_1"), ("status", str "completed"),
       ("outputs", arr [obj [("type", str "text"), ("text", str "hi")]]),
       ("usage", obj [("total_input_tokens", i), ("total_output_tokens", o),
                      ("total_tokens", t)])]

def chatM (i o t : Json) : Json := chatT i o t
def anthM (i o _t : Json) : Json := anthU i o

/-- An OpenAI embeddings answer reporting prompt count `p` and total `t`. -/
def embU (p t : Json) : Json :=
  obj [("object", str "list"),
       ("data", arr [obj [("object", str "embedding"), ("index", num 0),
                          ("embedding", arr [Json.num 5 1, Json.num 25 2])]]),
       ("model", str "text-embedding-small"),
       ("usage", obj [("prompt_tokens", p), ("total_tokens", t)])]

/-- Every module of the example config, by deployment, with an answer of that module. -/
def moduleAnswers : List (String × (Json → Json → Json → Json)) :=
  [ ("oai/gpt", chatM), ("mis/x", chatM), ("anth/x", anthM), ("gem/x", gemU), ("resp/x", respU),
    ("conv/x", convU), ("coh/x", cohU), ("oll/x", ollU), ("inter/x", interU) ]

/-- An OpenAI chat stream whose usage chunk has the prompt count written `pt`. -/
def chatStream (pt : String) : List String :=
  [ "data: {\"id\":\"c1\",\"object\":\"chat.completion.chunk\",\"created\":0,\"model\":\"gpt\",\"choices\":[{\"index\":0,\"delta\":{\"role\":\"assistant\",\"content\":\"hi\"},\"finish_reason\":null}]}\n\n",
    "data: {\"id\":\"c1\",\"object\":\"chat.completion.chunk\",\"created\":0,\"model\":\"gpt\",\"choices\":[{\"index\":0,\"delta\":{},\"finish_reason\":\"stop\"}]}\n\n",
    "data: {\"id\":\"c1\",\"object\":\"chat.completion.chunk\",\"created\":0,\"model\":\"gpt\",\"choices\":[],\"usage\":{\"prompt_tokens\":" ++ pt ++ ",\"completion_tokens\":5}}\n\n",
    "data: [DONE]\n\n" ]

/-- An Anthropic stream whose `message_start` usage has the input count written `it`; the output
count comes in `message_delta`. -/
def anthStream (it : String) : List String :=
  [ "event: message_start\ndata: {\"type\":\"message_start\",\"message\":{\"id\":\"msg_1\",\"type\":\"message\",\"role\":\"assistant\",\"model\":\"claude\",\"content\":[],\"stop_reason\":null,\"stop_sequence\":null,\"usage\":{\"input_tokens\":" ++ it ++ ",\"output_tokens\":1}}}\n\n",
    "event: content_block_start\ndata: {\"type\":\"content_block_start\",\"index\":0,\"content_block\":{\"type\":\"text\",\"text\":\"\"}}\n\n",
    "event: content_block_delta\ndata: {\"type\":\"content_block_delta\",\"index\":0,\"delta\":{\"type\":\"text_delta\",\"text\":\"hi\"}}\n\n",
    "event: content_block_stop\ndata: {\"type\":\"content_block_stop\",\"index\":0}\n\n",
    "event: message_delta\ndata: {\"type\":\"message_delta\",\"delta\":{\"stop_reason\":\"end_turn\",\"stop_sequence\":null},\"usage\":{\"output_tokens\":5}}\n\n",
    "event: message_stop\ndata: {\"type\":\"message_stop\"}\n\n" ]

def sse (chunks : List String) : NativeResponse := NativeResponse.stream (StreamInput.text chunks)

/-! ### Tool calls and number literals -/

/-- Number literals with an exponent of 50 or more: of either sign, with a `+`, leading zeros, a
fraction, a capital `E`, a zero mantissa. -/
def bigLits : List String :=
  ["1e99999", "1e999999", "-2.5E-10000", "1e+010000", "1E50", "0e99999", "1.5e50",
   "-1e-50"]

/-- The literals the carrying laws are checked with: two plain ones, one with a negative mantissa
and exponent, one with a `+` and leading zeros. -/
def carriedLits : List String := ["1e99999", "1e999999", "-2.5E-10000", "1e+010000"]

/-- How a number literal is read: with an exponent of 50 or more (as written, sign and leading
zeros aside) it is kept as its text, with a smaller one it is read as its number. -/
def readTable : List (String × Json) :=
  (bigLits.map fun s => (s, lit s)) ++
  [ ("1e050", lit "1e050"), ("1e50", lit "1e50"),
    ("1e49", Json.num (10 ^ 49) 0), ("1e049", Json.num (10 ^ 49) 0),
    ("1e3", Json.num 1000 0), ("1.2e1", Json.num 12 0), ("1e00005", Json.num 100000 0),
    ("1e-49", Json.num 1 49),
    ("123456789012345678901234567890", Json.num 123456789012345678901234567890 0) ]

/-- The arguments `{"a":L}` as a string. -/
def argsOf (l : String) : String := "{\"a\":" ++ l ++ "}"

/-- The same, escaped as the inside of a JSON string in a stream's text. -/
def argsEsc (l : String) : String := "{\\\"a\\\":" ++ l ++ "}"

/-- Tool `f` with a number schema bounded by `bound`. -/
def toolDef (bound : Json) : Json :=
  obj [("type", str "function"),
       ("function", obj [("name", str "f"), ("description", str "d"),
         ("parameters", obj [("type", str "object"),
           ("properties", obj [("a", obj [("type", str "number"), ("maximum", bound)])])])])]

/-- An assistant message calling `f` with arguments `args` (content null, or absent). -/
def callMsg (withNull : Bool) (args : String) : Json :=
  obj ([("role", str "assistant")] ++ (if withNull then [("content", Json.null)] else []) ++
       [("tool_calls", arr [obj [("id", str "call_1"), ("type", str "function"),
          ("function", obj [("name", str "f"), ("arguments", str args)])]])])

def toolMsg : Json := obj [("role", str "tool"), ("tool_call_id", str "call_1"), ("content", str "ok")]

/-- A client request whose history holds a call of `f` with arguments `args`, `f` declared with
schema bound `bound`. -/
def callReq (withNull : Bool) (args : String) (bound : Json) : Json :=
  obj [("model", str "gpt"), ("max_tokens", num 100),
       ("messages", arr [msg "user" "hi", callMsg withNull args, toolMsg]),
       ("tools", arr [toolDef bound])]

/-- A client request declaring `f`. -/
def toolsReq (stream : Bool) : Json :=
  obj ([("model", str "gpt"), ("max_tokens", num 100)] ++
       (if stream then [("stream", Json.bool true)] else []) ++
       [("messages", arr [msg "user" "hi"]), ("tools", arr [toolDef (num 1)])])

/-- A client request whose member `k` is `v` (with `max_tokens` 100 when `k` is another member). -/
def numReq (stream : Bool) (k : String) (v : Json) : Json :=
  obj ([("model", str "gpt"), ("messages", arr [msg "user" "hi"])] ++
       (if k = "max_tokens" then [] else [("max_tokens", num 100)]) ++
       (if stream then [("stream", Json.bool true)] else []) ++ [(k, v)])

/-- An OpenAI chat completion calling `f` with arguments `args`. -/
def oaiCall (args : String) : Json :=
  obj [("id", str "chatcmpl-1"), ("object", str "chat.completion"), ("created", num 0),
       ("model", str "gpt"),
       ("choices", arr [obj [("index", num 0),
          ("message", obj [("role", str "assistant"), ("content", Json.null),
             ("tool_calls", arr [obj [("id", str "call_1"), ("type", str "function"),
                ("function", obj [("name", str "f"), ("arguments", str args)])]])]),
          ("finish_reason", str "tool_calls")]]),
       ("usage", obj [("prompt_tokens", num 10), ("completion_tokens", num 5),
                      ("total_tokens", num 15)])]

/-- An Anthropic message calling `f` with input `input`. -/
def anthCall (input : Json) : Json :=
  obj [("id", str "msg_1"), ("type", str "message"), ("role", str "assistant"),
       ("model", str "claude"),
       ("content", arr [obj [("type", str "tool_use"), ("id", str "toolu_1"), ("name", str "f"),
                             ("input", input)]]),
       ("stop_reason", str "tool_use"), ("stop_sequence", Json.null),
       ("usage", obj [("input_tokens", num 10), ("output_tokens", num 5)])]

/-- An OpenAI chat stream calling `f` with arguments `{"a":L}`, then its usage. -/
def chatCallStream (l : String) : List String :=
  [ "data: {\"id\":\"c1\",\"object\":\"chat.completion.chunk\",\"created\":0,\"model\":\"gpt\",\"choices\":[{\"index\":0,\"delta\":{\"role\":\"assistant\",\"content\":null,\"tool_calls\":[{\"index\":0,\"id\":\"call_1\",\"type\":\"function\",\"function\":{\"name\":\"f\",\"arguments\":\"\"}}]},\"finish_reason\":null}]}\n\n",
    "data: {\"id\":\"c1\",\"object\":\"chat.completion.chunk\",\"created\":0,\"model\":\"gpt\",\"choices\":[{\"index\":0,\"delta\":{\"tool_calls\":[{\"index\":0,\"function\":{\"arguments\":\"" ++ argsEsc l ++ "\"}}]},\"finish_reason\":null}]}\n\n",
    "data: {\"id\":\"c1\",\"object\":\"chat.completion.chunk\",\"created\":0,\"model\":\"gpt\",\"choices\":[{\"index\":0,\"delta\":{},\"finish_reason\":\"tool_calls\"}]}\n\n",
    "data: {\"id\":\"c1\",\"object\":\"chat.completion.chunk\",\"created\":0,\"model\":\"gpt\",\"choices\":[],\"usage\":{\"prompt_tokens\":10,\"completion_tokens\":5,\"total_tokens\":15}}\n\n",
    "data: [DONE]\n\n" ]

/-- An Anthropic stream calling `f`, its input arriving as the `input_json_delta` `{"a":L}`. -/
def anthCallStream (l : String) : List String :=
  [ "event: message_start\ndata: {\"type\":\"message_start\",\"message\":{\"id\":\"msg_1\",\"type\":\"message\",\"role\":\"assistant\",\"model\":\"claude\",\"content\":[],\"stop_reason\":null,\"stop_sequence\":null,\"usage\":{\"input_tokens\":10,\"output_tokens\":1}}}\n\n",
    "event: content_block_start\ndata: {\"type\":\"content_block_start\",\"index\":0,\"content_block\":{\"type\":\"tool_use\",\"id\":\"toolu_1\",\"name\":\"f\",\"input\":{}}}\n\n",
    "event: content_block_delta\ndata: {\"type\":\"content_block_delta\",\"index\":0,\"delta\":{\"type\":\"input_json_delta\",\"partial_json\":\"" ++ argsEsc l ++ "\"}}\n\n",
    "event: content_block_stop\ndata: {\"type\":\"content_block_stop\",\"index\":0}\n\n",
    "event: message_delta\ndata: {\"type\":\"message_delta\",\"delta\":{\"stop_reason\":\"tool_use\",\"stop_sequence\":null},\"usage\":{\"output_tokens\":5}}\n\n",
    "event: message_stop\ndata: {\"type\":\"message_stop\"}\n\n" ]

/-- A Responses request whose input holds a call of `f` with arguments `args` and its output
(the user's message with or without `"type": "message"`). -/
def respCallReq (typed : Bool) (args : String) : Json :=
  obj [("model", str "m"),
       ("input", arr [obj ((if typed then [("type", str "message")] else []) ++
                           [("role", str "user"), ("content", str "hi")]),
                      obj [("type", str "function_call"), ("call_id", str "call_1"),
                           ("name", str "f"), ("arguments", str args)],
                      obj [("type", str "function_call_output"), ("call_id", str "call_1"),
                           ("output", str "ok")]]),
       ("tools", arr [obj [("type", str "function"), ("name", str "f"),
                           ("parameters", obj [("type", str "object")])]])]

/-- `[[...[1]...]]` and `{"a":{"a":...1}}`, `n` deep. -/
def deepArr : Nat → String
  | 0 => "1"
  | n + 1 => "[" ++ deepArr n ++ "]"

def deepObj : Nat → String
  | 0 => "1"
  | n + 1 => "{\"a\":" ++ deepObj n ++ "}"

/-- `[1,1,...,1]` with `n + 1` elements. -/
def wideArr (n : Nat) : String := "[" ++ wideItems n ++ "]"
where
  wideItems : Nat → String
    | 0 => "1"
    | n + 1 => "1," ++ wideItems n

/-- `{"b..ba":1,...,"a":1}`: `n + 1` members with distinct names. -/
def wideObj (n : Nat) : String := "{" ++ wideMembers n ++ "}"
where
  key : Nat → String
    | 0 => "a"
    | n + 1 => "b" ++ key n
  wideMembers : Nat → String
    | 0 => "\"a\":1"
    | n + 1 => "\"" ++ key (n + 1) ++ "\":1," ++ wideMembers n

/-! ### Conversion -/

/-- `amount` converted in direction `d`, as an unreduced fraction; none: the unit has no USD
value. -/
def convD : BillingUnit → Direction → Ratio → Option (Nat × Nat)
  | BillingUnit.usd, _, a => some (a.num, a.den)
  | BillingUnit.credits r, Direction.toUnit, a =>
    if r.num = 0 ∨ r.den = 0 then none else some (a.num * r.den, a.den * r.num)
  | BillingUnit.credits r, Direction.toUsd, a =>
    if r.num = 0 ∨ r.den = 0 then none else some (a.num * r.num, a.den * r.den)
  | _, _, _ => none

/-- A unit with a USD value: `usd`, or credits of a positive rate. -/
def HasUsdValue (u : BillingUnit) : Prop :=
  u = BillingUnit.usd ∨ ∃ r : Ratio, u = BillingUnit.credits r ∧ 0 < r.num ∧ 0 < r.den

def zeroDen : Obs := Obs.ledgerError (LedgerError.zeroDenominator "amount")

def invalidAt (path : String) : Obs := Obs.usageError (UsageError.invalid path)
def chargeInvalidAt (path : String) : Obs :=
  Obs.chargeError (ChargeError.usage (UsageError.invalid path))
def oai (j : Json) : Input := Input.usage c0 "oai/gpt" (NativeResponse.body j)
def anth (j : Json) : Input := Input.usage c0 "anth/x" (NativeResponse.body j)


/-! ## Helpers: stream reports, estimated charges, parameters, usage, ids -/

/-! ### JSON search -/

/-- `j` is `t`, numbers compared by value (`0.37` written `37e-2` or `370e-3` is the same number). -/
def numEq (t j : Json) : Bool :=
  match t, j with
  | Json.num m e, Json.num m' e' => decide (m * (10 : Int) ^ e' = m' * (10 : Int) ^ e)
  | _, _ => decide (j = t)

mutual
/-- The value `t` is `j` or somewhere inside it, as an element or a member's value. -/
def valIn (t : Json) : Json → Bool
  | Json.arr xs => decide (Json.arr xs = t) || valInItems t xs
  | Json.obj ms => decide (Json.obj ms = t) || valInMembers t ms
  | j => numEq t j

def valInItems (t : Json) : Json.Items → Bool
  | Json.Items.nil => false
  | Json.Items.cons x rest => valIn t x || valInItems t rest

def valInMembers (t : Json) : Json.Members → Bool
  | Json.Members.nil => false
  | Json.Members.cons _ v rest => valIn t v || valInMembers t rest
end

mutual
/-- A member named `k` whose value is `v` is somewhere in `j`. -/
def pairIn (k : String) (v : Json) : Json → Bool
  | Json.arr xs => pairInItems k v xs
  | Json.obj ms => pairInMembers k v ms
  | _ => false

def pairInItems (k : String) (v : Json) : Json.Items → Bool
  | Json.Items.nil => false
  | Json.Items.cons x rest => pairIn k v x || pairInItems k v rest

def pairInMembers (k : String) (v : Json) : Json.Members → Bool
  | Json.Members.nil => false
  | Json.Members.cons k' v' rest => (k' == k && numEq v v') || pairIn k v v' || pairInMembers k v rest
end

mutual
/-- A member named `k` is somewhere in `j`. -/
def keyIn (k : String) : Json → Bool
  | Json.arr xs => keyInItems k xs
  | Json.obj ms => keyInMembers k ms
  | _ => false

def keyInItems (k : String) : Json.Items → Bool
  | Json.Items.nil => false
  | Json.Items.cons x rest => keyIn k x || keyInItems k rest

def keyInMembers (k : String) : Json.Members → Bool
  | Json.Members.nil => false
  | Json.Members.cons k' v rest => k' == k || keyIn k v || keyInMembers k rest
end

/-- The member `k` of the member `o` of `j`. -/
def get2 (j : Json) (o k : String) : Option Json :=
  match get j o with
  | some x => get x k
  | none => none

/-- `j` has a member `k` equal to `v` (numbers by value). -/
def at1 (k : String) (v : Json) (j : Json) : Bool :=
  match get j k with
  | some x => numEq v x
  | none => false

/-- `j` has a member `o` with a member `k` equal to `v` (numbers by value). -/
def at2 (o k : String) (v : Json) (j : Json) : Bool :=
  match get2 j o k with
  | some x => numEq v x
  | none => false

def keysOfMembers : Json.Members → List String
  | Json.Members.nil => []
  | Json.Members.cons k _ rest => k :: keysOfMembers rest

/-- The keys of an object's members in order (none for any other value). -/
def keysOf : Json → List String
  | Json.obj ms => keysOfMembers ms
  | _ => []

/-- No string twice. -/
def distinct : List String → Bool
  | [] => true
  | k :: ks => !ks.contains k && distinct ks

/-- The first choice of a chat completion. -/
def firstChoice (j : Json) : Option Json :=
  match get j "choices" with
  | some (Json.arr (Json.Items.cons c _)) => some c
  | _ => none

/-! ### Kinds of answers -/

/-- A native request whose body satisfies `p`. -/
def requestWith (p : Json → Bool) : Obs → Bool
  | Obs.request r => p r.body
  | _ => false

/-- A chat request read from a Responses request, satisfying `p`. -/
def chatRequestWith (p : Json → Bool) : Obs → Bool
  | Obs.chatRequest j => p j
  | _ => false

/-- The answer carries member `k`: a native request whose body shows its mark, or the 400 naming
`k`. -/
def carriedOrRefused (k : String) (mark : Json → Bool) : Obs → Bool
  | Obs.request r => mark r.body
  | o => is400Param k o

/-- The refusal of a member `k` the target has no equivalent for: a client reply of status 400 whose
error has type `unsupported_feature`, param `k` and gateway rule `unsupported_for_target`; or the
neutral error of class `unsupportedFeature`, status 400, gateway rule `unsupported_for_target` and
param `k`. -/
def isRefusal (k : String) : Obs → Bool
  | Obs.client r =>
    r.status == 400 && decide (get2 r.body "error" "type" = some (str "unsupported_feature")) &&
      decide (errParam r.body = some (str k)) &&
      decide ((get2 r.body "error" "provant").bind (fun x => get x "rule") =
        some (str "unsupported_for_target"))
  | Obs.error e =>
    decide (e.cls = ErrorClass.unsupportedFeature) && e.status == 400 &&
      decide (e.param = some k) && decide (e.origin = Origin.gateway "unsupported_for_target")
  | _ => false

/-- The 400 `invalid_request` error naming the member `k` (a malformed value). -/
def isInvalidReq (k : String) : Obs → Bool
  | Obs.client r =>
    r.status == 400 &&
      (decide (get2 r.body "error" "type" = some (str "invalid_request")) ||
        decide (get2 r.body "error" "type" = some (str "invalid_request_error"))) &&
      decide (errParam r.body = some (str k))
  | _ => false

/-- A 200 client reply whose `usage` has `prompt` prompt tokens, `completion` completion tokens,
their sum as `total_tokens`, and `cached` of the prompt tokens as
`prompt_tokens_details.cached_tokens`. -/
def usageShows (prompt completion cached : Nat) : Obs → Bool
  | Obs.client r =>
    r.status == 200 &&
    (match get r.body "usage" with
     | some u =>
       decide (get u "prompt_tokens" = some (num prompt)) &&
       decide (get u "completion_tokens" = some (num completion)) &&
       decide (get u "total_tokens" = some (num (prompt + completion))) &&
       decide (get2 u "prompt_tokens_details" "cached_tokens" = some (num cached))
     | none => false)
  | _ => false

/-- A client reply whose `usage` has `n` reasoning tokens
(`completion_tokens_details.reasoning_tokens`). -/
def reasoningShows (n : Nat) : Obs → Bool
  | Obs.client r =>
    match get r.body "usage" with
    | some u => decide (get2 u "completion_tokens_details" "reasoning_tokens" = some (num n))
    | none => false
  | _ => false

/-- A decoded turn whose usage counts `i` prompt tokens, `o` completion tokens, `c` cache reads. -/
def turnUsage (i o c : Nat) : Obs → Bool
  | Obs.turn _ _ u =>
    decide (u.inputTokens = some i) && decide (u.outputTokens = some o) &&
      decide (u.cachedInputTokens = some c)
  | _ => false

/-- A client reply showing the stamp `s`: `id` and `created` verbatim. -/
def stampShown (s : ReplyMeta) : Obs → Bool
  | Obs.client r =>
    decide (get r.body "id" = some (str s.id)) && decide (get r.body "created" = some (num s.created))
  | _ => false

/-- What `charge` answers when a check fails: the config, the billing section, the user, the key or
the deployment. -/
def isCheckError : Obs → Bool
  | Obs.invalidConfig _ => true
  | Obs.invalidBilling _ => true
  | Obs.chargeError (ChargeError.unknownUser _) => true
  | Obs.chargeError (ChargeError.unknownKey _) => true
  | Obs.chargeError (ChargeError.usage (UsageError.unknownDeployment _)) => true
  | _ => false

/-- What `charge` answers to a body whose usage is missing, invalid or inconsistent. -/
def isUsageMissing : Obs → Bool
  | Obs.chargeError (ChargeError.usage UsageError.notReported) => true
  | Obs.chargeError (ChargeError.usage (UsageError.invalid _)) => true
  | Obs.chargeError (ChargeError.usage (UsageError.inconsistent _)) => true
  | _ => false

/-- The kinds of answer `charge` gives. -/
def isChargeAnswer : Obs → Bool
  | Obs.charged _ => true
  | Obs.chargeError _ => true
  | Obs.invalidConfig _ => true
  | Obs.invalidBilling _ => true
  | _ => false

/-! ### A target of every dialect -/

/-- A profile of module `m`, issuer `iss` and model `model`, the neutral effort `none` mapped (no
thinking). -/
def prof (m : Module) (iss model : String) : Profile :=
  { module := m, issuer := iss, account := "acct", model := model, modelFamily := model,
    accountBound := false, modelRule := ModelRule.any, efforts := [(Effort.none, "none")],
    foreignReasoning := ForeignReasoning.drop, hideProvider := false, contextLimit := 1000000 }

def pDS : Profile := prof (Module.chat ReasoningCarrier.none PassBack.never) "deepseek" "ds"
def pAV : Profile := prof (Module.anthropic AnthropicHost.vertex) "anthropic" "claude"
def pAB : Profile := prof (Module.anthropic AnthropicHost.bedrockInvoke) "anthropic" "claude"
def pG : Profile := prof (Module.gemini GeminiHost.aiStudio) "google" "gemini"
def pV : Profile := prof (Module.gemini GeminiHost.vertex) "google" "gemini"
def pR : Profile := prof (Module.responses ResponsesHost.openai) "openai" "gpt"
def pZ : Profile := prof (Module.responses ResponsesHost.azure) "azure" "gpt"
def pX : Profile := prof (Module.responses ResponsesHost.xai) "xai" "grok"
def pM : Profile := prof Module.mistral "mistral" "mistral"
def pI : Profile := prof Module.geminiInteractions "google" "gemini"
def pC : Profile := prof Module.bedrockConverse "aws" "claude"
def pH : Profile := prof Module.cohere "cohere" "command"
def pO : Profile := prof Module.ollama "ollama" "llama"

/-- A target of every module and host: the chat dialect (OpenAI, another issuer), Anthropic (its
own API, Vertex, Bedrock), Gemini (AI Studio, Vertex), Responses (OpenAI, Azure, xAI), Mistral,
Gemini Interactions, Bedrock Converse, Cohere, Ollama. -/
def profiles : List Profile := [p0, pDS, pA, pAV, pAB, pG, pV, pR, pZ, pX, pM, pI, pC, pH, pO]
def anthropics : List Profile := [pA, pAV, pAB]
def geminis : List Profile := [pG, pV]
def responsesTargets : List Profile := [pR, pZ, pX]

/-! ### Requests with parameters -/

/-- A chat request: one user message `hi`, the output limit 100 (Anthropic needs one), and `ms`. -/
def withMs (ms : List (String × Json)) : Json :=
  obj ([("model", str "gpt"), ("messages", arr [msg "user" "hi"]), ("max_tokens", num 100)] ++ ms)

/-- The same without an output limit. -/
def bareMs (ms : List (String × Json)) : Json :=
  obj ([("model", str "gpt"), ("messages", arr [msg "user" "hi"])] ++ ms)

/-- The same as `withMs`, with tool `f` declared. -/
def toolMs (ms : List (String × Json)) : Json :=
  obj ([("model", str "gpt"), ("messages", arr [msg "user" "hi"]), ("max_tokens", num 100),
        ("tools", arr [toolDef (num 1)])] ++ ms)

/-- A Responses request with input `q` and the members `ms`. -/
def respWith (ms : List (String × Json)) : Json :=
  obj ([("model", str "m"), ("input", str "q")] ++ ms)

/-- A JSON schema marked `QWZ`; a chat `json_schema` response format of it named `ZRF`; the
Responses `text.format` of it; the `json_object` format; a logit bias. -/
def schemaQ : Json := obj [("type", str "object"), ("description", str "QWZ")]
def formatQ : Json :=
  obj [("type", str "json_schema"), ("json_schema", obj [("name", str "ZRF"), ("schema", schemaQ)])]
def formatRQ : Json :=
  obj [("type", str "json_schema"), ("name", str "ZRF"), ("schema", schemaQ),
       ("strict", Json.bool true)]
def formatJson : Json := obj [("type", str "json_object")]
def biasQ : Json := obj [("50256", Json.num (-100) 0)]

/-- Members whose value asks for something, each with the mark that value leaves in a target request
that carries it (passed through or translated under any name). -/
def askingMembers : List (String × Json × (Json → Bool)) :=
  [ ("temperature", Json.num 37 2, valIn (Json.num 37 2)),
    ("top_p", Json.num 91 2, valIn (Json.num 91 2)),
    ("stop", arr [str "ZQX"], valIn (str "ZQX")),
    ("seed", num 4242, valIn (num 4242)),
    ("n", num 2, fun j => pairIn "n" (num 2) j || pairIn "candidateCount" (num 2) j),
    ("response_format", formatQ, valIn (str "QWZ")),
    ("logprobs", Json.bool true,
      fun j => pairIn "logprobs" (Json.bool true) j || pairIn "responseLogprobs" (Json.bool true) j),
    ("top_logprobs", num 13, valIn (num 13)),
    ("presence_penalty", Json.num 25 2, valIn (Json.num 25 2)),
    ("frequency_penalty", Json.num 75 2, valIn (Json.num 75 2)),
    ("logit_bias", biasQ, keyIn "50256") ]

/-- Members of a Responses request (and of its `text` and `reasoning`), each with the mark it leaves
in the chat request it is read into and the param that names it. -/
def respMembers : List (String × Json × (Json → Bool) × String) :=
  [ ("temperature", Json.num 37 2, valIn (Json.num 37 2), "temperature"),
    ("top_p", Json.num 91 2, valIn (Json.num 91 2), "top_p"),
    ("max_output_tokens", num 77, valIn (num 77), "max_output_tokens"),
    ("user", str "u-77", valIn (str "u-77"), "user"),
    ("store", Json.bool true, fun _ => false, "store"),
    ("metadata", obj [("k", str "v77")], valIn (str "v77"), "metadata"),
    ("service_tier", str "flex", valIn (str "flex"), "service_tier"),
    ("top_logprobs", num 13, valIn (num 13), "top_logprobs"),
    ("frobnicate", num 1, fun _ => false, "frobnicate"),
    ("text", obj [("format", formatRQ)], valIn (str "QWZ"), "text.format"),
    ("text", obj [("verbosity", str "low")], valIn (str "low"), "text.verbosity"),
    ("reasoning", obj [("effort", str "low")], valIn (str "low"), "reasoning.effort") ]

/-- Members whose value asks for nothing. -/
def nothingMembers : List (String × Json) :=
  [ ("temperature", Json.null), ("seed", Json.null), ("logit_bias", Json.null), ("n", num 1),
    ("logprobs", Json.bool false), ("response_format", obj [("type", str "text")]),
    ("parallel_tool_calls", Json.bool true), ("logit_bias", obj []), ("stop", arr []),
    ("presence_penalty", num 0), ("frequency_penalty", num 0) ]

/-- The standard members a chat-dialect target gets as they came. -/
def passMembers : List (String × Json) :=
  [ ("temperature", Json.num 37 2), ("top_p", Json.num 91 2), ("stop", arr [str "ZQX"]),
    ("seed", num 4242), ("n", num 1), ("response_format", formatJson), ("response_format", formatQ),
    ("logprobs", Json.bool true), ("top_logprobs", num 13), ("presence_penalty", Json.num 25 2),
    ("frequency_penalty", Json.num 75 2), ("logit_bias", biasQ), ("user", str "u-77") ]

/-- Per dialect, the members without a documented equivalent, each with a value that asks for
something. -/
def anthropicRefuses : List (String × Json) :=
  [ ("seed", num 4242), ("n", num 2), ("response_format", formatJson),
    ("presence_penalty", Json.num 25 2), ("frequency_penalty", Json.num 75 2),
    ("logprobs", Json.bool true), ("top_logprobs", num 13), ("logit_bias", biasQ) ]
def geminiRefuses : List (String × Json) :=
  [ ("logprobs", Json.bool true), ("top_logprobs", num 13), ("logit_bias", biasQ) ]
def responsesRefuses : List (String × Json) :=
  [ ("seed", num 4242), ("n", num 2), ("presence_penalty", Json.num 25 2),
    ("frequency_penalty", Json.num 75 2), ("logprobs", Json.bool true), ("top_logprobs", num 13),
    ("logit_bias", biasQ) ]
def mistralRefuses : List (String × Json) :=
  [ ("logprobs", Json.bool true), ("top_logprobs", num 13), ("logit_bias", biasQ) ]

/-- Malformed values of request members. -/
def malformedMembers : List (String × Json) :=
  [ ("seed", str "x"), ("seed", Json.num 15 1), ("n", num 0), ("n", str "x"),
    ("logprobs", str "yes"), ("top_logprobs", str "x"), ("presence_penalty", str "x"),
    ("frequency_penalty", str "x"), ("response_format", str "x"), ("logit_bias", str "x") ]

/-! ### Provider answers -/

/-- A Gemini answer: 100 prompt tokens of which 40 cached, 5 candidate and 7 thought tokens. -/
def gemCT : Json :=
  gemBody (obj [("promptTokenCount", num 100), ("cachedContentTokenCount", num 40),
                ("candidatesTokenCount", num 5), ("thoughtsTokenCount", num 7),
                ("totalTokenCount", num 112)])

/-- An OpenAI chat answer: 100 prompt tokens of which 40 cached, 20 completion tokens of which 7
reasoning. -/
def oaiDetails : Json :=
  chatBodyU (obj [("prompt_tokens", num 100), ("completion_tokens", num 20),
                  ("total_tokens", num 120),
                  ("prompt_tokens_details", obj [("cached_tokens", num 40)]),
                  ("completion_tokens_details", obj [("reasoning_tokens", num 7)])])

/-- A Responses answer with the same counts. -/
def respDetails : Json :=
  respBody (obj [("input_tokens", num 100), ("input_tokens_details", obj [("cached_tokens", num 40)]),
                 ("output_tokens", num 20),
                 ("output_tokens_details", obj [("reasoning_tokens", num 7)]),
                 ("total_tokens", num 120)])

/-- An OpenAI chat answer whose usage contradicts itself (20 cache reads of 10 prompt tokens). -/
def chatBadDetails : Json :=
  chatBodyU (obj [("prompt_tokens", num 10), ("completion_tokens", num 5),
                  ("prompt_tokens_details", obj [("cached_tokens", num 20)])])

/-- The `logprobs` of a choice, and an OpenAI chat answer whose choice carries them. -/
def lpObj : Json :=
  obj [("content", arr [obj [("token", str "hi"), ("logprob", Json.num (-5) 1),
                              ("bytes", arr [num 104, num 105]), ("top_logprobs", arr [])]])]
def chatLP : Json :=
  obj [("id", str "chatcmpl-1"), ("object", str "chat.completion"), ("created", num 0),
       ("model", str "gpt"),
       ("choices", arr [obj [("index", num 0), ("message", msg "assistant" "hi"),
                             ("logprobs", lpObj), ("finish_reason", str "stop")]]),
       ("usage", obj [("prompt_tokens", num 10), ("completion_tokens", num 5)])]

/-- An OpenAI stream whose usage chunk reports 100 prompt tokens (40 cached) and 20 completion
tokens (7 reasoning). -/
def chatStreamD : List String :=
  [ "data: {\"id\":\"c1\",\"object\":\"chat.completion.chunk\",\"created\":0,\"model\":\"gpt\",\"choices\":[{\"index\":0,\"delta\":{\"role\":\"assistant\",\"content\":\"hi\"},\"finish_reason\":null}]}\n\n",
    "data: {\"id\":\"c1\",\"object\":\"chat.completion.chunk\",\"created\":0,\"model\":\"gpt\",\"choices\":[{\"index\":0,\"delta\":{},\"finish_reason\":\"stop\"}]}\n\n",
    "data: {\"id\":\"c1\",\"object\":\"chat.completion.chunk\",\"created\":0,\"model\":\"gpt\",\"choices\":[],\"usage\":{\"prompt_tokens\":100,\"completion_tokens\":20,\"total_tokens\":120,\"prompt_tokens_details\":{\"cached_tokens\":40},\"completion_tokens_details\":{\"reasoning_tokens\":7}}}\n\n",
    "data: [DONE]\n\n" ]

/-- An Anthropic stream with cache counts: input 10, cache writes 20, cache reads 30; output 5. -/
def anthStreamC : List String :=
  [ "event: message_start\ndata: {\"type\":\"message_start\",\"message\":{\"id\":\"msg_1\",\"type\":\"message\",\"role\":\"assistant\",\"model\":\"claude\",\"content\":[],\"stop_reason\":null,\"stop_sequence\":null,\"usage\":{\"input_tokens\":10,\"cache_creation_input_tokens\":20,\"cache_read_input_tokens\":30,\"output_tokens\":1}}}\n\n",
    "event: content_block_start\ndata: {\"type\":\"content_block_start\",\"index\":0,\"content_block\":{\"type\":\"text\",\"text\":\"\"}}\n\n",
    "event: content_block_delta\ndata: {\"type\":\"content_block_delta\",\"index\":0,\"delta\":{\"type\":\"text_delta\",\"text\":\"hi\"}}\n\n",
    "event: content_block_stop\ndata: {\"type\":\"content_block_stop\",\"index\":0}\n\n",
    "event: message_delta\ndata: {\"type\":\"message_delta\",\"delta\":{\"stop_reason\":\"end_turn\",\"stop_sequence\":null},\"usage\":{\"output_tokens\":5}}\n\n",
    "event: message_stop\ndata: {\"type\":\"message_stop\"}\n\n" ]

/-- The OpenAI stream's content and stop, then its end marker: complete, with no usage. -/
def chatNoUsageStream : List String := (chatStream "10").take 2 ++ ["data: [DONE]\n\n"]

/-! ### Stream reports and answer queries -/

/-- What user `u1` asks `chargeAnswer` to charge for what deployment `d` answered (`a`) to the
client request `req` on route `smart` (request `req-1`, time 0, no label: as `qOn`). -/
def aqOn (d : String) (req : Json) (a : Answered) : AnswerQuery :=
  { user := UserRef.id "u1", route := "smart", deployment := d, request := req, answer := a,
    requestId := "req-1", time := 0, labels := [] }

def aq (req : Json) (a : Answered) : AnswerQuery := aqOn "oai/gpt" req a

/-- The charge query with the user, route, deployment, id, time and labels of `q`, for `r`. -/
def cqOf (q : AnswerQuery) (r : NativeResponse) : ChargeQuery :=
  { user := q.user, route := q.route, deployment := q.deployment, response := r,
    requestId := q.requestId, time := q.time, labels := q.labels }

/-- The answer query with the user, route, deployment, id, time and labels of `q`. -/
def aqOf (q : ChargeQuery) (req : Json) (a : Answered) : AnswerQuery :=
  { user := q.user, route := q.route, deployment := q.deployment, request := req, answer := a,
    requestId := q.requestId, time := q.time, labels := q.labels }

/-- A report: usage `u`, `f` content bytes forwarded, phase `ph`, no image, no server tool call. -/
def rep (u : UsageRead) (f : Nat) (ph : StreamPhase) : StreamReport :=
  { usage := u, images := 0, toolCalls := [], forwarded := f, phase := ph }

/-- Usage read: both sides (no cache, no reasoning); the input side only; neither. -/
def both (i o : Nat) : UsageRead := ⟨some ⟨i, 0, 0⟩, some ⟨o, 0⟩⟩
def inOnly (i : Nat) : UsageRead := ⟨some ⟨i, 0, 0⟩, none⟩
def noUsage : UsageRead := ⟨none, none⟩

/-- A chat request with one user message `s` (its text) and the members `ms`. -/
def textReq (s : String) (ms : List (String × Json)) : Json :=
  obj ([("model", str "smart"), ("messages", arr [msg "user" s])] ++ ms)

/-- `hello, world!`: 13 bytes of text (4 tokens at 4 bytes per token, 3 rounded down), no limit. -/
def req13 : Json := textReq "hello, world!" []

/-- Nothing estimated. -/
def reported : Estimated := ⟨false, false⟩

/-- The record user `u1` of `b0` is charged on deployment `d` of `c0` (or of `cBpt`) for the counts
`t`: free plan, no account, model `chatm`, provider cost `cost` in USD without tier, charged at cost
(markup 0), no window, no balance, no label, `e` the estimated sides. -/
def recOn (d : String) (t : UsageRecord) (cost : Ratio) (e : Estimated) : ChargeRecord :=
  { requestId := "req-1", user := "u1", plan := "free", account := none, route := "smart",
    deployment := d, model := "chatm",
    metered := { tokens := t, images := 0, audioSeconds := ⟨0, 1⟩, toolCalls := [] },
    cost := cost, costTier := none, charge := cost, unit := BillingUnit.usd,
    source := PriceSource.markup ⟨0, 1⟩, chargeTier := none, windows := [], balance := none,
    labels := [], estimated := e }

def rec0 (t : UsageRecord) (cost : Ratio) (e : Estimated) : ChargeRecord := recOn "oai/gpt" t cost e

def noAnswer : Obs := Obs.chargeError (ChargeError.usage UsageError.noAnswer)

/-- `c0` with model `chatm` at `r` bytes per token. -/
def cBpt (r : Ratio) : Config :=
  { c0 with models := [{ mdl "chatm" false with bytesPerToken := some r }, mdl "embed" true] }

def bptError (p : ConfigProblem) : Obs :=
  Obs.invalidConfig { path := "models.chatm.bytes_per_token", problem := p }

/-- A stream request (output limit 100); the same asking for the usage chunk. -/
def sReq : Json := withMs [("stream", Json.bool true)]
def usageReq : Json :=
  withMs [("stream", Json.bool true), ("stream_options", obj [("include_usage", Json.bool true)])]

def bytesOf (cs : List String) : List ByteArray := cs.map String.toUTF8

/-- Feeding the chunks `bs` one by one takes the stream from `st` to `st'`, showing `ps`. -/
def RunShows (S : Forma.System Input Obs) : StreamState → List ByteArray → StreamState →
    List String → Prop
  | st, [], st', ps => st' = st ∧ ps = []
  | st, b :: bs, st', ps =>
    ∃ st1 ps1 f ps2, S (Input.streamFeed st b) (Obs.streamed st1 ps1 f) ∧
      RunShows S st1 bs st' ps2 ∧ ps = ps1 ++ ps2

/-- Then the stream ends as `e` says (none: it has not ended). -/
def EndTo (S : Forma.System Input Obs) (st : StreamState) : Option StreamEnd → StreamState → Prop
  | none, st' => st' = st
  | some e, st' => ∃ ps f, S (Input.streamFinish st e) (Obs.streamed st' ps f)

/-- Every session for profile `p` and request `req` that starts, is fed the chunks `cs` and ends as
`e` says is then reported as `r`. -/
def ReportsAs (S : Forma.System Input Obs) (p : Profile) (req : Json) (cs : List String)
    (e : Option StreamEnd) (r : StreamReport) : Prop :=
  ∀ st0 ps0 st1 ps1 st2, S (Input.streamStart p req stamp0 none) (Obs.streamed st0 ps0 none) →
    RunShows S st0 (bytesOf cs) st1 ps1 → EndTo S st1 e st2 →
    ∀ o, S (Input.streamReport st2) o → o = Obs.streamReported r

/-- A session for `p` fed `cs` whole and ended clean is reported so that `chargeAnswer` of the
report answers what `charge` of the raw stream answers, on deployment `d` of `c0`. -/
def SessionCharged (S : Forma.System Input Obs) (p : Profile) (d : String) (cs : List String) :
    Prop :=
  ∀ st0 ps0 st1 ps1 st2 r, S (Input.streamStart p sReq stamp0 none) (Obs.streamed st0 ps0 none) →
    RunShows S st0 (bytesOf cs) st1 ps1 → EndTo S st1 (some StreamEnd.clean) st2 →
    S (Input.streamReport st2) (Obs.streamReported r) →
    ∀ o o', S (Input.charge c0 b0 (qOn d (sse cs))) o →
      S (Input.chargeAnswer c0 b0 (aqOn d sReq (Answered.stream r))) o' → o' = o

/-- The complete example streams with a valid usage, with the deployment of `c0` that sent them. -/
def exampleStreams : List (Profile × String × List String) :=
  [ (p0, "oai/gpt", chatStream "10"), (pA, "anth/x", anthStream "10"),
    (p0, "oai/gpt", chatStreamD), (pA, "anth/x", anthStreamC) ]

/-! ### The estimate -/

/-- `⌈a / b⌉`. -/
def ceilDiv (a b : Nat) : Nat := (a + b - 1) / b

/-- The tokens estimated for `x` bytes at `r` bytes per token: `⌈x / r⌉`. -/
def estTokens (x : Nat) (r : Ratio) : Nat := ceilDiv (x * r.den) r.num

/-- A model's bytes per token (absent: 4). -/
def bptOf (m : ModelCfg) : Ratio := m.bytesPerToken.getD ⟨4, 1⟩

/-- The UTF-8 bytes of the text of messages that are each a role and a string content (none when
one is anything else). -/
def msgsText : List Json → Option Nat
  | [] => some 0
  | Json.obj (Json.Members.cons "role" (Json.str _)
      (Json.Members.cons "content" (Json.str s) Json.Members.nil)) :: rest =>
    match msgsText rest with
    | some n => some (s.utf8ByteSize + n)
    | none => none
  | _ :: _ => none

/-- The members a plain chat request may have. -/
def plainKeys : List String := ["model", "messages", "max_tokens", "max_completion_tokens", "stream"]

/-- The UTF-8 bytes of a plain chat request's text: an object of distinct members among
`plainKeys` whose messages are each a role and a string content (none for any other request). -/
def plainText (req : Json) : Option Nat :=
  if distinct (keysOf req) && (keysOf req).all (fun k => plainKeys.contains k) then
    match get req "messages" with
    | some (Json.arr xs) => msgsText (itemsList xs)
    | _ => none
  else none

/-- The output limit a request names: `some (some L)` when its limit members are whole numbers of
at least 1 written without exponent (the smaller when both are given), `some none` when it has
neither, none otherwise (a request the chat reader refuses, which never reached a provider). -/
def limitOf (req : Json) : Option (Option Nat) :=
  match get req "max_tokens", get req "max_completion_tokens" with
  | none, none => some none
  | some (Json.num (Int.ofNat (a + 1)) 0), none => some (some (a + 1))
  | none, some (Json.num (Int.ofNat (b + 1)) 0) => some (some (b + 1))
  | some (Json.num (Int.ofNat (a + 1)) 0), some (Json.num (Int.ofNat (b + 1)) 0) =>
    some (some (min (a + 1) (b + 1)))
  | _, _ => none

/-- `x` capped by the limit, if any. -/
def capBy : Option Nat → Nat → Nat
  | none, x => x
  | some l, x => min x l

/-- `a ≤ b` for amounts of positive denominators. -/
def ratioLe (a b : Ratio) : Prop := a.num * b.den ≤ b.num * a.den

/-- `id` is a deployment of the config whose model has no `embeddings`. -/
def TextTarget (c : Config) (id : String) : Prop :=
  ∃ d ∈ c.deployments, depId d = id ∧
    ∃ m ∈ c.models, m.name = d.model ∧ m.capabilities.embeddings = false

/-- The same, served by an OpenAI chat-completions provider. -/
def ChatTarget (c : Config) (id : String) : Prop :=
  ∃ d ∈ c.deployments, depId d = id ∧
    (∃ p ∈ c.providers, p.name = d.provider ∧ isChatModule p.module = true) ∧
    (∃ m ∈ c.models, m.name = d.model ∧ m.capabilities.embeddings = false)

/-- The commands `streamReport`, `chargeAnswer` and `chargeAnswerH`. -/
def isAccounting : Input → Bool
  | Input.streamReport _ => true
  | Input.chargeAnswer .. => true
  | Input.chargeAnswerH .. => true
  | _ => false

/-- More observations that must be allowed. The law `AccountingCases` states them, and those of
`accountingForbidden` below as refused. -/
def accountingAllowed : List (Input × Obs) := [
    (Input.chargeAnswer c0 b0
        (aq (textReq "hello, world!" [("max_tokens", num 5), ("max_completion_tokens", num 1)])
          (Answered.stream (rep noUsage 40 StreamPhase.interrupted))),
      Obs.charged (rec0 ⟨4, 0, 0, 1, 0⟩ ⟨3, 500000⟩ ⟨true, true⟩)),
    (Input.chargeAnswer c0 b0
        (aq (obj [("model", str "smart"), ("messages", arr [msg "system" "be brief", msg "user" "hi"])])
          (Answered.stream (rep noUsage 0 StreamPhase.streaming))),
      Obs.charged (rec0 ⟨3, 0, 0, 0, 0⟩ ⟨3, 1000000⟩ ⟨true, true⟩)),
    (Input.chargeAnswer c0 b0 (aq (textReq "" []) (Answered.stream (rep noUsage 0 StreamPhase.streaming))),
      Obs.charged (rec0 ⟨0, 0, 0, 0, 0⟩ ⟨0, 1⟩ ⟨true, true⟩)),
    (Input.chargeAnswer c0 b0 (aq req13 (Answered.stream (rep (inOnly 10) 0 StreamPhase.failed))),
      noAnswer),
    (Input.chargeAnswer (cBpt ⟨7, 2⟩) b0
        (aq req13 (Answered.stream (rep noUsage 8 StreamPhase.interrupted))),
      Obs.charged (rec0 ⟨4, 0, 0, 3, 0⟩ ⟨1, 100000⟩ ⟨true, true⟩)),
    -- the checks of charge
    (Input.chargeAnswer c0 b0
        (aqOn "nope/x" req13 (Answered.stream (rep (both 1 3) 0 StreamPhase.completed))),
      Obs.chargeError (ChargeError.usage (UsageError.unknownDeployment "nope/x"))),
    (Input.chargeAnswer c0 b0
        { aq req13 (Answered.stream (rep (both 1 3) 0 StreamPhase.completed)) with
          user := UserRef.id "nobody" },
      Obs.chargeError (ChargeError.unknownUser "nobody")),
    (Input.chargeAnswer c0 b0 (aq req13 (Answered.whole (NativeResponse.body chatBadDetails))),
      Obs.charged (rec0 ⟨4, 0, 0, 1, 0⟩ ⟨3, 500000⟩ ⟨true, true⟩)),
    (Input.chargeAnswer c0 b0
        (aq req13 (Answered.whole (NativeResponse.body (chatU (str "x") (num 5))))),
      Obs.charged (rec0 ⟨4, 0, 0, 1, 0⟩ ⟨3, 500000⟩ ⟨true, true⟩)),
    (Input.chargeAnswer c0 b0
        (aq req13 (Answered.whole (NativeResponse.transport TransportFailure.timeout))),
      noAnswer),
    (Input.chargeAnswer c0 b0 (aq req13 (Answered.whole (sse chatNoUsageStream))),
      Obs.charged (rec0 ⟨4, 0, 0, 1, 0⟩ ⟨3, 500000⟩ ⟨true, true⟩)),
    (Input.chargeAnswer (cBpt ⟨0, 1⟩) b0
        (aq req13 (Answered.stream (rep (both 1 3) 0 StreamPhase.completed))),
      bptError ConfigProblem.nonPositiveBytesPerToken),
    (Input.charge c0 b0 (q0 (NativeResponse.body chatNoUsage)),
      Obs.chargeError (ChargeError.usage UsageError.notReported)),
    (Input.charge c0 b0
        (qOn "anth/x" (NativeResponse.body (anthC (num 10) (num 20) (num 30) (num 5)))),
      Obs.charged (recOn "anth/x" ⟨10, 30, 20, 5, 0⟩ ⟨1, 50000⟩ reported)),
    (Input.usage c0 "anth/x" (NativeResponse.body (anthC (num 10) (num 20) (num 30) (num 5))),
      Obs.usage ⟨10, 30, 20, 5, 0⟩ ⟨1, 50000⟩ none),
    (Input.chat pR (withMs [("temperature", Json.num 37 2), ("top_p", Json.num 91 2), ("user", str "u-77")]),
      Obs.request ⟨"/responses", [],
      obj [("model", str "gpt"), ("input", arr [obj [("type", str "message"), ("role", str "user"), ("content", arr [obj [("type", str "input_text"), ("text", str "hi")]])]]), ("max_output_tokens", num 100), ("reasoning", obj [("effort", str "none")]), ("include", arr [str "reasoning.encrypted_content"]), ("store", Json.bool false), ("stream", Json.bool false), ("temperature", Json.num (37) 2), ("top_p", Json.num (91) 2), ("safety_identifier", str "u-77")]⟩),
    (Input.responsesRead (respWith [("store", Json.bool true)]),
      Obs.error
        { cls := ErrorClass.unsupportedFeature, status := 400, message := "a stored response at store",
          origin := Origin.gateway "a stored response", retryable := false, retryAfter := none,
          param := (some "store"), size := none }),
    (Input.chat p0 (withMs [("user", str "u-1"), ("safety_identifier", str "u-1")]),
      Obs.request ⟨"/chat/completions", [],
      obj [("model", str "gpt"), ("messages", arr [obj [("role", str "user"), ("content", str "hi")]]), ("max_completion_tokens", num 100), ("reasoning_effort", str "none"), ("stream", Json.bool false), ("user", str "u-1")]⟩),
    (Input.chat p0 (toolMs [("parallel_tool_calls", Json.bool false)]),
      Obs.request ⟨"/chat/completions", [],
      obj [("model", str "gpt"), ("messages", arr [obj [("role", str "user"), ("content", str "hi")]]), ("tools", arr [obj [("type", str "function"), ("function", obj [("name", str "f"), ("description", str "d"), ("parameters", obj [("type", str "object"), ("properties", obj [("a", obj [("type", str "number"), ("maximum", num 1)])])])])]]), ("tool_choice", str "auto"), ("parallel_tool_calls", Json.bool false), ("max_completion_tokens", num 100), ("reasoning_effort", str "none"), ("stream", Json.bool false)]⟩),
    (Input.chat pX (withMs [("user", str "u-77")]),
      Obs.request ⟨"/responses", [],
      obj [("model", str "grok"), ("input", arr [obj [("type", str "message"), ("role", str "user"), ("content", arr [obj [("type", str "input_text"), ("text", str "hi")]])]]), ("max_output_tokens", num 100), ("reasoning", obj [("effort", str "none")]), ("include", arr [str "reasoning.encrypted_content"]), ("store", Json.bool false), ("stream", Json.bool false), ("user", str "u-77")]⟩),
    (Input.responsesRead (respWith [("reasoning", obj [("summary", Json.null)])]),
      Obs.chatRequest (obj [("model", str "m"), ("messages", arr [obj [("role", str "user"), ("content", str "q")]])])) ]

def accountingForbidden : List (Input × Obs) := [
    (Input.chargeAnswer c0 b0 (aq req13 (Answered.stream (rep (both 1 3) 0 StreamPhase.completed))),
      Obs.charged (rec0 ⟨4, 0, 0, 0, 0⟩ ⟨1, 250000⟩ ⟨true, true⟩)),
    -- the cache counts of a report dropped
    (Input.chargeAnswer c0 b0 (aqOn "anth/x" req13
        (Answered.stream (rep ⟨some ⟨10, 30, 20⟩, some ⟨5, 0⟩⟩ 2 StreamPhase.completed))),
      Obs.charged (recOn "anth/x" ⟨10, 0, 0, 5, 0⟩ ⟨1, 50000⟩ reported)),
    (Input.chargeAnswer c0 b0 (aq req13 (Answered.stream (rep noUsage 7 StreamPhase.interrupted))),
      Obs.charged (rec0 ⟨13, 0, 0, 7, 0⟩ ⟨27, 1000000⟩ ⟨true, true⟩)),
    (Input.chargeAnswer c0 b0 (aq req13 (Answered.stream (rep noUsage 7 StreamPhase.interrupted))),
      Obs.chargeError (ChargeError.usage UsageError.notReported)),
    (Input.chargeAnswer c0 b0
        (aq req13 (Answered.stream (rep (inOnly 10) 7 StreamPhase.interrupted))),
      Obs.charged (rec0 ⟨10, 0, 0, 2, 0⟩ ⟨7, 500000⟩ ⟨true, true⟩)),
    (Input.chargeAnswer c0 b0
        (aq (textReq "hello, world!" [("max_tokens", num 5), ("max_completion_tokens", num 1)])
          (Answered.stream (rep noUsage 40 StreamPhase.interrupted))),
      Obs.charged (rec0 ⟨4, 0, 0, 5, 0⟩ ⟨7, 500000⟩ ⟨true, true⟩)),
    (Input.chargeAnswer c0 b0
        (aq (obj [("model", str "smart"), ("messages", arr [msg "system" "be brief", msg "user" "hi"])])
          (Answered.stream (rep noUsage 0 StreamPhase.streaming))),
      Obs.charged (rec0 ⟨1, 0, 0, 0, 0⟩ ⟨1, 1000000⟩ ⟨true, true⟩)),
    (Input.chargeAnswer c0 b0 (aq (textReq "" []) (Answered.stream (rep noUsage 0 StreamPhase.streaming))),
      Obs.charged (rec0 ⟨1, 0, 0, 0, 0⟩ ⟨1, 1000000⟩ ⟨true, true⟩)),
    (Input.chargeAnswer c0 b0 (aq req13 (Answered.stream (rep (inOnly 10) 0 StreamPhase.failed))),
      Obs.charged (rec0 ⟨10, 0, 0, 0, 0⟩ ⟨1, 100000⟩ ⟨false, true⟩)),
    (Input.chargeAnswer (cBpt ⟨7, 2⟩) b0
        (aq req13 (Answered.stream (rep noUsage 8 StreamPhase.interrupted))),
      Obs.charged (rec0 ⟨3, 0, 0, 2, 0⟩ ⟨7, 1000000⟩ ⟨true, true⟩)),
    (Input.chargeAnswer (cBpt ⟨7, 2⟩) b0
        (aq req13 (Answered.stream (rep noUsage 8 StreamPhase.interrupted))),
      Obs.charged (rec0 ⟨5, 0, 0, 3, 0⟩ ⟨11, 1000000⟩ ⟨true, true⟩)),
    -- whole: a valid usage estimated; a missing, inconsistent or invalid usage refused as charge
    -- refuses it, or half trusted; an HTTP error charged
    (Input.chargeAnswer c0 b0 (aq req13 (Answered.whole (NativeResponse.body (chatU (num 1) (num 3))))),
      Obs.charged (rec0 ⟨4, 0, 0, 1, 0⟩ ⟨3, 500000⟩ ⟨true, true⟩)),
    (Input.chargeAnswer c0 b0 (aq req13 (Answered.whole (NativeResponse.body chatBadDetails))),
      Obs.chargeError (ChargeError.usage (UsageError.inconsistent "usage.prompt_tokens_details"))),
    (Input.chargeAnswer c0 b0 (aq req13 (Answered.whole (NativeResponse.body chatBadDetails))),
      Obs.charged (rec0 ⟨4, 0, 0, 5, 0⟩ ⟨7, 500000⟩ ⟨true, false⟩)),
    (Input.chargeAnswer c0 b0
        (aq req13 (Answered.whole (NativeResponse.body (chatU (str "x") (num 5))))),
      Obs.chargeError (ChargeError.usage (UsageError.invalid "usage.prompt_tokens"))),
    (Input.chargeAnswer c0 b0 (aq req13 (Answered.whole (sse chatNoUsageStream))),
      Obs.chargeError (ChargeError.usage UsageError.notReported)),
    (Input.chargeAnswer (cBpt ⟨0, 1⟩) b0
        (aq req13 (Answered.stream (rep (both 1 3) 0 StreamPhase.completed))),
      Obs.charged (rec0 ⟨1, 0, 0, 3, 0⟩ ⟨7, 1000000⟩ reported)),
    (Input.load (cBpt ⟨0, 1⟩) none, bptError ConfigProblem.zeroDenominator),
    (Input.charge c0 b0 (q0 (NativeResponse.body chatNoUsage)),
      Obs.charged (rec0 ⟨0, 0, 0, 1, 0⟩ ⟨1, 500000⟩ ⟨true, true⟩)),
    -- Gemini parallel_tool_calls false dropped
    (Input.chat pG (toolMs [("parallel_tool_calls", Json.bool false)]),
      Obs.request ⟨"/models/gemini:generateContent", [],
      obj [("tools", arr [obj [("functionDeclarations", arr [obj [("description", str "d"), ("name", str "f"), ("parameters_json_schema", obj [("type", str "object"), ("properties", obj [("a", obj [("type", str "number"), ("maximum", num 1)])])])]])]]), ("contents", arr [obj [("role", str "user"), ("parts", arr [obj [("text", str "hi")]])]]), ("toolConfig", obj [("functionCallingConfig", obj [("mode", str "AUTO")])]), ("generationConfig", obj [("maxOutputTokens", num 100), ("thinkingConfig", obj [("thinking_level", str "none")])])]⟩),
    -- Anthropic: the second limit (9), not the smaller
    (Input.chat pA (bareMs [("max_tokens", num 7), ("max_completion_tokens", num 9)]),
      Obs.request ⟨"/v1/messages", [("anthropic-version", "2023-06-01")],
      obj [("model", str "claude"), ("messages", arr [obj [("role", str "user"), ("content", arr [obj [("type", str "text"), ("text", str "hi")]])]]), ("max_tokens", num 9), ("thinking", obj [("type", str "disabled")]), ("stream", Json.bool false)]⟩),
    -- Responses json_object refused
    (Input.responsesRead (respWith [("text", obj [("format", formatJson)])]),
      Obs.error
        { cls := ErrorClass.unsupportedFeature, status := 400, message := "an output format chat cannot carry at text.format",
          origin := Origin.gateway "an output format chat cannot carry", retryable := false, retryAfter := none,
          param := (some "text.format"), size := none }),
    -- Anthropic end user dropped
    (Input.chat pA (withMs [("user", str "u-77")]),
      Obs.request ⟨"/v1/messages", [("anthropic-version", "2023-06-01")],
      obj [("model", str "claude"), ("messages", arr [obj [("role", str "user"), ("content", arr [obj [("type", str "text"), ("text", str "hi")]])]]), ("max_tokens", num 100), ("thinking", obj [("type", str "disabled")]), ("stream", Json.bool false)]⟩),
    -- Gemini usage without reasoning in completion_tokens
    (Input.reply pG (withMs []) stamp0 (NativeResponse.body gemCT),
      Obs.client ⟨200, [("Content-Type", "application/json")],
      obj [("id", str "chatcmpl-gw1"), ("object", str "chat.completion"), ("created", num 1700000000), ("model", str "gpt"), ("choices", arr [obj [("index", num 0), ("message", obj [("role", str "assistant"), ("content", str "hi"), ("provant", obj [("parts", arr [obj [("type", str "text"), ("length", num 2)]])])]), ("finish_reason", str "stop")]]), ("usage", obj [("prompt_tokens", num 100), ("completion_tokens", num 5), ("total_tokens", num 105), ("prompt_tokens_details", obj [("cached_tokens", num 40)]), ("completion_tokens_details", obj [("reasoning_tokens", num 7)])])]⟩),
    -- n 1 refused
    (Input.chat p0 (withMs [("n", num 1)]),
      Obs.client ⟨400, [("Content-Type", "application/json")],
      obj [("error", obj [("message", str "an unknown member n at n (target chat/none/never)"), ("type", str "invalid_request"), ("code", Json.null), ("param", str "n"), ("provant", obj [("origin", str "gateway"), ("rule", str "an unknown member n"), ("retryable", Json.bool false)])])]⟩),
    -- logprobs false refused
    (Input.chat p0 (withMs [("logprobs", Json.bool false)]),
      Obs.client ⟨400, [("Content-Type", "application/json")],
      obj [("error", obj [("message", str "an unknown member logprobs at logprobs (target chat/none/never)"), ("type", str "invalid_request"), ("code", Json.null), ("param", str "logprobs"), ("provant", obj [("origin", str "gateway"), ("rule", str "an unknown member logprobs"), ("retryable", Json.bool false)])])]⟩),
    -- Anthropic stop dropped
    (Input.chat pA (withMs [("stop", arr [str "ZQX"])]),
      Obs.request ⟨"/v1/messages", [("anthropic-version", "2023-06-01")],
      obj [("model", str "claude"), ("messages", arr [obj [("role", str "user"), ("content", arr [obj [("type", str "text"), ("text", str "hi")]])]]), ("max_tokens", num 100), ("thinking", obj [("type", str "disabled")]), ("stream", Json.bool false)]⟩) ]

/-! ## Helpers: streams whose closing event repeats the answer

The OpenAI Responses provider (OpenAI, Azure, xAI) is the module whose closing events repeat what
the deltas showed: `response.output_text.done` and `response.output_item.done` the text or the call
of one item, `response.completed` the whole output. The streams below show a text or a tool call by
deltas and close it by those events, agreeing with the deltas or contradicting them (the text, the
arguments, the call's name, its id). The arguments are written as they stand inside a JSON string
(`rsA1` is the text `{"a":1}`). -/

/-- What the malformed error of a stream says. -/
def malText : String := "a stream whose events do not add up as they arrive"

/-- An SSE event of the Responses provider. -/
def rsEv (name body : String) : String := "event: " ++ name ++ "\ndata: " ++ body ++ "\n\n"

def rsCreated : String :=
  rsEv "response.created" "{\"type\":\"response.created\",\"sequence_number\":0,\"response\":{\"id\":\"resp_1\",\"object\":\"response\",\"created_at\":1700000000,\"status\":\"in_progress\",\"model\":\"gpt-x\",\"output\":[]}}"

/-- A message output item with the text `t`. -/
def rsMsgItem (t : String) : String :=
  "{\"type\":\"message\",\"id\":\"msg_1\",\"status\":\"completed\",\"role\":\"assistant\",\"content\":[{\"type\":\"output_text\",\"text\":\"" ++ t ++ "\",\"annotations\":[]}]}"

def rsMsgAdded : String :=
  rsEv "response.output_item.added" "{\"type\":\"response.output_item.added\",\"sequence_number\":1,\"output_index\":0,\"item\":{\"type\":\"message\",\"id\":\"msg_1\",\"status\":\"in_progress\",\"role\":\"assistant\",\"content\":[]}}"

def rsPartAdded : String :=
  rsEv "response.content_part.added" "{\"type\":\"response.content_part.added\",\"sequence_number\":2,\"item_id\":\"msg_1\",\"output_index\":0,\"content_index\":0,\"part\":{\"type\":\"output_text\",\"text\":\"\",\"annotations\":[]}}"

def rsTextDelta (t : String) : String :=
  rsEv "response.output_text.delta" ("{\"type\":\"response.output_text.delta\",\"sequence_number\":3,\"item_id\":\"msg_1\",\"output_index\":0,\"content_index\":0,\"delta\":\"" ++ t ++ "\"}")

def rsTextDone (t : String) : String :=
  rsEv "response.output_text.done" ("{\"type\":\"response.output_text.done\",\"sequence_number\":4,\"item_id\":\"msg_1\",\"output_index\":0,\"content_index\":0,\"text\":\"" ++ t ++ "\"}")

def rsMsgDone (t : String) : String :=
  rsEv "response.output_item.done" ("{\"type\":\"response.output_item.done\",\"sequence_number\":5,\"output_index\":0,\"item\":" ++ rsMsgItem t ++ "}")

/-- `response.completed` with these output items and a usage. -/
def rsCompleted (output : String) : String :=
  rsEv "response.completed" ("{\"type\":\"response.completed\",\"sequence_number\":6,\"response\":{\"id\":\"resp_1\",\"object\":\"response\",\"created_at\":1700000000,\"status\":\"completed\",\"model\":\"gpt-x\",\"output\":[" ++ output ++ "],\"usage\":{\"input_tokens\":1000,\"input_tokens_details\":{\"cached_tokens\":200},\"output_tokens\":500,\"output_tokens_details\":{\"reasoning_tokens\":100},\"total_tokens\":1500}}}")

/-- A function_call output item: status, call id, name, arguments (as inside a JSON string). -/
def rsCallItem (status cid name args : String) : String :=
  "{\"type\":\"function_call\",\"id\":\"fc_1\",\"call_id\":\"" ++ cid ++ "\",\"name\":\"" ++ name ++ "\",\"arguments\":\"" ++ args ++ "\",\"status\":\"" ++ status ++ "\"}"

def rsCallAdded (cid name : String) : String :=
  rsEv "response.output_item.added" ("{\"type\":\"response.output_item.added\",\"sequence_number\":1,\"output_index\":0,\"item\":" ++ rsCallItem "in_progress" cid name "" ++ "}")

def rsArgsDelta (d : String) : String :=
  rsEv "response.function_call_arguments.delta" ("{\"type\":\"response.function_call_arguments.delta\",\"sequence_number\":2,\"item_id\":\"fc_1\",\"output_index\":0,\"delta\":\"" ++ d ++ "\"}")

def rsArgsDone (a : String) : String :=
  rsEv "response.function_call_arguments.done" ("{\"type\":\"response.function_call_arguments.done\",\"sequence_number\":3,\"item_id\":\"fc_1\",\"output_index\":0,\"arguments\":\"" ++ a ++ "\"}")

def rsCallDone (cid name a : String) : String :=
  rsEv "response.output_item.done" ("{\"type\":\"response.output_item.done\",\"sequence_number\":4,\"output_index\":0,\"item\":" ++ rsCallItem "completed" cid name a ++ "}")

/-- `{"a":1}` and `{"a":2}` as they stand inside a JSON string, and the first as two fragments. -/
def rsA1 : String := "{\\\"a\\\":1}"
def rsA2 : String := "{\\\"a\\\":2}"
def rsA1a : String := "{\\\"a\\\":"
def rsA1b : String := "1}"

/-- The arguments `{"a":1}` as the client sees them. -/
def rsShown1 : String := "{\"a\":1}"

/-- A text shown by the deltas `ds`, then the events `mid`, then `response.completed` with the
text `close`. -/
def rsTextStream (ds : List String) (mid close : String) : String :=
  rsCreated ++ rsMsgAdded ++ rsPartAdded ++ String.join (ds.map rsTextDelta) ++ mid ++
    rsCompleted (rsMsgItem close)

/-- A call `cid`/`name` shown by the argument deltas `ds`, then the events `mid`, then
`response.completed` with the call `cid'`/`name'`/`args'`. -/
def rsCallStream (cid name : String) (ds : List String) (mid cid' name' args' : String) : String :=
  rsCreated ++ rsCallAdded cid name ++ String.join (ds.map rsArgsDelta) ++ mid ++
    rsCompleted (rsCallItem "completed" cid' name' args')

-- Agreeing streams.
def rsTextAgree : String := rsTextStream ["a", "b"] (rsTextDone "ab" ++ rsMsgDone "ab") "ab"
def rsTextAgreeBare : String := rsTextStream ["ab"] "" "ab"
def rsCallAgree : String :=
  rsCallStream "call_1" "f" [rsA1a, rsA1b] (rsArgsDone rsA1 ++ rsCallDone "call_1" "f" rsA1) "call_1" "f" rsA1
def rsCallAgreeBare : String := rsCallStream "call_1" "f" [rsA1] "" "call_1" "f" rsA1

-- Contradicting streams.
/-- Deltas `{"a":1}`, `response.completed` `{"a":2}`. -/
def rsCallContra : String := rsCallStream "call_1" "f" [rsA1] "" "call_1" "f" rsA2
/-- The same in two fragments, every event of the call agreeing but `response.completed`. -/
def rsCallContraLate : String :=
  rsCallStream "call_1" "f" [rsA1a, rsA1b] (rsArgsDone rsA1 ++ rsCallDone "call_1" "f" rsA1) "call_1" "f" rsA2
/-- `output_item.done` (and `function_call_arguments.done`) already contradict the deltas. -/
def rsCallContraDone : String :=
  rsCallStream "call_1" "f" [rsA1] (rsArgsDone rsA2 ++ rsCallDone "call_1" "f" rsA2) "call_1" "f" rsA2
/-- The call shown as `f`, completed as `g`. -/
def rsCallContraName : String :=
  rsCallStream "call_1" "f" [rsA1] (rsCallDone "call_1" "f" rsA1) "call_1" "g" rsA1
/-- The call shown with id `call_1`, completed with `call_2`. -/
def rsCallContraId : String :=
  rsCallStream "call_1" "f" [rsA1] (rsCallDone "call_1" "f" rsA1) "call_2" "f" rsA1
/-- Text shown `ab`, completed `xy`. -/
def rsTextContra : String := rsTextStream ["ab"] "" "xy"
/-- Text shown `a`, `b`, every event agreeing but `response.completed` (`xy`). -/
def rsTextContraLate : String := rsTextStream ["a", "b"] (rsTextDone "ab" ++ rsMsgDone "ab") "xy"
/-- Text shown `abc`, completed `ab`: the close takes back a character already shown. -/
def rsTextContraShort : String := rsTextStream ["abc"] "" "ab"
/-- `output_text.done` and `output_item.done` already contradict the deltas. -/
def rsTextContraDone : String := rsTextStream ["ab"] (rsTextDone "xy" ++ rsMsgDone "xy") "xy"
/-- Only `output_item.done` contradicts the deltas; `response.completed` agrees with them. -/
def rsTextContraItem : String := rsTextStream ["ab"] (rsMsgDone "xy") "ab"

/-- The conversation of the streams' request: the user says "Hello". -/
def rsHi : Conversation := ⟨[], [], [⟨Role.user, [⟨Common.text "Hello", none, false⟩]⟩]⟩

/-- The usage of every `response.completed` above. -/
def rsUsage : Usage := ⟨some 1000, some 500, some 200, some 100⟩

/-- The malformed error, a wrong answer to an agreeing stream. -/
def rsMalErr : NeutralError :=
  { cls := ErrorClass.serverError, status := 502, message := malText, origin := Origin.gateway malText,
    retryable := true, retryAfter := none, param := none, size := none }

def rsCall (n : Nat) : Turn :=
  ⟨Role.assistant, [⟨Common.toolCall "call_1" "f" (mems [("a", num n)]), none, false⟩]⟩

def rsText (t : String) : Turn := ⟨Role.assistant, [⟨Common.text t, none, false⟩]⟩

/-- Observations that must be allowed. -/
def allowed : List (Input × Obs) :=
  [ -- meter values: the amount already in the unit (usd)
    (Input.meterValue ⟨3, 8⟩ BillingUnit.usd ⟨5, 8⟩ Rounding.floor, Obs.meterValue 1 zero),
    (Input.meterValue ⟨7, 2⟩ BillingUnit.usd zero Rounding.floor, Obs.meterValue 3 ⟨1, 2⟩),
    (Input.meterValue ⟨1, 3⟩ BillingUnit.usd ⟨1, 3⟩ Rounding.floor, Obs.meterValue 0 ⟨2, 3⟩),
    (Input.meterValue zero BillingUnit.usd zero Rounding.floor, Obs.meterValue 0 zero),
    (Input.meterValue ⟨2, 4⟩ BillingUnit.usd ⟨1, 2⟩ Rounding.floor, Obs.meterValue 1 zero),
    (Input.meterValue zero BillingUnit.usd ⟨5, 2⟩ Rounding.floor, Obs.meterValue 2 ⟨1, 2⟩),
    -- 3/8 USD in cents is 37.5
    (Input.meterValue ⟨3, 8⟩ cent zero Rounding.floor, Obs.meterValue 37 ⟨1, 2⟩),
    (Input.meterValue ⟨3, 8⟩ cent ⟨5, 8⟩ Rounding.floor, Obs.meterValue 38 ⟨1, 8⟩),
    (Input.meterValue ⟨1, 1000⟩ (BillingUnit.credits ⟨1, 1000⟩) zero Rounding.floor,
      Obs.meterValue 1 zero),
    (Input.meterValue ⟨1, 2⟩ BillingUnit.tokens zero Rounding.floor,
      Obs.notConvertible BillingUnit.tokens),
    (Input.meterValue ⟨1, 2⟩ BillingUnit.requests zero Rounding.floor,
      Obs.notConvertible BillingUnit.requests),
    (Input.meterValue ⟨1, 2⟩ (BillingUnit.credits ⟨0, 1⟩) zero Rounding.floor,
      Obs.notConvertible (BillingUnit.credits ⟨0, 1⟩)),
    (Input.meterValue ⟨1, 0⟩ BillingUnit.usd zero Rounding.floor,
      Obs.ledgerError (LedgerError.zeroDenominator "amount")),
    (Input.meterValue ⟨1, 2⟩ BillingUnit.usd ⟨1, 0⟩ Rounding.floor,
      Obs.ledgerError (LedgerError.zeroDenominator "carry")),
    (Input.meterValue ⟨1, 0⟩ BillingUnit.usd ⟨1, 0⟩ Rounding.floor,
      Obs.ledgerError (LedgerError.zeroDenominator "amount")),
    -- responses_read
    (Input.responsesRead respExample, Obs.chatRequest chatExample),
    (Input.responsesRead respMin, Obs.chatRequest chatMin),
    (Input.responsesRead respInstr, Obs.chatRequest chatInstr),
    (Input.responsesRead respMax, Obs.chatRequest chatMax),
    -- responses_reply: an error reply passes unchanged
    (Input.responsesReply reply400, Obs.client reply400),
    (Input.responsesReply reply429, Obs.client reply429),
    -- dialect_of: every wire family
    (Input.dialectOf c0 "oai/gpt", Obs.dialect Dialect.chat),
    (Input.dialectOf c0 "oai/text-embedding-small", Obs.dialect Dialect.chat),
    (Input.dialectOf c0 "resp/x", Obs.dialect Dialect.responses),
    (Input.dialectOf c0 "anth/x", Obs.dialect Dialect.anthropic),
    (Input.dialectOf c0 "gem/x", Obs.dialect Dialect.gemini),
    (Input.dialectOf c0 "inter/x", Obs.dialect Dialect.interactions),
    (Input.dialectOf c0 "conv/x", Obs.dialect Dialect.converse),
    (Input.dialectOf c0 "coh/x", Obs.dialect Dialect.cohere),
    (Input.dialectOf c0 "mis/x", Obs.dialect Dialect.chat),
    (Input.dialectOf c0 "oll/x", Obs.dialect Dialect.ollama),
    (Input.dialectOf c0 "nope/x", Obs.unknownDeployment "nope/x"),
    (Input.dialectOf c0 "oai", Obs.unknownDeployment "oai"),
    -- embeddings_routed of an id the config does not have
    (Input.embeddingsRouted c0 "nope/x" embReq, Obs.unknownDeployment "nope/x"),
    (Input.embeddingsRouted c0 "text-embedding-small" embReq,
      Obs.unknownDeployment "text-embedding-small"),
    -- convert: an amount of denominator 0 is refused, whatever the unit and the direction, as
    -- meter_value refuses it
    (Input.convert BillingUnit.usd ⟨1, 0⟩ Direction.toUnit, zeroDen),
    (Input.convert cent ⟨1, 0⟩ Direction.toUnit, zeroDen),
    (Input.convert BillingUnit.usd ⟨0, 0⟩ Direction.toUsd, zeroDen),
    (Input.convert cent ⟨7, 0⟩ Direction.toUsd, zeroDen),
    (Input.convert BillingUnit.tokens ⟨1, 0⟩ Direction.toUnit, zeroDen),
    (Input.convert BillingUnit.requests ⟨5, 0⟩ Direction.toUsd, zeroDen),
    (Input.convert (BillingUnit.credits ⟨0, 1⟩) ⟨1, 0⟩ Direction.toUnit, zeroDen),
    -- convert of an amount of positive denominator
    (Input.convert BillingUnit.usd ⟨2, 4⟩ Direction.toUnit, Obs.converted ⟨1, 2⟩),
    (Input.convert BillingUnit.usd ⟨3, 4⟩ Direction.toUsd, Obs.converted ⟨3, 4⟩),
    (Input.convert cent ⟨3, 8⟩ Direction.toUnit, Obs.converted ⟨75, 2⟩),
    (Input.convert cent ⟨75, 2⟩ Direction.toUsd, Obs.converted ⟨3, 8⟩),
    (Input.convert BillingUnit.usd ⟨0, 5⟩ Direction.toUnit, Obs.converted ⟨0, 1⟩),
    (Input.convert BillingUnit.tokens ⟨1, 2⟩ Direction.toUnit,
      Obs.notConvertible BillingUnit.tokens),
    (Input.convert BillingUnit.requests ⟨1, 2⟩ Direction.toUsd,
      Obs.notConvertible BillingUnit.requests),
    (Input.convert (BillingUnit.credits ⟨0, 1⟩) ⟨1, 2⟩ Direction.toUnit,
      Obs.notConvertible (BillingUnit.credits ⟨0, 1⟩)),
    -- usage of an OpenAI chat answer: valid counts are read as their values ...
    (oai (chatU (num 10) (num 5)), Obs.usage ⟨10, 0, 0, 5, 0⟩ ⟨1, 50000⟩ none),
    (oai (chatU (Json.num 120 1) (Json.num 70 1)), Obs.usage ⟨12, 0, 0, 7, 0⟩ ⟨13, 500000⟩ none),
    (oai (chatU (num 9007199254740991) (num 0)),
      Obs.usage ⟨9007199254740991, 0, 0, 0, 0⟩ ⟨9007199254740991, 1000000⟩ none),
    (oai (chatU (num 0) (Json.num 90071992547409910 1)),
      Obs.usage ⟨0, 0, 0, 9007199254740991, 0⟩ ⟨9007199254740991, 500000⟩ none),
    -- ... and any other count is usage_invalid, naming the first one by its path in the body
    (oai (chatU (num 9007199254740992) (num 5)), invalidAt "usage.prompt_tokens"),
    (oai (chatU (Json.num (-1000000) 0) (Json.num (-1000000) 0)), invalidAt "usage.prompt_tokens"),
    (oai (chatU (Json.num 125 1) (Json.num 725 2)), invalidAt "usage.prompt_tokens"),
    (oai (chatU (Json.num (10 ^ 30) 0) (Json.num (10 ^ 30) 0)), invalidAt "usage.prompt_tokens"),
    (oai (chatU (lit "1e99999") (num 5)), invalidAt "usage.prompt_tokens"),
    (oai (chatU (lit "1e-10000") (num 5)), invalidAt "usage.prompt_tokens"),
    (oai (chatU (str "10") (str "5")), invalidAt "usage.prompt_tokens"),
    (oai (chatU (Json.bool true) (num 5)), invalidAt "usage.prompt_tokens"),
    (oai (chatU (arr [num 10]) (num 5)), invalidAt "usage.prompt_tokens"),
    (oai (chatU (obj [("n", num 10)]) (num 5)), invalidAt "usage.prompt_tokens"),
    (oai (chatU (num 10) (Json.num (-1) 0)), invalidAt "usage.completion_tokens"),
    (oai (chatU (num 10) (lit "-2.5E-10000")), invalidAt "usage.completion_tokens"),
    (oai (chatU (num 10) (Json.num (10 ^ 9999) 0)), invalidAt "usage.completion_tokens"),
    (oai (chatU (str "10") (Json.num (-1) 0)), invalidAt "usage.prompt_tokens"),
    -- answers without usage, error answers and an unknown deployment
    (oai chatNoUsage, Obs.usageError UsageError.notReported),
    (Input.usage c0 "oai/gpt" (NativeResponse.failed ⟨500, [], chatU (Json.num (-1) 0) (num 5)⟩),
      Obs.usageError UsageError.noAnswer),
    (Input.usage c0 "oai/gpt" (NativeResponse.transport TransportFailure.timeout),
      Obs.usageError UsageError.noAnswer),
    (Input.usage c0 "nope/x" (NativeResponse.body (chatU (Json.num (-1) 0) (num 5))),
      Obs.usageError (UsageError.unknownDeployment "nope/x")),
    -- a number literal elsewhere in the answer leaves its usage as it is
    (oai (oaiCall (argsOf "1e99999")), Obs.usage ⟨10, 0, 0, 5, 0⟩ ⟨1, 50000⟩ none),
    (anth (anthCall (obj [("a", lit "1e99999")])), Obs.usage ⟨10, 0, 0, 5, 0⟩ ⟨1, 50000⟩ none),
    -- usage of a stream: judged in the body the stream adds up to
    (Input.usage c0 "oai/gpt" (sse (chatStream "10")), Obs.usage ⟨10, 0, 0, 5, 0⟩ ⟨1, 50000⟩ none),
    (Input.usage c0 "oai/gpt" (sse (chatStream "1e99999")), invalidAt "usage.prompt_tokens"),
    (Input.usage c0 "oai/gpt" (sse (chatStream "-1")), invalidAt "usage.prompt_tokens"),
    (Input.usage c0 "anth/x" (sse (anthStream "1e99999")), invalidAt "usage.input_tokens"),
    (Input.usage c0 "anth/x" (sse (anthStream "10")), Obs.usage ⟨10, 0, 0, 5, 0⟩ ⟨1, 50000⟩ none),
    -- Anthropic: null cache counts are valid; the order is input, cache read, cache write, output
    (anth (anthU (num 10) (num 5)), Obs.usage ⟨10, 0, 0, 5, 0⟩ ⟨1, 50000⟩ none),
    (anth (anthC (num 10) Json.null Json.null (num 5)), Obs.usage ⟨10, 0, 0, 5, 0⟩ ⟨1, 50000⟩ none),
    (anth (anthC (num 10) (num 20) (num 30) (num 5)), Obs.usage ⟨10, 30, 20, 5, 0⟩ ⟨1, 50000⟩ none),
    (anth (anthU (Json.num (-1) 0) (num 5)), invalidAt "usage.input_tokens"),
    (anth (anthC (num 10) (num 2) (Json.num (-1) 0) (str "5")),
      invalidAt "usage.cache_read_input_tokens"),
    (anth (anthC (num 10) (Json.num 15 1) (num 3) (num 5)),
      invalidAt "usage.cache_creation_input_tokens"),
    (anth (anthU (num 10) (lit "1e99999")), invalidAt "usage.output_tokens"),
    -- Gemini and Responses
    (Input.usage c0 "gem/x" (NativeResponse.body (gemU (num 10) (num 5) (num 15))),
      Obs.usage ⟨10, 0, 0, 5, 0⟩ ⟨1, 50000⟩ none),
    (Input.usage c0 "gem/x" (NativeResponse.body (gemU (Json.num 125 1) (num 5) (num 15))),
      invalidAt "usageMetadata.promptTokenCount"),
    (Input.usage c0 "resp/x" (NativeResponse.body (respU (num 10) (num 5) (num 15))),
      Obs.usage ⟨10, 0, 0, 5, 0⟩ ⟨1, 50000⟩ none),
    (Input.usage c0 "resp/x" (NativeResponse.body (respU (str "10") (num 5) (num 15))),
      invalidAt "usage.input_tokens"),
    -- charge answers usage_invalid where usage does, also for a literal like 1e99999 in a stream
    (Input.charge c0 b0 (q0 (NativeResponse.body (chatU (Json.num (-1000000) 0) (num 5)))),
      chargeInvalidAt "usage.prompt_tokens"),
    (Input.charge c0 b0 (q0 (NativeResponse.body (chatU (Json.num (10 ^ 30) 0) (num 5)))),
      chargeInvalidAt "usage.prompt_tokens"),
    (Input.charge c0 b0 (q0 (NativeResponse.body (chatU (num 10) (Json.num 725 2)))),
      chargeInvalidAt "usage.completion_tokens"),
    (Input.charge c0 b0 (q0 (sse (chatStream "1e999999"))), chargeInvalidAt "usage.prompt_tokens"),
    (Input.charge c0 b0 (qOn "anth/x" (sse (anthStream "1e99999"))),
      chargeInvalidAt "usage.input_tokens"),
    (Input.charge c0 b0
        (qOn "oai/text-embedding-small" (NativeResponse.body (embU (Json.num (-5) 0) (num 8)))),
      chargeInvalidAt "usage.prompt_tokens"),
    -- charge_answer: a report with both sides is charged as reported
    (Input.chargeAnswer c0 b0 (aq req13 (Answered.stream (rep (both 1 3) 0 StreamPhase.completed))),
      Obs.charged (rec0 ⟨1, 0, 0, 3, 0⟩ ⟨7, 1000000⟩ reported)),
    (Input.chargeAnswer c0 b0 (aqOn "anth/x" req13
        (Answered.stream (rep ⟨some ⟨10, 30, 20⟩, some ⟨5, 0⟩⟩ 2 StreamPhase.completed))),
      Obs.charged (recOn "anth/x" ⟨10, 30, 20, 5, 0⟩ ⟨1, 50000⟩ reported)),
    -- no usage (a cut): input ⌈13 / 4⌉ = 4, output ⌈7 / 4⌉ = 2, both marked
    (Input.chargeAnswer c0 b0 (aq req13 (Answered.stream (rep noUsage 7 StreamPhase.interrupted))),
      Obs.charged (rec0 ⟨4, 0, 0, 2, 0⟩ ⟨1, 125000⟩ ⟨true, true⟩)),
    -- partial usage: the input reported, the output estimated
    (Input.chargeAnswer c0 b0
        (aq req13 (Answered.stream (rep (inOnly 10) 7 StreamPhase.interrupted))),
      Obs.charged (rec0 ⟨10, 0, 0, 2, 0⟩ ⟨7, 500000⟩ ⟨false, true⟩)),
    -- the output capped by max_tokens; by the smaller of two limits, in either order
    (Input.chargeAnswer c0 b0 (aq (textReq "hello, world!" [("max_tokens", num 1)])
        (Answered.stream (rep noUsage 7 StreamPhase.interrupted))),
      Obs.charged (rec0 ⟨4, 0, 0, 1, 0⟩ ⟨3, 500000⟩ ⟨true, true⟩)),
    (Input.chargeAnswer c0 b0
        (aq (textReq "hello, world!" [("max_tokens", num 1), ("max_completion_tokens", num 5)])
          (Answered.stream (rep noUsage 40 StreamPhase.interrupted))),
      Obs.charged (rec0 ⟨4, 0, 0, 1, 0⟩ ⟨3, 500000⟩ ⟨true, true⟩)),
    -- a client disconnect while streaming, nothing forwarded: the input charged, the output 0
    (Input.chargeAnswer c0 b0 (aq req13 (Answered.stream (rep noUsage 0 StreamPhase.streaming))),
      Obs.charged (rec0 ⟨4, 0, 0, 0, 0⟩ ⟨1, 250000⟩ ⟨true, true⟩)),
    -- UTF-8 bytes (14), not characters (12); every message's text; no text
    (Input.chargeAnswer c0 b0 (aq (textReq "héllo wörld!" [])
        (Answered.stream (rep noUsage 0 StreamPhase.streaming))),
      Obs.charged (rec0 ⟨4, 0, 0, 0, 0⟩ ⟨1, 250000⟩ ⟨true, true⟩)),
    -- a stream that failed (nothing shown) is not charged
    (Input.chargeAnswer c0 b0 (aq req13 (Answered.stream (rep noUsage 0 StreamPhase.failed))),
      noAnswer),
    -- bytes_per_token 3: ⌈13 / 3⌉ = 5, ⌈7 / 3⌉ = 3; 3.5: ⌈13 / 3.5⌉ = 4, ⌈8 / 3.5⌉ = 3
    (Input.chargeAnswer (cBpt ⟨3, 1⟩) b0
        (aq req13 (Answered.stream (rep noUsage 7 StreamPhase.interrupted))),
      Obs.charged (rec0 ⟨5, 0, 0, 3, 0⟩ ⟨11, 1000000⟩ ⟨true, true⟩)),
    -- whole answers: a valid usage as charge; none, inconsistent or invalid: both estimated from
    -- the request's text and the reply's 2 content bytes; an HTTP error or none: noAnswer
    (Input.chargeAnswer c0 b0 (aq req13 (Answered.whole (NativeResponse.body (chatU (num 1) (num 3))))),
      Obs.charged (rec0 ⟨1, 0, 0, 3, 0⟩ ⟨7, 1000000⟩ reported)),
    (Input.chargeAnswer c0 b0 (aq req13 (Answered.whole (NativeResponse.body chatNoUsage))),
      Obs.charged (rec0 ⟨4, 0, 0, 1, 0⟩ ⟨3, 500000⟩ ⟨true, true⟩)),
    (Input.chargeAnswer c0 b0 (aq req13 (Answered.whole (NativeResponse.failed ⟨500, [], errBody⟩))),
      noAnswer),
    -- a whole stream: as the report of a session fed all of it
    (Input.chargeAnswer c0 b0 (aq req13 (Answered.whole (sse (chatStream "10")))),
      Obs.charged (rec0 ⟨10, 0, 0, 5, 0⟩ ⟨1, 50000⟩ reported)),
    -- bytes_per_token 0 and a denominator 0 are refused
    (Input.load (cBpt ⟨0, 1⟩) none, bptError ConfigProblem.nonPositiveBytesPerToken),
    -- no record of charge is estimated
    (Input.charge c0 b0 (q0 (NativeResponse.body (chatU (num 1) (num 3)))),
      Obs.charged (rec0 ⟨1, 0, 0, 3, 0⟩ ⟨7, 1000000⟩ reported)),
    -- chat: parameters passed through, or refused; reply: the usage details of an OpenAI answer
    (Input.chat p0 (withMs [("temperature", Json.num 37 2), ("top_p", Json.num 91 2), ("stop", arr [str "ZQX"]), ("user", str "u-77")]),
      Obs.request ⟨"/chat/completions", [],
      obj [("model", str "gpt"), ("messages", arr [obj [("role", str "user"), ("content", str "hi")]]), ("max_completion_tokens", num 100), ("reasoning_effort", str "none"), ("stream", Json.bool false), ("temperature", Json.num (37) 2), ("top_p", Json.num (91) 2), ("stop", arr [str "ZQX"]), ("user", str "u-77")]⟩),
    (Input.chat pR (withMs [("stop", arr [str "ZQX"])]),
      Obs.client ⟨400, [("Content-Type", "application/json")],
      obj [("error", obj [("message", str "stop sequences at stop (target responses/openai)"), ("type", str "unsupported_feature"), ("code", Json.null), ("param", str "stop"), ("provant", obj [("origin", str "gateway"), ("rule", str "stop sequences"), ("retryable", Json.bool false)])])]⟩),
    (Input.reply p0 (withMs []) stamp0 (NativeResponse.body oaiDetails),
      Obs.client ⟨200, [("Content-Type", "application/json")],
      obj [("id", str "chatcmpl-gw1"), ("object", str "chat.completion"), ("created", num 1700000000), ("model", str "gpt"), ("choices", arr [obj [("index", num 0), ("message", obj [("role", str "assistant"), ("content", str "hi"), ("provant", obj [("parts", arr [obj [("type", str "text"), ("length", num 2)]])])]), ("finish_reason", str "stop")]]), ("usage", obj [("prompt_tokens", num 100), ("completion_tokens", num 20), ("total_tokens", num 120), ("prompt_tokens_details", obj [("cached_tokens", num 40)]), ("completion_tokens_details", obj [("reasoning_tokens", num 7)])])]⟩) ]

/-- Observations that must be refused. -/
def forbidden : List (Input × Obs) :=
  [ -- meter values: rounded up, carry of 1 kept, not in lowest terms, amount not converted
    (Input.meterValue ⟨3, 8⟩ BillingUnit.usd ⟨5, 8⟩ Rounding.floor, Obs.meterValue 0 ⟨1, 1⟩),
    (Input.meterValue ⟨3, 8⟩ BillingUnit.usd ⟨5, 8⟩ Rounding.floor, Obs.meterValue 1 ⟨0, 8⟩),
    (Input.meterValue ⟨3, 8⟩ BillingUnit.usd ⟨5, 8⟩ Rounding.floor, Obs.meterValue 0 zero),
    (Input.meterValue ⟨3, 8⟩ BillingUnit.usd ⟨5, 8⟩ Rounding.floor, Obs.meterValue 2 zero),
    (Input.meterValue ⟨7, 2⟩ BillingUnit.usd zero Rounding.floor, Obs.meterValue 4 zero),
    (Input.meterValue ⟨7, 2⟩ BillingUnit.usd zero Rounding.floor, Obs.meterValue 3 ⟨2, 4⟩),
    (Input.meterValue ⟨7, 2⟩ BillingUnit.usd zero Rounding.floor, Obs.converted ⟨7, 2⟩),
    (Input.meterValue ⟨1, 3⟩ BillingUnit.usd ⟨1, 3⟩ Rounding.floor, Obs.meterValue 1 zero),
    (Input.meterValue zero BillingUnit.usd ⟨5, 2⟩ Rounding.floor, Obs.meterValue 0 ⟨5, 2⟩),
    (Input.meterValue ⟨3, 8⟩ cent zero Rounding.floor, Obs.meterValue 0 ⟨3, 8⟩),
    (Input.meterValue ⟨3, 8⟩ cent zero Rounding.floor, Obs.meterValue 38 zero),
    (Input.meterValue ⟨3, 8⟩ cent zero Rounding.floor, Obs.meterValue 37 ⟨4, 8⟩),
    (Input.meterValue ⟨3, 8⟩ cent ⟨5, 8⟩ Rounding.floor, Obs.meterValue 37 ⟨9, 8⟩),
    (Input.meterValue ⟨3, 8⟩ cent ⟨5, 8⟩ Rounding.floor, Obs.meterValue 1 zero),
    (Input.meterValue ⟨1, 2⟩ BillingUnit.tokens zero Rounding.floor, Obs.meterValue 0 ⟨1, 2⟩),
    (Input.meterValue ⟨1, 2⟩ BillingUnit.tokens zero Rounding.floor,
      Obs.notConvertible BillingUnit.usd),
    (Input.meterValue ⟨1, 2⟩ (BillingUnit.credits ⟨0, 1⟩) zero Rounding.floor,
      Obs.meterValue 0 zero),
    (Input.meterValue ⟨1, 0⟩ BillingUnit.usd zero Rounding.floor, Obs.meterValue 0 zero),
    (Input.meterValue ⟨1, 0⟩ BillingUnit.usd ⟨1, 0⟩ Rounding.floor,
      Obs.ledgerError (LedgerError.zeroDenominator "carry")),
    (Input.meterValue ⟨1, 2⟩ BillingUnit.usd ⟨1, 0⟩ Rounding.floor,
      Obs.ledgerError (LedgerError.zeroDenominator "amount")),
    (Input.meterValue ⟨1, 2⟩ BillingUnit.usd ⟨1, 0⟩ Rounding.floor, Obs.meterValue 0 ⟨1, 2⟩),
    -- responses_read: a field kept unread, the instructions lost or misplaced, a field dropped
    (Input.responsesRead respExample, Obs.chatRequest respExample),
    (Input.responsesRead respExample,
      Obs.chatRequest (obj [("model", str "smart"), ("messages", arr [msg "user" "hi"]),
        ("max_tokens", num 300), ("stream", Json.bool true), ("reasoning_effort", str "low")])),
    (Input.responsesRead respExample,
      Obs.chatRequest (obj [("model", str "smart"),
        ("messages", arr [msg "user" "hi", msg "system" "be brief"]),
        ("max_tokens", num 300), ("stream", Json.bool true), ("reasoning_effort", str "low")])),
    (Input.responsesRead respExample,
      Obs.chatRequest (obj [("model", str "smart"),
        ("messages", arr [msg "system" "be brief", msg "user" "hi"]),
        ("max_output_tokens", num 300), ("stream", Json.bool true),
        ("reasoning_effort", str "low")])),
    (Input.responsesRead respExample,
      Obs.chatRequest (obj [("model", str "smart"),
        ("messages", arr [msg "system" "be brief", msg "user" "hi"]),
        ("max_tokens", num 300), ("stream", Json.bool true)])),
    (Input.responsesRead respMin, Obs.chatRequest (obj [("model", str "smart"),
        ("messages", arr [str "hi"])])),
    (Input.responsesRead respMin, Obs.chatRequest (obj [("model", str "smart"),
        ("messages", arr [msg "user" "hi", msg "user" "hi"])])),
    (Input.responsesRead respMax, Obs.chatRequest (obj [("model", str "m"),
        ("messages", arr [msg "user" "q"]), ("max_tokens", num 2)])),
    (Input.responsesRead respPrev, Obs.chatRequest (obj [("model", str "m"),
        ("messages", arr [msg "user" "q"])])),
    (Input.responsesRead respBuiltin, Obs.chatRequest (obj [("model", str "m"),
        ("messages", arr [msg "user" "q"])])),
    (Input.responsesRead (str "hi"), Obs.chatRequest chatMin),
    -- responses_reply: an error turned into a success, or rewritten
    (Input.responsesReply reply400, Obs.client ⟨200, [], errBody⟩),
    (Input.responsesReply reply429, Obs.client ⟨429, [], errBody⟩),
    (Input.responsesReply reply400, Obs.client ⟨400, [], obj []⟩),
    -- dialect_of: a wrong family, an error where there is none, a dialect of a missing id
    (Input.dialectOf c0 "mis/x", Obs.dialect Dialect.responses),
    (Input.dialectOf c0 "resp/x", Obs.dialect Dialect.chat),
    (Input.dialectOf c0 "anth/x", Obs.dialect Dialect.chat),
    (Input.dialectOf c0 "inter/x", Obs.dialect Dialect.gemini),
    (Input.dialectOf c0 "coh/x", Obs.dialect Dialect.chat),
    (Input.dialectOf c0 "oll/x", Obs.dialect Dialect.chat),
    (Input.dialectOf c0 "oai/gpt", Obs.unknownDeployment "oai/gpt"),
    (Input.dialectOf c0 "nope/x", Obs.dialect Dialect.chat),
    (Input.dialectOf cBad "oai/gpt", Obs.dialect Dialect.chat),
    (Input.dialectOf cBad "nope/x", Obs.unknownDeployment "nope/x"),
    -- embeddings_routed: model not replaced, a chat model served, a missing id served
    (Input.embeddingsRouted c0 "oai/text-embedding-small" embReq,
      Obs.request ⟨"/embeddings", [], embReq⟩),
    (Input.embeddingsRouted c0 "oai/text-embedding-small" embReq,
      Obs.request ⟨"/chat/completions", [], embReq⟩),
    (Input.embeddingsRouted c0 "oai/gpt" embReq,
      Obs.request ⟨"/embeddings", [], obj [("model", str "gpt"),
        ("input", arr [str "a", str "b"]), ("dimensions", num 256),
        ("encoding_format", str "base64")]⟩),
    (Input.embeddingsRouted c0 "nope/x" embReq,
      Obs.request ⟨"/embeddings", [], embReq⟩),
    (Input.embeddingsRouted cBad "nope/x" embReq, Obs.unknownDeployment "nope/x"),
    -- convert of denominator 0: answered as a number, the unit looked at first, the wrong name
    (Input.convert BillingUnit.usd ⟨1, 0⟩ Direction.toUnit, Obs.converted ⟨1, 0⟩),
    (Input.convert cent ⟨1, 0⟩ Direction.toUnit, Obs.converted ⟨100, 0⟩),
    (Input.convert BillingUnit.usd ⟨0, 0⟩ Direction.toUsd, Obs.converted ⟨0, 0⟩),
    (Input.convert BillingUnit.usd ⟨0, 0⟩ Direction.toUsd, Obs.converted ⟨0, 1⟩),
    (Input.convert BillingUnit.tokens ⟨1, 0⟩ Direction.toUnit, Obs.notConvertible BillingUnit.tokens),
    (Input.convert (BillingUnit.credits ⟨0, 1⟩) ⟨1, 0⟩ Direction.toUnit,
      Obs.notConvertible (BillingUnit.credits ⟨0, 1⟩)),
    (Input.convert BillingUnit.usd ⟨1, 0⟩ Direction.toUnit,
      Obs.ledgerError (LedgerError.zeroDenominator "carry")),
    (Input.convert BillingUnit.usd ⟨1, 0⟩ Direction.toUnit,
      Obs.ledgerError (LedgerError.zeroDenominator "amount.den")),
    -- convert of a positive denominator: not in lowest terms, the wrong way, refused
    (Input.convert BillingUnit.usd ⟨2, 4⟩ Direction.toUnit, Obs.converted ⟨2, 4⟩),
    (Input.convert cent ⟨3, 8⟩ Direction.toUnit, Obs.converted ⟨3, 800⟩),
    (Input.convert cent ⟨3, 8⟩ Direction.toUnit, zeroDen),
    (Input.convert BillingUnit.usd ⟨0, 5⟩ Direction.toUnit, Obs.converted ⟨0, 5⟩),
    -- valid counts: an error where there is none, the mantissa read as the count, swapped
    -- fields, a cost not in lowest terms, refused at 2^53 - 1
    (oai (chatU (num 10) (num 5)), invalidAt "usage.prompt_tokens"),
    (oai (chatU (num 10) (num 5)), Obs.usage ⟨5, 0, 0, 10, 0⟩ ⟨1, 40000⟩ none),
    (oai (chatU (num 10) (num 5)), Obs.usage ⟨10, 0, 0, 5, 0⟩ ⟨20, 1000000⟩ none),
    (oai (chatU (Json.num 120 1) (Json.num 70 1)), Obs.usage ⟨120, 0, 0, 70, 0⟩ ⟨13, 50000⟩ none),
    (oai (chatU (Json.num 120 1) (Json.num 70 1)), invalidAt "usage.prompt_tokens"),
    (oai (chatU (num 9007199254740991) (num 0)), invalidAt "usage.prompt_tokens"),
    -- invalid counts read as numbers: as 0, rounded, as their value
    (oai (chatU (num 9007199254740992) (num 5)),
      Obs.usage ⟨9007199254740992, 0, 0, 5, 0⟩ ⟨4503599627370501, 500000⟩ none),
    (oai (chatU (Json.num (-1000000) 0) (Json.num (-1000000) 0)),
      Obs.usage ⟨0, 0, 0, 0, 0⟩ ⟨0, 1⟩ none),
    (oai (chatU (Json.num 125 1) (Json.num 725 2)), Obs.usage ⟨12, 0, 0, 7, 0⟩ ⟨13, 500000⟩ none),
    (oai (chatU (Json.num 125 1) (Json.num 725 2)), Obs.usage ⟨0, 0, 0, 0, 0⟩ ⟨0, 1⟩ none),
    (oai (chatU (lit "1e99999") (num 5)), Obs.usage ⟨0, 0, 0, 5, 0⟩ ⟨1, 100000⟩ none),
    (oai (chatU (str "10") (str "5")), Obs.usage ⟨10, 0, 0, 5, 0⟩ ⟨1, 50000⟩ none),
    (oai (chatU (str "10") (str "5")), Obs.usage ⟨0, 0, 0, 0, 0⟩ ⟨0, 1⟩ none),
    -- invalid counts: another error, the path without its object, the wrong field first
    (oai (chatU (lit "1e99999") (num 5)), Obs.usageError UsageError.notReported),
    (oai (chatU (Json.num (-1000000) 0) (Json.num (-1000000) 0)),
      Obs.usageError (UsageError.inconsistent "usage.prompt_tokens")),
    (oai (chatU (Json.num (-1000000) 0) (Json.num (-1000000) 0)), invalidAt "prompt_tokens"),
    (oai (chatU (num 10) (Json.num (-1) 0)), invalidAt "usage.prompt_tokens"),
    (oai (chatU (str "10") (Json.num (-1) 0)), invalidAt "usage.completion_tokens"),
    -- the order of the checks: an unknown deployment, an error answer come first
    (Input.usage c0 "nope/x" (NativeResponse.body (chatU (Json.num (-1) 0) (num 5))),
      invalidAt "usage.prompt_tokens"),
    (Input.usage c0 "oai/gpt" (NativeResponse.failed ⟨500, [], chatU (Json.num (-1) 0) (num 5)⟩),
      invalidAt "usage.prompt_tokens"),
    -- streams: the literal read as 0 or as no usage, the path of the event rather than the body's
    (Input.usage c0 "oai/gpt" (sse (chatStream "1e99999")), Obs.usage ⟨0, 0, 0, 5, 0⟩ ⟨1, 100000⟩ none),
    (Input.usage c0 "oai/gpt" (sse (chatStream "1e99999")), Obs.usageError UsageError.notReported),
    (Input.usage c0 "anth/x" (sse (anthStream "1e99999")), Obs.usage ⟨0, 0, 0, 5, 0⟩ ⟨1, 100000⟩ none),
    (Input.usage c0 "anth/x" (sse (anthStream "1e99999")),
      invalidAt "message.usage.input_tokens"),
    -- Anthropic: a null cache count refused, a later field named first, a fraction rounded
    (anth (anthC (num 10) Json.null Json.null (num 5)),
      invalidAt "usage.cache_creation_input_tokens"),
    (anth (anthC (num 10) (num 2) (Json.num (-1) 0) (str "5")), invalidAt "usage.output_tokens"),
    (anth (anthC (num 10) (Json.num 15 1) (num 3) (num 5)),
      Obs.usage ⟨10, 3, 1, 5, 0⟩ ⟨1, 50000⟩ none),
    -- charge: charged nothing, the wrong field, the usage command's error
    (Input.charge c0 b0 (q0 (NativeResponse.body (chatU (Json.num (-1000000) 0) (num 5)))),
      Obs.chargeError (ChargeError.usage UsageError.notReported)),
    (Input.charge c0 b0 (q0 (NativeResponse.body (chatU (num 10) (Json.num 725 2)))),
      chargeInvalidAt "usage.prompt_tokens"),
    (Input.charge c0 b0 (q0 (sse (chatStream "1e999999"))),
      Obs.chargeError (ChargeError.usage UsageError.notReported)),
    (Input.charge c0 b0 (q0 (NativeResponse.body (chatU (Json.num (-1000000) 0) (num 5)))),
      Obs.usageError (UsageError.invalid "usage.prompt_tokens")),
    -- charge_answer: reported counts marked estimated, or replaced by an estimate
    (Input.chargeAnswer c0 b0 (aq req13 (Answered.stream (rep (both 1 3) 0 StreamPhase.completed))),
      Obs.charged (rec0 ⟨1, 0, 0, 3, 0⟩ ⟨7, 1000000⟩ ⟨true, true⟩)),
    -- rounded down; not marked; bytes taken as tokens; not charged; refused as unreported
    (Input.chargeAnswer c0 b0 (aq req13 (Answered.stream (rep noUsage 7 StreamPhase.interrupted))),
      Obs.charged (rec0 ⟨3, 0, 0, 1, 0⟩ ⟨1, 200000⟩ ⟨true, true⟩)),
    (Input.chargeAnswer c0 b0 (aq req13 (Answered.stream (rep noUsage 7 StreamPhase.interrupted))),
      Obs.charged (rec0 ⟨4, 0, 0, 2, 0⟩ ⟨1, 125000⟩ reported)),
    (Input.chargeAnswer c0 b0 (aq req13 (Answered.stream (rep noUsage 7 StreamPhase.interrupted))),
      noAnswer),
    -- partial usage: the reported input estimated, or marked
    (Input.chargeAnswer c0 b0
        (aq req13 (Answered.stream (rep (inOnly 10) 7 StreamPhase.interrupted))),
      Obs.charged (rec0 ⟨4, 0, 0, 2, 0⟩ ⟨1, 125000⟩ ⟨true, true⟩)),
    -- not capped; the second limit; the first limit
    (Input.chargeAnswer c0 b0 (aq (textReq "hello, world!" [("max_tokens", num 1)])
        (Answered.stream (rep noUsage 7 StreamPhase.interrupted))),
      Obs.charged (rec0 ⟨4, 0, 0, 2, 0⟩ ⟨1, 125000⟩ ⟨true, true⟩)),
    (Input.chargeAnswer c0 b0
        (aq (textReq "hello, world!" [("max_tokens", num 1), ("max_completion_tokens", num 5)])
          (Answered.stream (rep noUsage 40 StreamPhase.interrupted))),
      Obs.charged (rec0 ⟨4, 0, 0, 5, 0⟩ ⟨7, 500000⟩ ⟨true, true⟩)),
    -- a disconnect while streaming not charged; characters counted; the last message only; 0 as 1
    (Input.chargeAnswer c0 b0 (aq req13 (Answered.stream (rep noUsage 0 StreamPhase.streaming))),
      noAnswer),
    (Input.chargeAnswer c0 b0 (aq (textReq "héllo wörld!" [])
        (Answered.stream (rep noUsage 0 StreamPhase.streaming))),
      Obs.charged (rec0 ⟨3, 0, 0, 0, 0⟩ ⟨3, 1000000⟩ ⟨true, true⟩)),
    -- a failed stream charged
    (Input.chargeAnswer c0 b0 (aq req13 (Answered.stream (rep noUsage 0 StreamPhase.failed))),
      Obs.charged (rec0 ⟨4, 0, 0, 0, 0⟩ ⟨1, 250000⟩ ⟨true, true⟩)),
    -- bytes_per_token ignored (4); 3.5 rounded down; 3.5 read as 3
    (Input.chargeAnswer (cBpt ⟨3, 1⟩) b0
        (aq req13 (Answered.stream (rep noUsage 7 StreamPhase.interrupted))),
      Obs.charged (rec0 ⟨4, 0, 0, 2, 0⟩ ⟨1, 125000⟩ ⟨true, true⟩)),
    (Input.chargeAnswer c0 b0 (aq req13 (Answered.whole (NativeResponse.body chatNoUsage))),
      Obs.chargeError (ChargeError.usage UsageError.notReported)),
    (Input.chargeAnswer c0 b0 (aq req13 (Answered.whole (NativeResponse.failed ⟨500, [], errBody⟩))),
      Obs.charged (rec0 ⟨4, 0, 0, 0, 0⟩ ⟨1, 250000⟩ ⟨true, true⟩)),
    -- the checks skipped
    (Input.chargeAnswer c0 b0
        (aqOn "nope/x" req13 (Answered.stream (rep (both 1 3) 0 StreamPhase.completed))),
      Obs.charged (recOn "nope/x" ⟨1, 0, 0, 3, 0⟩ ⟨7, 1000000⟩ reported)),
    -- charge marking or estimating
    (Input.charge c0 b0 (q0 (NativeResponse.body (chatU (num 1) (num 3)))),
      Obs.charged (rec0 ⟨1, 0, 0, 3, 0⟩ ⟨7, 1000000⟩ ⟨true, true⟩)),
    -- parameters and counts dropped, refused or miscounted: seed refused as an unknown member
    (Input.chat p0 (withMs [("seed", num 4242)]),
      Obs.client ⟨400, [("Content-Type", "application/json")],
      obj [("error", obj [("message", str "an unknown member seed at seed (target chat/none/never)"), ("type", str "invalid_request"), ("code", Json.null), ("param", str "seed"), ("provant", obj [("origin", str "gateway"), ("rule", str "an unknown member seed"), ("retryable", Json.bool false)])])]⟩),
    -- an unknown member refused as invalid_request
    (Input.chat p0 (withMs [("frobnicate", num 1)]),
      Obs.client ⟨400, [("Content-Type", "application/json")],
      obj [("error", obj [("message", str "an unknown member frobnicate at frobnicate (target chat/none/never)"), ("type", str "invalid_request"), ("code", Json.null), ("param", str "frobnicate"), ("provant", obj [("origin", str "gateway"), ("rule", str "an unknown member frobnicate"), ("retryable", Json.bool false)])])]⟩),
    -- Anthropic temperature dropped
    (Input.chat pA (withMs [("temperature", Json.num 37 2)]),
      Obs.request ⟨"/v1/messages", [("anthropic-version", "2023-06-01")],
      obj [("model", str "claude"), ("messages", arr [obj [("role", str "user"), ("content", arr [obj [("type", str "text"), ("text", str "hi")]])]]), ("max_tokens", num 100), ("thinking", obj [("type", str "disabled")]), ("stream", Json.bool false)]⟩),
    -- Gemini stop dropped
    (Input.chat pG (withMs [("stop", arr [str "ZQX"])]),
      Obs.request ⟨"/models/gemini:generateContent", [],
      obj [("contents", arr [obj [("role", str "user"), ("parts", arr [obj [("text", str "hi")]])]]), ("generationConfig", obj [("maxOutputTokens", num 100), ("thinkingConfig", obj [("thinking_level", str "none")])])]⟩),
    -- chat: the second limit (9), not the smaller
    (Input.chat p0 (bareMs [("max_tokens", num 7), ("max_completion_tokens", num 9)]),
      Obs.request ⟨"/chat/completions", [],
      obj [("model", str "gpt"), ("messages", arr [obj [("role", str "user"), ("content", str "hi")]]), ("max_completion_tokens", num 9), ("reasoning_effort", str "none"), ("stream", Json.bool false)]⟩),
    -- two end users: safety_identifier kept, user dropped
    (Input.chat p0 (withMs [("user", str "u-1"), ("safety_identifier", str "u-2")]),
      Obs.request ⟨"/chat/completions", [],
      obj [("model", str "gpt"), ("messages", arr [obj [("role", str "user"), ("content", str "hi")]]), ("max_completion_tokens", num 100), ("reasoning_effort", str "none"), ("stream", Json.bool false), ("user", str "u-2")]⟩),
    -- Anthropic usage without its cache in prompt_tokens
    (Input.reply pA (withMs []) stamp0 (NativeResponse.body (anthC (num 10) (num 20) (num 30) (num 5))),
      Obs.client ⟨200, [("Content-Type", "application/json")],
      obj [("id", str "chatcmpl-gw1"), ("object", str "chat.completion"), ("created", num 1700000000), ("model", str "gpt"), ("choices", arr [obj [("index", num 0), ("message", obj [("role", str "assistant"), ("content", str "hi"), ("provant", obj [("parts", arr [obj [("type", str "text"), ("length", num 2)]])])]), ("finish_reason", str "stop")]]), ("usage", obj [("prompt_tokens", num 10), ("completion_tokens", num 5), ("total_tokens", num 15), ("prompt_tokens_details", obj [("cached_tokens", num 30)])])]⟩) ]


/-! ## Laws: embeddings, the Responses client wire, `dialectOf`, `meterValue` -/

/-- The embeddings and Responses client commands, `streamStartAs`, `dialectOf` and `meterValue`, plain
and through a handle. -/
def isNew : Input → Bool
  | Input.embeddingsRouted _ _ _ => true
  | Input.embeddingsRoutedH _ _ _ => true
  | Input.routeEmbeddings _ => true
  | Input.admitEmbeddings _ _ => true
  | Input.routeEmbeddingsH _ _ => true
  | Input.admitEmbeddingsH _ _ _ => true
  | Input.responsesRead _ => true
  | Input.responsesReply _ => true
  | Input.streamStartAs _ _ _ _ _ => true
  | Input.dialectOf _ _ => true
  | Input.dialectOfH _ _ => true
  | Input.meterValue _ _ _ _ => true
  | _ => false

/-- A command of `isNew` has at most one answer for an input. -/
def CommandsDeterministic (S : Forma.System Input Obs) : Prop :=
  ∀ i o o', isNew i = true → S i o → S i o' → o = o'

/-- A command of `isNew` has an answer, whatever its input. -/
def CommandsTotal (S : Forma.System Input Obs) : Prop :=
  ∀ i, isNew i = true → ∃ o, S i o

/-- A native embeddings request for a deployment of an OpenAI-compatible (chat module) provider goes
to `/embeddings`. Its `model` is the deployment's name; `input`, `dimensions` and `encoding_format`
are the client's values, and one the client left out stays absent. -/
def EmbeddingsRoutedPreserves (S : Forma.System Input Obs) : Prop :=
  ∀ c id req r, S (Input.embeddingsRouted c id req) (Obs.request r) →
    ∀ d ∈ c.deployments, depId d = id → ∀ p ∈ c.providers, p.name = d.provider →
      isChatModule p.module = true →
        r.path = "/embeddings" ∧ get r.body "model" = some (str d.name) ∧
        get r.body "input" = get req "input" ∧
        get r.body "dimensions" = get req "dimensions" ∧
        get r.body "encoding_format" = get req "encoding_format"

/-- `embeddingsRouted` writes a native request only for a deployment of the config whose model has
`embeddings`. -/
def EmbeddingsNeedCapability (S : Forma.System Input Obs) : Prop :=
  ∀ c id req r, S (Input.embeddingsRouted c id req) (Obs.request r) → Embeds c id

/-- For a deployment of the config whose model does not have `embeddings`, the answer is an error
with status 400, or the config's own error. -/
def EmbeddingsRefused (S : Forma.System Input Obs) : Prop :=
  ∀ c d req o, d ∈ c.deployments →
    (∀ m ∈ c.models, m.name = d.model → m.capabilities.embeddings = false) →
    S (Input.embeddingsRouted c (depId d) req) o →
    (∃ e, o = Obs.error e ∧ e.status = 400) ∨ (∃ e, o = Obs.invalidConfig e)

/-- A request with only `model` and a string `input`, for an embeddings model of an
OpenAI-compatible (chat module) provider, is translated, unless the config fails its check. -/
def EmbeddingsAccepted (S : Forma.System Input Obs) : Prop :=
  ∀ c d p mc m s o, d ∈ c.deployments → p ∈ c.providers → p.name = d.provider →
    isChatModule p.module = true → mc ∈ c.models → mc.name = d.model →
    mc.capabilities.embeddings = true →
    S (Input.embeddingsRouted c (depId d) (obj [("model", str m), ("input", str s)])) o →
    (∃ r, o = Obs.request r) ∨ (∃ e, o = Obs.invalidConfig e)

/-- An id the config does not have is answered `unknownDeployment` with that id, or the config's own
error. Stated for `dialectOf`, and for `embeddingsRouted` of a request with only `model` and a
string `input`. -/
def UnknownDeployment (S : Forma.System Input Obs) : Prop :=
  ∀ c id, (∀ d ∈ c.deployments, depId d ≠ id) →
    (∀ m s o, S (Input.embeddingsRouted c id (obj [("model", str m), ("input", str s)])) o →
      o = Obs.unknownDeployment id ∨ ∃ e, o = Obs.invalidConfig e) ∧
    (∀ o, S (Input.dialectOf c id) o →
      o = Obs.unknownDeployment id ∨ ∃ e, o = Obs.invalidConfig e)

/-- `routeEmbeddings` and `admitEmbeddings` never send, retry or move an embeddings request to a
deployment whose model does not have `embeddings`. -/
def EmbeddingsTargetAllowed (S : Forma.System Input Obs) : Prop :=
  ∀ q d t, targetOf d = some t →
    (S (Input.routeEmbeddings q) (Obs.routed d) →  Embeds q.config t.deployment) ∧
    (∀ b u ws, S (Input.admitEmbeddings q b) (Obs.admitted u d ws) →
      Embeds q.config t.deployment)

/-- The charge of an OpenAI embeddings answer with `n` as its prompt and total counts meters `n`
input tokens and no other token. On a model without price tiers the cost is `price.input × n / 10^6`
USD, in lowest terms. -/
def EmbeddingsChargeInputOnly (S : Forma.System Input Obs) : Prop :=
  ∀ c b q n r, q.response = NativeResponse.body (embBody n) →
    S (Input.charge c b q) (Obs.charged r) →
      r.metered.tokens = ⟨n, 0, 0, 0, 0⟩ ∧
      ∀ d ∈ c.deployments, depId d = q.deployment → ∀ m ∈ c.models, m.name = d.model →
        m.price.tiers = [] →
          r.cost.den > 0 ∧ Nat.gcd r.cost.num r.cost.den = 1 ∧
          r.cost.num * (1000000 * m.price.input.den) = m.price.input.num * n * r.cost.den

/-- Through a handle that `load` answered, `embeddingsRoutedH`, `dialectOfH`, `routeEmbeddingsH` and
`admitEmbeddingsH` answer what their plain commands answer with the loaded config and billing
section. Without a billing section `admitEmbeddingsH` answers `noBilling`. -/
def HandleForms (S : Forma.System Input Obs) : Prop :=
  ∀ c bo h, S (Input.load c bo) (Obs.loaded h) →
    (∀ id req o, S (Input.embeddingsRoutedH h id req) o ↔ S (Input.embeddingsRouted c id req) o) ∧
    (∀ id o, S (Input.dialectOfH h id) o ↔ S (Input.dialectOf c id) o) ∧
    (∀ a o, S (Input.routeEmbeddingsH h a) o ↔ S (Input.routeEmbeddings (queryOf c a)) o) ∧
    (∀ b a ba o, bo = some b →
      (S (Input.admitEmbeddingsH h a ba) o ↔
        S (Input.admitEmbeddings (queryOf c a) (billingOf b ba)) o)) ∧
    (bo = none → ∀ a ba, S (Input.admitEmbeddingsH h a ba) Obs.noBilling)

/-- For a deployment of the config, `dialectOf` answers the wire family of its provider's module, or
the config's own error. It answers a family for no other id. -/
def DialectOfModule (S : Forma.System Input Obs) : Prop :=
  (∀ c id x, S (Input.dialectOf c id) (Obs.dialect x) →
    ∃ d ∈ c.deployments, depId d = id ∧
      ∃ p ∈ c.providers, p.name = d.provider ∧ dialectOfModule p.module = x) ∧
  (∀ c d p o, d ∈ c.deployments → p ∈ c.providers → p.name = d.provider →
    S (Input.dialectOf c (depId d)) o →
    o = Obs.dialect (dialectOfModule p.module) ∨ ∃ e, o = Obs.invalidConfig e)

/-- A Responses request with only `model` and a string `input` is read as a chat request with that
model and one user message. `instructions` becomes a system message before it, `max_output_tokens`
becomes `max_tokens`, and nothing else is added. Stated for requests with at most one of these two
members. -/
def ResponsesReadSound (S : Forma.System Input Obs) : Prop :=
  (∀ m s, S (Input.responsesRead (obj [("model", str m), ("input", str s)]))
    (Obs.chatRequest (obj [("model", str m), ("messages", arr [msg "user" s])]))) ∧
  (∀ m i s, S (Input.responsesRead (obj [("model", str m), ("instructions", str i),
      ("input", str s)]))
    (Obs.chatRequest (obj [("model", str m), ("messages", arr [msg "system" i, msg "user" s])]))) ∧
  (∀ m s n, S (Input.responsesRead (obj [("model", str m), ("input", str s),
      ("max_output_tokens", num n)]))
    (Obs.chatRequest (obj [("model", str m), ("messages", arr [msg "user" s]),
      ("max_tokens", num n)])))

/-- A request with `previous_response_id` is refused with a 400 naming that member, one with a
`web_search` tool with a 400, and one that is not an object with an `invalidRequest` 400. The first
two are stated for requests with otherwise only `model` and a string `input`. -/
def ResponsesReadRefuses (S : Forma.System Input Obs) : Prop :=
  (∀ m s p o, S (Input.responsesRead (obj [("model", str m), ("input", str s),
      ("previous_response_id", str p)])) o →
    ∃ e, o = Obs.error e ∧ e.status = 400 ∧ e.param = some "previous_response_id") ∧
  (∀ m s o, S (Input.responsesRead (obj [("model", str m), ("input", str s),
      ("tools", arr [obj [("type", str "web_search")]])])) o →
    ∃ e, o = Obs.error e ∧ e.status = 400) ∧
  (∀ j o, (∀ ms, j ≠ Json.obj ms) → S (Input.responsesRead j) o →
    ∃ e, o = Obs.error e ∧ e.status = 400 ∧ e.cls = ErrorClass.invalidRequest)

/-- The Responses answer of a chat answer with status 200 and one text choice has status 200, the
chat answer's id and creation time, its text as the output text, and its usage as `input_tokens` and
`output_tokens`. -/
def ResponsesReplyText (S : Forma.System Input Obs) : Prop :=
  ∀ id created model t p q hs o,
    S (Input.responsesReply ⟨200, hs, chatBody id created model t p q⟩) o →
    ∃ r, o = Obs.client r ∧ r.status = 200 ∧ get r.body "id" = some (str id) ∧
      get r.body "created_at" = some (num created) ∧ outputText r.body = t ∧
      ((get r.body "usage").bind fun u => get u "input_tokens") = some (num p) ∧
      ((get r.body "usage").bind fun u => get u "output_tokens") = some (num q)

/-- A reply with a status of 400 or more is passed on unchanged. -/
def ResponsesReplyError (S : Forma.System Input Obs) : Prop :=
  ∀ r, 400 ≤ r.status → S (Input.responsesReply r) (Obs.client r)

/-- In a Responses stream in which no step falls back, the first piece is `response.created`, that
event is not sent again, and nothing follows `response.completed`. -/
def ResponsesStreamOrder (S : Forma.System Input Obs) : Prop :=
  ∀ p req stamp rt st ps0 bs e ps,
    S (Input.streamStartAs ClientWire.responses p req stamp rt) (Obs.streamed st ps0 none) →
    StreamRun S st bs e ps →
      (∀ x rest, ps0 ++ ps = x :: rest → isEvent "response.created" x = true) ∧
      (∀ pre x post, ps0 ++ ps = pre ++ x :: post → isEvent "response.created" x = true →
        pre = []) ∧
      (∀ pre x post, ps0 ++ ps = pre ++ x :: post → isEvent "response.completed" x = true →
        post = [])

/-- `streamStartAs .chat` answers what `streamStart` answers, and every state `streamStart` gives
has the chat wire. Every state `streamStartAs .responses` gives has the Responses wire. -/
def StreamWire (S : Forma.System Input Obs) : Prop :=
  (∀ p req stamp rt o,
    S (Input.streamStartAs ClientWire.chat p req stamp rt) o ↔ S (Input.streamStart p req stamp rt) o) ∧
  (∀ p req stamp rt st ps f, S (Input.streamStart p req stamp rt) (Obs.streamed st ps f) →
    st.wire = WireState.chat) ∧
  (∀ p req stamp rt st ps f,
    S (Input.streamStartAs ClientWire.responses p req stamp rt) (Obs.streamed st ps f) →
    ∃ n oi, st.wire = WireState.responses n oi)

/-- `value + carry out = convert(amount, unit) + carry in` exactly; the carry out is in `[0, 1)` and
in lowest terms. Stated for an amount and a carry of positive denominator and a unit with a USD
value. -/
def MeterValueExact (S : Forma.System Input Obs) : Prop :=
  ∀ a u c x y o, 0 < a.den → 0 < c.den → conv u a = some (x, y) →
    S (Input.meterValue a u c Rounding.floor) o →
    ∃ v c', o = Obs.meterValue v c' ∧ 0 < c'.den ∧ c'.num < c'.den ∧
      Nat.gcd c'.num c'.den = 1 ∧
      (v * c'.den + c'.num) * (y * c.den) = (x * c.den + c.num * y) * c'.den

/-- For a unit with a USD value, an amount of denominator 0 is `zeroDenominator "amount"`, and after
a good amount a carry of denominator 0 is `zeroDenominator "carry"`. Tokens, requests and credits of
rate 0 are `notConvertible`, for an amount and a carry of positive denominator. -/
def MeterValueErrors (S : Forma.System Input Obs) : Prop :=
  (∀ a u c o, a.den = 0 → conv u ⟨1, 1⟩ ≠ none →
    S (Input.meterValue a u c Rounding.floor) o →
    o = Obs.ledgerError (LedgerError.zeroDenominator "amount")) ∧
  (∀ a u c o, 0 < a.den → c.den = 0 → conv u ⟨1, 1⟩ ≠ none →
    S (Input.meterValue a u c Rounding.floor) o →
    o = Obs.ledgerError (LedgerError.zeroDenominator "carry")) ∧
  (∀ a u c o, 0 < a.den → 0 < c.den →
    (u = BillingUnit.tokens ∨ u = BillingUnit.requests ∨
      ∃ r : Ratio, u = BillingUnit.credits r ∧ r.num = 0 ∧ 0 < r.den) →
    S (Input.meterValue a u c Rounding.floor) o → o = Obs.notConvertible u)

/-- Over any sequence of amounts metered from carry 0, each step given the carry the one before
answered, the values add up to the floor of the sum of the converted amounts. Stated for a unit with
a USD value and amounts of positive denominator. -/
def MeterValueNoDrift (S : Forma.System Input Obs) : Prop :=
  ∀ u as vs, conv u ⟨1, 1⟩ ≠ none → (∀ a ∈ as, 0 < a.den) → Runs S u ⟨0, 1⟩ as vs →
    vs.sum * (sumConv u as).2 ≤ (sumConv u as).1 ∧
    (sumConv u as).1 < (vs.sum + 1) * (sumConv u as).2


/-! ## Laws: one answer per input, `convert`, token counts, number literals, large requests -/

/-- The commands through a handle, but `chargeAnswerH`. The host passes only handles that `load`
answered; for any other handle the specification may leave the answer open. -/
def takesHandle : Input → Bool
  | Input.routeH .. => true
  | Input.admitH .. => true
  | Input.chargeH .. => true
  | Input.ledgerStepH .. => true
  | Input.usageViewH .. => true
  | Input.chatRoutedH .. => true
  | Input.replyRoutedH .. => true
  | Input.usageH .. => true
  | Input.explainH .. => true
  | Input.embeddingsRoutedH .. => true
  | Input.routeEmbeddingsH .. => true
  | Input.admitEmbeddingsH .. => true
  | Input.dialectOfH .. => true
  | _ => false

/-- A command outside `takesHandle` has at most one answer for an input. -/
def Determined (S : Forma.System Input Obs) : Prop :=
  ∀ i o o', takesHandle i = false → S i o → S i o' → o = o'

/-- `convert` of an amount of denominator 0 answers `zeroDenominator "amount"`, whatever the unit,
the numerator and the direction. `meterValue` answers the same for every unit with a USD value. -/
def ConvertZeroDenominator (S : Forma.System Input Obs) : Prop :=
  (∀ u n d, S (Input.convert u ⟨n, 0⟩ d) zeroDen) ∧
  (∀ u n c, HasUsdValue u → S (Input.meterValue ⟨n, 0⟩ u c Rounding.floor) zeroDen)

/-- For an amount of positive denominator and a unit with a USD value, `convert` is exact and in
lowest terms. USD stays as it is; at a credit rate `r`, `x` USD are `x / r` credits and `x` credits
are `x * r` USD. -/
def ConvertExact (S : Forma.System Input Obs) : Prop :=
  ∀ u d a x y o, 0 < a.den → convD u d a = some (x, y) → S (Input.convert u a d) o →
    ∃ v, o = Obs.converted v ∧ 0 < v.den ∧ Nat.gcd v.num v.den = 1 ∧ v.num * y = x * v.den

/-- Tokens, requests and credits of rate 0 have no USD value: `convert` of an amount of positive
denominator is `notConvertible`. -/
def ConvertNoValue (S : Forma.System Input Obs) : Prop :=
  ∀ u d a o, 0 < a.den →
    (u = BillingUnit.tokens ∨ u = BillingUnit.requests ∨
      ∃ r : Ratio, u = BillingUnit.credits r ∧ r.num = 0 ∧ 0 < r.den) →
    S (Input.convert u a d) o → o = Obs.notConvertible u

/-- On every deployment of an OpenAI-compatible (chat module) provider, a prompt count that is not a
whole number below 2^53 is `usage_invalid` at `usage.prompt_tokens`, for `usage` and for `charge`,
whatever whole number the completion count is. The config, the billing section, the user or the key
may be refused first. The provider and deployment names must not contain `/`, and the provider is
the first of its name. On the example config, after a valid prompt count, an invalid completion
count is `usage_invalid` at `usage.completion_tokens` for `usage`. -/
def UsageInvalidChat (S : Forma.System Input Obs) : Prop :=
  (∀ c d p r pb x k, d ∈ c.deployments →
    c.providers.find? (fun q => q.name == d.provider) = some p → p.module = Module.chat r pb →
    '/' ∉ d.provider.toList → '/' ∉ d.name.toList → invalidCount x →
    (∀ o, S (Input.usage c (depId d) (NativeResponse.body (chatU x (num k)))) o →
      o = invalidAt "usage.prompt_tokens" ∨ ∃ e, o = Obs.invalidConfig e) ∧
    (∀ b q o, q.deployment = depId d → q.response = NativeResponse.body (chatU x (num k)) →
      S (Input.charge c b q) o →
      o = chargeInvalidAt "usage.prompt_tokens" ∨ (∃ e, o = Obs.invalidConfig e) ∨
      (∃ e, o = Obs.invalidBilling e) ∨
      (∃ u, o = Obs.chargeError (ChargeError.unknownUser u)) ∨
      (∃ k', o = Obs.chargeError (ChargeError.unknownKey k')))) ∧
  (∀ n y o, n < 2 ^ 53 → invalidCount y → S (oai (chatU (num n) y)) o →
    o = invalidAt "usage.completion_tokens")

/-- On the example config, `usage` and `charge` read the two counts of an OpenAI chat answer only
when each is a whole number below 2^53 (or null, read as 0), and read it as its value. Two valid
counts, with any exponent, give exactly those tokens and the exact cost in lowest terms, without a
price tier. -/
def UsageBoundedChat (S : Forma.System Input Obs) : Prop :=
  (∀ x y u c t, S (oai (chatU x y)) (Obs.usage u c t) →
    Denotes x u.input ∧ Denotes y u.output ∧ u.cacheRead = 0 ∧ u.cacheWrite = 0 ∧
    u.reasoning = 0 ∧ u.input < 2 ^ 53 ∧ u.output < 2 ^ 53) ∧
  (∀ x y r, S (Input.charge c0 b0 (q0 (NativeResponse.body (chatU x y)))) (Obs.charged r) →
    Denotes x r.metered.tokens.input ∧ Denotes y r.metered.tokens.output ∧
    r.metered.tokens.input < 2 ^ 53 ∧ r.metered.tokens.output < 2 ^ 53) ∧
  (∀ n m e f o, n < 2 ^ 53 → m < 2 ^ 53 →
    S (oai (chatU (Json.num (Int.ofNat (n * 10 ^ e)) e) (Json.num (Int.ofNat (m * 10 ^ f)) f))) o →
    ∃ c, o = Obs.usage ⟨n, 0, 0, m, 0⟩ c none ∧ 0 < c.den ∧ Nat.gcd c.num c.den = 1 ∧
      c.num * 1000000 = (n + 2 * m) * c.den)

/-- On the example config, an invalid input count of an Anthropic answer is `usage_invalid` at
`usage.input_tokens`, whatever whole number the output count is. After a valid input count, an
invalid cache-read count is `usage_invalid` at `usage.cache_read_input_tokens`, whatever the
cache-write and output counts are. -/
def UsageInvalidAnthropic (S : Forma.System Input Obs) : Prop :=
  (∀ x k o, invalidCount x → S (anth (anthU x (num k))) o → o = invalidAt "usage.input_tokens") ∧
  (∀ n x w y o, n < 2 ^ 53 → invalidCount x →
    S (anth (anthC (num n) w x y)) o → o = invalidAt "usage.cache_read_input_tokens")

/-- Checked on fixed cases: two OpenAI chat answers on the example config. Counts of 10 and 5 are
charged as exactly those tokens at 1/50000 USD, and `12.0` and `7.0` as 12 and 7 tokens at 13/500000
USD. -/
def ChargeExact (S : Forma.System Input Obs) : Prop :=
  Answers S (Input.charge c0 b0 (q0 (NativeResponse.body (chatU (num 10) (num 5)))))
    (fun o => match o with
      | Obs.charged r => r.metered.tokens == ⟨10, 0, 0, 5, 0⟩ && r.cost == ⟨1, 50000⟩
      | _ => false) ∧
  Answers S (Input.charge c0 b0 (q0 (NativeResponse.body (chatU (Json.num 120 1) (Json.num 70 1)))))
    (fun o => match o with
      | Obs.charged r => r.metered.tokens == ⟨12, 0, 0, 7, 0⟩ && r.cost == ⟨13, 500000⟩
      | _ => false)

/-- Checked on fixed cases: one answer for each of the nine deployments of the example config, with
the counts of `badCounts` and `goodCounts`. If the answer with counts 10 and 5 is read with input
10, then each of `badCounts` as input or output count is `usage_invalid`, for `usage` and for
`charge`, and each of `goodCounts` as input count (output 0) is read and charged as its value.
`BadCount` states this for every count. -/
def UsageEveryModule (S : Forma.System Input Obs) : Prop :=
  ∀ dm ∈ moduleAnswers,
    Answers S (Input.usage c0 dm.1 (NativeResponse.body (dm.2 (num 10) (num 5) (num 15))))
      (inputIs 10) →
      (∀ x ∈ badCounts,
        Answers S (Input.usage c0 dm.1 (NativeResponse.body (dm.2 x (num 5) (num 15))))
          isInvalid ∧
        Answers S (Input.usage c0 dm.1 (NativeResponse.body (dm.2 (num 10) x (num 15))))
          isInvalid ∧
        Answers S (Input.charge c0 b0 (qOn dm.1 (NativeResponse.body (dm.2 x (num 5) (num 15)))))
          isChargeInvalid ∧
        Answers S (Input.charge c0 b0 (qOn dm.1 (NativeResponse.body (dm.2 (num 10) x (num 15)))))
          isChargeInvalid) ∧
      (∀ xn ∈ goodCounts,
        Answers S (Input.usage c0 dm.1
            (NativeResponse.body (dm.2 xn.1 (num 0) (num xn.2)))) (inputIs xn.2) ∧
        Answers S (Input.charge c0 b0 (qOn dm.1
            (NativeResponse.body (dm.2 xn.1 (num 0) (num xn.2))))) (chargedInput xn.2))

/-- Checked on fixed cases: one OpenAI and one Anthropic stream, with the input count written as
each of `badTexts` and `goodTexts`. If the stream with the count `10` is read with input 10, then a
text of `badTexts` is `usage_invalid` and a text of `goodTexts` is read as its value. -/
def UsageStreams (S : Forma.System Input Obs) : Prop :=
  (Answers S (Input.usage c0 "oai/gpt" (sse (chatStream "10"))) (inputIs 10) →
    (∀ t ∈ badTexts, Answers S (Input.usage c0 "oai/gpt" (sse (chatStream t))) isInvalid) ∧
    (∀ tn ∈ goodTexts,
      Answers S (Input.usage c0 "oai/gpt" (sse (chatStream tn.1))) (inputIs tn.2))) ∧
  (Answers S (Input.usage c0 "anth/x" (sse (anthStream "10"))) (inputIs 10) →
    (∀ t ∈ badTexts, Answers S (Input.usage c0 "anth/x" (sse (anthStream t))) isInvalid) ∧
    (∀ tn ∈ goodTexts,
      Answers S (Input.usage c0 "anth/x" (sse (anthStream tn.1))) (inputIs tn.2)))

/-- Checked on fixed cases: one OpenAI chat answer. `usage_invalid` is decided before
`inconsistent`: if 20 cached tokens in a prompt of 10 are `inconsistent`, the same answer with a
completion count of -1 is `usage_invalid` at `usage.completion_tokens`. -/
def InvalidBeforeInconsistent (S : Forma.System Input Obs) : Prop :=
  Answers S (oai (chatBodyU (obj [("prompt_tokens", num 10),
      ("prompt_tokens_details", obj [("cached_tokens", num 20)]), ("completion_tokens", num 5)])))
    isInconsistent →
  Answers S (oai (chatBodyU (obj [("prompt_tokens", num 10),
      ("prompt_tokens_details", obj [("cached_tokens", num 20)]),
      ("completion_tokens", Json.num (-1) 0)])))
    (fun o => decide (o = invalidAt "usage.completion_tokens"))

/-- The example config and billing section load. Through that handle an invalid prompt count of an
OpenAI chat answer is `usage_invalid` at `usage.prompt_tokens`, for `usageH` and for `chargeH`,
whatever whole number the completion count is. -/
def UsageHandleForms (S : Forma.System Input Obs) : Prop :=
  Answers S (Input.load c0 (some b0)) isLoaded ∧
  ∀ h, S (Input.load c0 (some b0)) (Obs.loaded h) →
    (∀ x k o, invalidCount x →
      S (Input.usageH h "oai/gpt" (NativeResponse.body (chatU x (num k)))) o →
      o = invalidAt "usage.prompt_tokens") ∧
    (∀ x k o, invalidCount x →
      S (Input.chargeH h (q0 (NativeResponse.body (chatU x (num k))))) o →
      o = chargeInvalidAt "usage.prompt_tokens")

/-- Checked on fixed cases: the literals of `readTable` as the argument of one tool call, read by
`decode` and `decodeStream` from OpenAI and Anthropic answers (`decode` of the Anthropic answer:
those of `bigLits` only). A literal whose written exponent is 50 or more, of either sign, is kept
as its text; any other is read as its number. Each part holds if the same answer with the argument
`1` is read as a turn. -/
def NumLitRead (S : Forma.System Input Obs) : Prop :=
  (Answers S (Input.decode p0 conv0 (oaiCall (argsOf "1"))) isTurn →
    ∀ te ∈ readTable,
      Answers S (Input.decode p0 conv0 (oaiCall (argsOf te.1))) (callsWith (mems [("a", te.2)]))) ∧
  (Answers S (Input.decode pA conv0 (anthCall (obj [("a", num 1)]))) isTurn →
    ∀ l ∈ bigLits,
      Answers S (Input.decode pA conv0 (anthCall (obj [("a", lit l)])))
        (callsWith (mems [("a", lit l)]))) ∧
  (Answers S (Input.decodeStream p0 conv0 (StreamInput.text (chatCallStream "1"))) isTurn →
    ∀ te ∈ readTable,
      Answers S (Input.decodeStream p0 conv0 (StreamInput.text (chatCallStream te.1)))
        (callsWith (mems [("a", te.2)]))) ∧
  (Answers S (Input.decodeStream pA conv0 (StreamInput.text (anthCallStream "1"))) isTurn →
    ∀ te ∈ readTable,
      Answers S (Input.decodeStream pA conv0 (StreamInput.text (anthCallStream te.1)))
        (callsWith (mems [("a", te.2)])))

/-- Checked on fixed cases: the literals of `carriedLits` in the arguments of one tool call or in
one tool schema, for OpenAI and Anthropic. A literal is carried as its text from a client request
into the native request of `chat` and `chatRouted`, from a provider's tool call into the reply and
the client stream of `reply`, and through `responsesRead` and `responsesReply`; the usage of a
stream with such a tool call is still read. Each part holds if the same input with the literal `1`
is accepted. -/
def NumLitCarried (S : Forma.System Input Obs) : Prop :=
  (∀ p ∈ [p0, pA], ∀ v ∈ [true, false],
    ∀ cmd ∈ [Input.chat p, Input.chatRouted p],
      Answers S (cmd (callReq v (argsOf "1") (num 1))) isRequest →
        ∀ l ∈ carriedLits,
          Answers S (cmd (callReq v (argsOf l) (num 1))) (fun o => isRequest o && carries l o) ∧
          Answers S (cmd (callReq v (argsOf "1") (lit l)))
            (fun o => isRequest o && carriesLit l o)) ∧
  (Answers S (Input.reply p0 (toolsReq false) stamp0 (NativeResponse.body (oaiCall (argsOf "1"))))
      isClient200 →
    ∀ l ∈ carriedLits,
      Answers S (Input.reply p0 (toolsReq false) stamp0 (NativeResponse.body (oaiCall (argsOf l))))
        (fun o => isClient200 o && carries l o)) ∧
  (Answers S (Input.reply pA (toolsReq false) stamp0
      (NativeResponse.body (anthCall (obj [("a", num 1)])))) isClient200 →
    ∀ l ∈ carriedLits,
      Answers S (Input.reply pA (toolsReq false) stamp0
          (NativeResponse.body (anthCall (obj [("a", lit l)]))))
        (fun o => isClient200 o && carries l o)) ∧
  (Answers S (Input.reply p0 (toolsReq true) stamp0 (sse (chatCallStream "1"))) isClientStream →
    ∀ l ∈ carriedLits,
      Answers S (Input.reply p0 (toolsReq true) stamp0 (sse (chatCallStream l)))
        (fun o => isClientStream o && carries l o)) ∧
  (Answers S (Input.reply pA (toolsReq true) stamp0 (sse (anthCallStream "1"))) isClientStream →
    ∀ l ∈ carriedLits,
      Answers S (Input.reply pA (toolsReq true) stamp0 (sse (anthCallStream l)))
        (fun o => isClientStream o && carries l o)) ∧
  (∀ v ∈ [false, true],
    Answers S (Input.responsesRead (respCallReq v (argsOf "1"))) isChatRequest →
      ∀ l ∈ carriedLits,
        Answers S (Input.responsesRead (respCallReq v (argsOf l)))
          (fun o => isChatRequest o && carries l o)) ∧
  (Answers S (Input.responsesReply ⟨200, [], oaiCall (argsOf "1")⟩) isClient200 →
    ∀ l ∈ carriedLits,
      Answers S (Input.responsesReply ⟨200, [], oaiCall (argsOf l)⟩)
        (fun o => isClient200 o && carries l o)) ∧
  (Answers S (Input.usage c0 "oai/gpt" (sse (chatCallStream "1"))) (inputIs 10) →
    ∀ l ∈ carriedLits, Answers S (Input.usage c0 "oai/gpt" (sse (chatCallStream l))) (inputIs 10))

/-- Checked on fixed cases: each literal of `carriedLits` as `max_tokens`, `temperature` or `top_p`
of a client request is a 400 naming that member, for `chat`, `chatRouted` and `streamStart`, on one
OpenAI and one Anthropic target. -/
def NumLitNoValue (S : Forma.System Input Obs) : Prop :=
  ∀ p ∈ [p0, pA], ∀ k ∈ ["max_tokens", "temperature", "top_p"], ∀ l ∈ carriedLits,
    Answers S (Input.chat p (numReq false k (lit l))) (is400Param k) ∧
    Answers S (Input.chatRouted p (numReq false k (lit l))) (is400Param k) ∧
    Answers S (Input.streamStart p (numReq true k (lit l)) stamp0 none) (is400Param k)

/-- Alternating user and assistant messages, `n + 1` user ones. -/
def chatTurns : Nat → List Json
  | 0 => [msg "user" "hi"]
  | n + 1 => msg "user" "hi" :: msg "assistant" "ok" :: chatTurns n

def manyReq (n : Nat) : Json :=
  obj [("model", str "gpt"), ("max_tokens", num 100), ("messages", arr (chatTurns n))]

/-- Checked on fixed cases, on one OpenAI and one Anthropic target: tool-call arguments nested 100
deep (arrays and objects), an array of 100 elements, an object of 30 members, and a conversation of
201 messages are translated if the same request with one small argument, or with one message, is.
The law says nothing about other sizes. -/
def LargeAccepted (S : Forma.System Input Obs) : Prop :=
  ∀ p ∈ [p0, pA],
    (∀ v ∈ [true, false],
      Answers S (Input.chat p (callReq v (argsOf "1") (num 1))) isRequest →
        ∀ a ∈ [deepArr 100, deepObj 100, wideArr 99, wideObj 29],
          Answers S (Input.chat p (callReq v (argsOf a) (num 1))) isRequest) ∧
    (Answers S (Input.chat p (manyReq 0)) isRequest →
      Answers S (Input.chat p (manyReq 100)) isRequest)

/-! ## Laws: stream reports, estimated charges, request parameters, usage, ids -/

/-- Checked on fixed cases: the specification allows every observation of `accountingAllowed` and
none of `accountingForbidden`. -/
def AccountingCases (S : Forma.System Input Obs) : Prop :=
  (∀ x ∈ accountingAllowed, S x.1 x.2) ∧ (∀ x ∈ accountingForbidden, ¬ S x.1 x.2)

/-- `streamReport`, `chargeAnswer` and `chargeAnswerH` have at most one answer for an input,
`chargeAnswerH` with any handle. -/
def AccountingDeterministic (S : Forma.System Input Obs) : Prop :=
  ∀ i o o', isAccounting i = true → S i o → S i o' → o = o'

/-- `streamReport`, `chargeAnswer` and `chargeAnswerH` have an answer, whatever the input. -/
def AccountingTotal (S : Forma.System Input Obs) : Prop :=
  ∀ i, isAccounting i = true → ∃ o, S i o

/-- `streamReport` answers a report. `chargeAnswer` answers one of the kinds `charge` answers:
`charged`, `chargeError`, `invalidConfig` or `invalidBilling`. -/
def AccountingKinds (S : Forma.System Input Obs) : Prop :=
  (∀ st o, S (Input.streamReport st) o → ∃ r, o = Obs.streamReported r) ∧
  (∀ c b q, Answers S (Input.chargeAnswer c b q) isChargeAnswer)

/-- Checked on fixed cases: eleven OpenAI and Anthropic sessions, reported before the first byte,
between feeds or after the end. The report has the usage read so far (both sides, the input only, or
none), the content bytes shown to the client, and the phase. -/
def StreamReportsRead (S : Forma.System Input Obs) : Prop :=
  ReportsAs S p0 sReq [] none (rep noUsage 0 StreamPhase.streaming) ∧
  ReportsAs S p0 sReq ((chatStream "10").take 1) none (rep noUsage 2 StreamPhase.streaming) ∧
  ReportsAs S p0 sReq (chatStream "10") (some StreamEnd.clean)
    (rep (both 10 5) 2 StreamPhase.completed) ∧
  ReportsAs S pA sReq (anthStream "10") (some StreamEnd.clean)
    (rep (both 10 5) 2 StreamPhase.completed) ∧
  ReportsAs S p0 sReq chatStreamD (some StreamEnd.clean)
    (rep ⟨some ⟨60, 40, 0⟩, some ⟨13, 7⟩⟩ 2 StreamPhase.completed) ∧
  ReportsAs S pA sReq anthStreamC (some StreamEnd.clean)
    (rep ⟨some ⟨10, 30, 20⟩, some ⟨5, 0⟩⟩ 2 StreamPhase.completed) ∧
  ReportsAs S p0 sReq chatNoUsageStream (some StreamEnd.clean)
    (rep noUsage 2 StreamPhase.completed) ∧
  ReportsAs S p0 sReq ((chatStream "10").take 1) (some StreamEnd.cut)
    (rep noUsage 2 StreamPhase.interrupted) ∧
  ReportsAs S pA sReq ((anthStream "10").take 3) (some StreamEnd.cut)
    (rep (inOnly 10) 2 StreamPhase.interrupted) ∧
  ReportsAs S pA sReq ((anthStream "10").take 1) (some StreamEnd.cut)
    (rep (inOnly 10) 0 StreamPhase.failed) ∧
  ReportsAs S p0 sReq [] (some (StreamEnd.providerError ⟨500, [], errBody⟩))
    (rep noUsage 0 StreamPhase.failed)

/-- When a stream report is charged on a deployment of a text model, a side of the usage that the
report holds is charged with exactly its counts and is not marked estimated. A side it lacks is
marked estimated. -/
def ReportedWins (S : Forma.System Input Obs) : Prop :=
  ∀ c b q r rec, TextTarget c q.deployment → q.answer = Answered.stream r →
    S (Input.chargeAnswer c b q) (Obs.charged rec) →
    (∀ it, r.usage.input = some it →
      rec.metered.tokens.input = it.input ∧ rec.metered.tokens.cacheRead = it.cacheRead ∧
      rec.metered.tokens.cacheWrite = it.cacheWrite ∧ rec.estimated.input = false) ∧
    (∀ ot, r.usage.output = some ot →
      rec.metered.tokens.output = ot.output ∧ rec.metered.tokens.reasoning = ot.reasoning ∧
      rec.estimated.output = false) ∧
    (r.usage.input = none → rec.estimated.input = true) ∧
    (r.usage.output = none → rec.estimated.output = true)

/-- What `chargeAnswer` estimates from a stream report, for a plain chat request (`plainText`) on a
deployment of a text model. A missing input is `⌈T / b⌉` tokens, `T` the UTF-8 bytes of the
messages' text and `b` the model's bytes per token (4 if not given), without cache tokens. A missing
output is `⌈F / b⌉` tokens, `F` the content bytes forwarded, at most the request's output limit (the
smaller of `max_tokens` and `max_completion_tokens`), without reasoning tokens. -/
def EstimateFormula (S : Forma.System Input Obs) : Prop :=
  ∀ c b q r rec d m T L, d ∈ c.deployments → depId d = q.deployment → m ∈ c.models →
    m.name = d.model → m.capabilities.embeddings = false →
    plainText q.request = some T → limitOf q.request = some L → q.answer = Answered.stream r →
    S (Input.chargeAnswer c b q) (Obs.charged rec) →
    (r.usage.input = none →
      rec.metered.tokens.input = estTokens T (bptOf m) ∧ rec.metered.tokens.cacheRead = 0 ∧
      rec.metered.tokens.cacheWrite = 0) ∧
    (r.usage.output = none →
      rec.metered.tokens.output = capBy L (estTokens r.forwarded (bptOf m)) ∧
      rec.metered.tokens.reasoning = 0)

/-- An estimated output, with its reasoning, is at most the request's output limit. Stated for
requests without a repeated member whose limit `limitOf` reads. -/
def EstimateBounded (S : Forma.System Input Obs) : Prop :=
  ∀ c b q rec L, distinct (keysOf q.request) = true → limitOf q.request = some (some L) →
    S (Input.chargeAnswer c b q) (Obs.charged rec) → rec.estimated.output = true →
    rec.metered.tokens.output + rec.metered.tokens.reasoning ≤ L

/-- Of two stream reports that differ only in the forwarded bytes, the one with fewer bytes is not
charged more output tokens, provider cost or client charge than the other. -/
def EstimateMonotone (S : Forma.System Input Obs) : Prop :=
  ∀ c b (q : AnswerQuery) (r : StreamReport) (F F' : Nat) (rec rec' : ChargeRecord), F ≤ F' →
    S (Input.chargeAnswer c b { q with answer := Answered.stream { r with forwarded := F } })
      (Obs.charged rec) →
    S (Input.chargeAnswer c b { q with answer := Answered.stream { r with forwarded := F' } })
      (Obs.charged rec') →
    rec.metered.tokens.output ≤ rec'.metered.tokens.output ∧ ratioLe rec.cost rec'.cost ∧
      ratioLe rec.charge rec'.charge

/-- Estimated tokens are priced as reported ones. On an OpenAI-compatible deployment of a text
model, a record of `chargeAnswer` with an estimated side is, but for `estimated`, the record
`charge` gives for an answer that reports exactly its input and output counts. Stated for records
without cache, reasoning, image, audio or tool counts, and with both counts below 2^53. -/
def SamePriceFormula (S : Forma.System Input Obs) : Prop :=
  ∀ c b q rec, ChatTarget c q.deployment →
    S (Input.chargeAnswer c b q) (Obs.charged rec) →
    (rec.estimated.input = true ∨ rec.estimated.output = true) →
    rec.metered.tokens.cacheRead = 0 → rec.metered.tokens.cacheWrite = 0 →
    rec.metered.tokens.reasoning = 0 → rec.metered.images = 0 → rec.metered.toolCalls = [] →
    rec.metered.audioSeconds = ⟨0, 1⟩ → rec.metered.tokens.input < 9007199254740992 →
    rec.metered.tokens.output < 9007199254740992 →
    ∀ o, S (Input.charge c b (cqOf q (NativeResponse.body
        (chatU (num rec.metered.tokens.input) (num rec.metered.tokens.output))))) o →
      o = Obs.charged { rec with estimated := reported }

/-- A body that `charge` charges is charged by `chargeAnswer` with exactly the same record, whatever
the request. For streams this is checked on the four of `exampleStreams`: given whole, or as the
report of a session fed the stream, `chargeAnswer` answers what `charge` answers for the raw
stream. -/
def CompleteUnchanged (S : Forma.System Input Obs) : Prop :=
  (∀ c b q req x rec, q.response = NativeResponse.body x →
    S (Input.charge c b q) (Obs.charged rec) →
    ∀ o, S (Input.chargeAnswer c b (aqOf q req (Answered.whole (NativeResponse.body x)))) o →
      o = Obs.charged rec) ∧
  (∀ x ∈ exampleStreams, ∀ o o',
    S (Input.charge c0 b0 (qOn x.2.1 (sse x.2.2))) o →
    S (Input.chargeAnswer c0 b0 (aqOn x.2.1 sReq (Answered.whole (sse x.2.2)))) o' → o' = o) ∧
  (∀ x ∈ exampleStreams, SessionCharged S x.1 x.2.1 x.2.2)

/-- No record of `charge` or `chargeH` is marked estimated. -/
def ChargeNotEstimated (S : Forma.System Input Obs) : Prop :=
  (∀ c b q rec, S (Input.charge c b q) (Obs.charged rec) → rec.estimated = reported) ∧
  (∀ h q rec, S (Input.chargeH h q) (Obs.charged rec) → rec.estimated = reported)

/-- `chargeAnswer` checks the config, the billing section, the user, the key and the deployment as
`charge` does: when one of the two fails a check, the other answers the same error. -/
def ChecksAsCharge (S : Forma.System Input Obs) : Prop :=
  ∀ c b q o o', S (Input.charge c b (cqOf q (NativeResponse.failed ⟨500, [], errBody⟩))) o →
    S (Input.chargeAnswer c b q) o' →
    (isCheckError o = true → o' = o) ∧ (isCheckError o' = true → o' = o)

/-- A stream report in phase `failed` is answered as `charge` answers an HTTP error. An HTTP error,
or no answer at all, is answered as `charge` answers the same. -/
def NoAnswerNotCharged (S : Forma.System Input Obs) : Prop :=
  (∀ c b q r o o', q.answer = Answered.stream r → r.phase = StreamPhase.failed →
    S (Input.charge c b (cqOf q (NativeResponse.failed ⟨500, [], errBody⟩))) o →
    S (Input.chargeAnswer c b q) o' → o' = o) ∧
  (∀ c b q e o o', q.answer = Answered.whole (NativeResponse.failed e) →
    S (Input.charge c b (cqOf q (NativeResponse.failed e))) o →
    S (Input.chargeAnswer c b q) o' → o' = o) ∧
  (∀ c b q t o o', q.answer = Answered.whole (NativeResponse.transport t) →
    S (Input.charge c b (cqOf q (NativeResponse.transport t))) o →
    S (Input.chargeAnswer c b q) o' → o' = o)

/-- On a deployment of a text model, when the checks pass, every stream report of a plain chat
request that did not fail is charged: streaming, interrupted or completed, with or without usage.
Stated for reports without images or tool calls. -/
def IncompleteCharged (S : Forma.System Input Obs) : Prop :=
  ∀ c b q r T, TextTarget c q.deployment → q.answer = Answered.stream r →
    plainText q.request = some T → r.images = 0 → r.toolCalls = [] →
    r.phase ≠ StreamPhase.failed →
    S (Input.charge c b (cqOf q (NativeResponse.failed ⟨500, [], errBody⟩))) noAnswer →
    ∀ o, S (Input.chargeAnswer c b q) o → ∃ rec, o = Obs.charged rec

/-- When `charge` finds the usage of a whole OpenAI chat answer missing, invalid or inconsistent,
`chargeAnswer` charges it with both sides estimated. Stated for plain chat requests on an
OpenAI-compatible deployment of a text model, and for one answer body with any `usage` member or
none. -/
def WholeEstimated (S : Forma.System Input Obs) : Prop :=
  ∀ c b q x o T, ChatTarget c q.deployment → plainText q.request = some T →
    (x = chatNoUsage ∨ ∃ u, x = chatBodyU u) →
    q.answer = Answered.whole (NativeResponse.body x) →
    S (Input.charge c b (cqOf q (NativeResponse.body x))) o → isUsageMissing o = true →
    ∀ o', S (Input.chargeAnswer c b q) o' →
      ∃ rec, o' = Obs.charged rec ∧ rec.estimated = ⟨true, true⟩

/-- Through a handle that `load` answered, `chargeAnswerH` answers what `chargeAnswer` answers with
the loaded config and billing section, and `noBilling` without a billing section. -/
def AnswerHandleForms (S : Forma.System Input Obs) : Prop :=
  ∀ c bo h, S (Input.load c bo) (Obs.loaded h) →
    (∀ b q o, bo = some b → (S (Input.chargeAnswerH h q) o ↔ S (Input.chargeAnswer c b q) o)) ∧
    (bo = none → ∀ q, S (Input.chargeAnswerH h q) Obs.noBilling)

/-- Stated for the example config with any `bytes_per_token` on its chat model. An amount of 0 is
`nonPositiveBytesPerToken` at its path, for `load`, `charge` and `chargeAnswer`; a positive
numerator over a denominator of 0 is `zeroDenominator` for `load`; every positive amount loads. -/
def BytesPerTokenChecked (S : Forma.System Input Obs) : Prop :=
  (∀ d o, S (Input.load (cBpt ⟨0, d + 1⟩) none) o →
    o = bptError ConfigProblem.nonPositiveBytesPerToken) ∧
  (∀ n o, S (Input.load (cBpt ⟨n + 1, 0⟩) none) o →
    ∃ e, o = Obs.invalidConfig e ∧ e.problem = ConfigProblem.zeroDenominator) ∧
  (∀ n d, Answers S (Input.load (cBpt ⟨n + 1, d + 1⟩) none) isLoaded) ∧
  (∀ d q o, S (Input.chargeAnswer (cBpt ⟨0, d + 1⟩) b0 q) o →
    o = bptError ConfigProblem.nonPositiveBytesPerToken) ∧
  (∀ d q o, S (Input.charge (cBpt ⟨0, d + 1⟩) b0 q) o →
    o = bptError ConfigProblem.nonPositiveBytesPerToken)

/-- Checked on fixed cases: the members of `askingMembers`, `max_completion_tokens` and
`parallel_tool_calls` false, each with one value, on the 15 target profiles. A member is carried
into the native request (its value is found there, under any name) or refused with a 400 naming it.
The same is checked for the members of `respMembers` in a Responses request, which are carried into
the chat request or refused. -/
def ParamsNeverDropped (S : Forma.System Input Obs) : Prop :=
  (∀ p ∈ profiles, ∀ x ∈ askingMembers,
    Answers S (Input.chat p (withMs [(x.1, x.2.1)])) (carriedOrRefused x.1 x.2.2)) ∧
  (∀ p ∈ profiles,
    Answers S (Input.chat p (bareMs [("max_completion_tokens", num 78)]))
      (carriedOrRefused "max_completion_tokens" (valIn (num 78)))) ∧
  (∀ p ∈ profiles,
    Answers S (Input.chat p (toolMs [("parallel_tool_calls", Json.bool false)]))
      (carriedOrRefused "parallel_tool_calls"
        (fun j => pairIn "parallel_tool_calls" (Json.bool false) j ||
          pairIn "disable_parallel_tool_use" (Json.bool true) j))) ∧
  (∀ x ∈ respMembers,
    Answers S (Input.responsesRead (respWith [(x.1, x.2.1)]))
      (fun o => chatRequestWith x.2.2.1 o || is400Param x.2.2.2 o || is400Param x.1 o))

/-- Checked on fixed cases: each member of `passMembers` reaches one OpenAI chat target with its
name and value. -/
def ParamsPassedThrough (S : Forma.System Input Obs) : Prop :=
  ∀ x ∈ passMembers, Answers S (Input.chat p0 (withMs [x])) (requestWith (at1 x.1 x.2))

/-- Checked on fixed cases, with one or two values for each member. Anthropic gets `temperature`,
`top_p` and `stop` (as `stop_sequences`), and on its own API the end user as `metadata.user_id`.
Gemini gets `generationConfig` with `temperature`, `topP`, `stopSequences`, `seed` and
`candidateCount`, and `presencePenalty`, `frequencyPenalty` and `responseMimeType`
`application/json` for a JSON `response_format` (with its schema for `json_schema`). Responses
targets get `temperature`, `top_p` and `text.format`; Mistral gets `seed` as `random_seed`, and
`response_format` and the penalties as they are. -/
def ParamsTranslated (S : Forma.System Input Obs) : Prop :=
  (∀ p ∈ anthropics,
    Answers S (Input.chat p (withMs [("temperature", Json.num 37 2)]))
      (requestWith (at1 "temperature" (Json.num 37 2))) ∧
    Answers S (Input.chat p (withMs [("top_p", Json.num 91 2)]))
      (requestWith (at1 "top_p" (Json.num 91 2))) ∧
    Answers S (Input.chat p (withMs [("stop", arr [str "ZQX"])]))
      (requestWith (at1 "stop_sequences" (arr [str "ZQX"])))) ∧
  Answers S (Input.chat pA (withMs [("user", str "u-77")]))
    (requestWith (at2 "metadata" "user_id" (str "u-77"))) ∧
  (∀ p ∈ geminis,
    Answers S (Input.chat p (withMs [("temperature", Json.num 37 2)]))
      (requestWith (at2 "generationConfig" "temperature" (Json.num 37 2))) ∧
    Answers S (Input.chat p (withMs [("top_p", Json.num 91 2)]))
      (requestWith (at2 "generationConfig" "topP" (Json.num 91 2))) ∧
    Answers S (Input.chat p (withMs [("stop", arr [str "ZQX"])]))
      (requestWith (at2 "generationConfig" "stopSequences" (arr [str "ZQX"]))) ∧
    Answers S (Input.chat p (withMs [("seed", num 4242)]))
      (requestWith (at2 "generationConfig" "seed" (num 4242))) ∧
    Answers S (Input.chat p (withMs [("n", num 1)]))
      (requestWith (at2 "generationConfig" "candidateCount" (num 1))) ∧
    Answers S (Input.chat p (withMs [("presence_penalty", Json.num 25 2)]))
      (requestWith (pairIn "presencePenalty" (Json.num 25 2))) ∧
    Answers S (Input.chat p (withMs [("frequency_penalty", Json.num 75 2)]))
      (requestWith (pairIn "frequencyPenalty" (Json.num 75 2))) ∧
    Answers S (Input.chat p (withMs [("response_format", formatJson)]))
      (requestWith (pairIn "responseMimeType" (str "application/json"))) ∧
    Answers S (Input.chat p (withMs [("response_format", formatQ)]))
      (requestWith (fun j => pairIn "responseMimeType" (str "application/json") j &&
        valIn (str "QWZ") j))) ∧
  (∀ p ∈ responsesTargets,
    Answers S (Input.chat p (withMs [("temperature", Json.num 37 2)]))
      (requestWith (at1 "temperature" (Json.num 37 2))) ∧
    Answers S (Input.chat p (withMs [("top_p", Json.num 91 2)]))
      (requestWith (at1 "top_p" (Json.num 91 2))) ∧
    Answers S (Input.chat p (withMs [("response_format", formatJson)]))
      (requestWith (at2 "text" "format" formatJson))) ∧
  Answers S (Input.chat pM (withMs [("seed", num 4242)]))
    (requestWith (at1 "random_seed" (num 4242))) ∧
  Answers S (Input.chat pM (withMs [("response_format", formatJson)]))
    (requestWith (at1 "response_format" formatJson)) ∧
  Answers S (Input.chat pM (withMs [("presence_penalty", Json.num 25 2)]))
    (requestWith (at1 "presence_penalty" (Json.num 25 2))) ∧
  Answers S (Input.chat pM (withMs [("frequency_penalty", Json.num 75 2)]))
    (requestWith (at1 "frequency_penalty" (Json.num 75 2)))

/-- Checked on fixed cases, with one value for each member: a refused member is a 400
`unsupported_feature` with the rule `unsupported_for_target` and the member as `param`. On the 15
target profiles this is checked for an unknown member (`frobnicate`) and for `n` 2. On Anthropic,
Gemini, Responses and Mistral targets it is checked for the members without a documented equivalent
(`anthropicRefuses` and the like), and on Gemini also for `parallel_tool_calls` false. -/
def ParamsRefusedForm (S : Forma.System Input Obs) : Prop :=
  (∀ p ∈ profiles,
    Answers S (Input.chat p (withMs [("frobnicate", num 1)])) (isRefusal "frobnicate")) ∧
  (∀ p ∈ profiles, Answers S (Input.chat p (withMs [("n", num 2)])) (isRefusal "n")) ∧
  (∀ p ∈ anthropics, ∀ x ∈ anthropicRefuses,
    Answers S (Input.chat p (withMs [x])) (isRefusal x.1)) ∧
  (∀ p ∈ geminis, ∀ x ∈ geminiRefuses, Answers S (Input.chat p (withMs [x])) (isRefusal x.1)) ∧
  (∀ p ∈ geminis,
    Answers S (Input.chat p (toolMs [("parallel_tool_calls", Json.bool false)]))
      (isRefusal "parallel_tool_calls")) ∧
  (∀ p ∈ responsesTargets, ∀ x ∈ responsesRefuses,
    Answers S (Input.chat p (withMs [x])) (isRefusal x.1)) ∧
  (∀ x ∈ mistralRefuses, Answers S (Input.chat pM (withMs [x])) (isRefusal x.1))

/-- Checked on fixed cases: the members and values of `nothingMembers`, which ask for nothing (null,
`n` 1, `logprobs` false, a `text` response format, a penalty of 0 and the like), are accepted on the
15 target profiles. -/
def NothingNeverRefused (S : Forma.System Input Obs) : Prop :=
  ∀ p ∈ profiles, ∀ x ∈ nothingMembers, Answers S (Input.chat p (withMs [x])) isRequest

/-- Checked on fixed cases: each malformed value of `malformedMembers` is a 400 `invalid_request`
naming the member, on one OpenAI chat target. -/
def ParamsMalformed (S : Forma.System Input Obs) : Prop :=
  ∀ x ∈ malformedMembers, Answers S (Input.chat p0 (withMs [x])) (isInvalidReq x.1)

/-- Checked on fixed cases, on one OpenAI, one Anthropic and one Gemini target: with 7 and 9 as
`max_tokens` and `max_completion_tokens`, the limit sent is 7, under the key the target uses. -/
def OutputLimitSmaller (S : Forma.System Input Obs) : Prop :=
  Answers S (Input.chat p0 (bareMs [("max_tokens", num 7), ("max_completion_tokens", num 9)]))
    (requestWith (at1 "max_completion_tokens" (num 7))) ∧
  Answers S (Input.chat p0 (bareMs [("max_tokens", num 9), ("max_completion_tokens", num 7)]))
    (requestWith (at1 "max_completion_tokens" (num 7))) ∧
  Answers S (Input.chat p0 (bareMs [("max_completion_tokens", num 9), ("max_tokens", num 7)]))
    (requestWith (at1 "max_completion_tokens" (num 7))) ∧
  Answers S (Input.chat pA (bareMs [("max_tokens", num 7), ("max_completion_tokens", num 9)]))
    (requestWith (at1 "max_tokens" (num 7))) ∧
  Answers S (Input.chat pA (bareMs [("max_completion_tokens", num 9), ("max_tokens", num 7)]))
    (requestWith (at1 "max_tokens" (num 7))) ∧
  Answers S (Input.chat pG (bareMs [("max_tokens", num 9), ("max_completion_tokens", num 7)]))
    (requestWith (at2 "generationConfig" "maxOutputTokens" (num 7)))

/-- Checked on fixed cases: `user` `u-1` with `safety_identifier` `u-2` is a 400 `invalid_request`
naming `user`, on the 15 target profiles. With `u-1` in both, one OpenAI target gets it as
`user`. -/
def EndUserConflict (S : Forma.System Input Obs) : Prop :=
  (∀ p ∈ profiles,
    Answers S (Input.chat p (withMs [("user", str "u-1"), ("safety_identifier", str "u-2")]))
      (isInvalidReq "user")) ∧
  Answers S (Input.chat p0 (withMs [("user", str "u-1"), ("safety_identifier", str "u-1")]))
    (requestWith (at1 "user" (str "u-1")))

/-- Checked on fixed cases: five Responses requests. A `text.format` of type `json_object` or
`json_schema` is read into `response_format`, the schema's name, schema and `strict` kept.
`reasoning.summary` (also null) and `reasoning.generate_summary` are accepted. -/
def ResponsesParams (S : Forma.System Input Obs) : Prop :=
  Answers S (Input.responsesRead (respWith [("text", obj [("format", formatJson)])]))
    (chatRequestWith (at1 "response_format" formatJson)) ∧
  Answers S (Input.responsesRead (respWith [("text", obj [("format", formatRQ)])]))
    (chatRequestWith (fun j =>
      at2 "response_format" "type" (str "json_schema") j &&
      (match get j "response_format" with
       | some rf =>
         decide (get2 rf "json_schema" "name" = some (str "ZRF")) &&
         decide (get2 rf "json_schema" "schema" = some schemaQ) &&
         decide (get2 rf "json_schema" "strict" = some (Json.bool true))
       | none => false))) ∧
  Answers S (Input.responsesRead (respWith [("reasoning", obj [("summary", str "auto")])]))
    isChatRequest ∧
  Answers S (Input.responsesRead (respWith [("reasoning", obj [("generate_summary", str "auto")])]))
    isChatRequest ∧
  Answers S (Input.responsesRead (respWith [("reasoning", obj [("summary", Json.null)])]))
    isChatRequest

/-- Checked on fixed cases: one OpenAI answer. The `logprobs` of its choice are in the choice of the
client reply. -/
def LogprobsPassedBack (S : Forma.System Input Obs) : Prop :=
  Answers S (Input.reply p0 (withMs [("logprobs", Json.bool true)]) stamp0
      (NativeResponse.body chatLP))
    (fun o => match o with
      | Obs.client r =>
        r.status == 200 && decide ((firstChoice r.body).bind (fun c => get c "logprobs") = some lpObj)
      | _ => false)

/-- Checked on fixed cases: one answer each of Anthropic, Gemini, OpenAI chat and Responses, and one
Anthropic stream. The usage a client sees (in a reply, in the turn of `decode`, in the usage chunk
of a stream) has OpenAI's meaning: `prompt_tokens` includes the cache reads and writes,
`completion_tokens` includes the reasoning, and `total_tokens` is their sum. `usage`, whose counts
are charged, keeps the cache counts apart from the input. -/
def UsageOpenAI (S : Forma.System Input Obs) : Prop :=
  Answers S (Input.reply pA (withMs []) stamp0
      (NativeResponse.body (anthC (num 10) (num 20) (num 30) (num 5)))) (usageShows 60 5 30) ∧
  Answers S (Input.reply pG (withMs []) stamp0 (NativeResponse.body gemCT))
    (fun o => usageShows 100 12 40 o && reasoningShows 7 o) ∧
  Answers S (Input.reply p0 (withMs []) stamp0 (NativeResponse.body oaiDetails))
    (fun o => usageShows 100 20 40 o && reasoningShows 7 o) ∧
  Answers S (Input.reply pR (withMs []) stamp0 (NativeResponse.body respDetails))
    (fun o => usageShows 100 20 40 o && reasoningShows 7 o) ∧
  Answers S (Input.decode pA conv0 (anthC (num 10) (num 20) (num 30) (num 5))) (turnUsage 60 5 30) ∧
  Answers S (Input.decode pG conv0 gemCT) (turnUsage 100 12 40) ∧
  (∀ st0 ps0 st1 ps1 st2 ps2 f,
    S (Input.streamStart pA usageReq stamp0 none) (Obs.streamed st0 ps0 none) →
    RunShows S st0 (bytesOf anthStreamC) st1 ps1 →
    S (Input.streamFinish st1 StreamEnd.clean) (Obs.streamed st2 ps2 f) →
    occurs "\"prompt_tokens\":60" (String.join (ps0 ++ ps1 ++ ps2)) = true ∧
    occurs "\"total_tokens\":65" (String.join (ps0 ++ ps1 ++ ps2)) = true ∧
    occurs "\"cached_tokens\":30" (String.join (ps0 ++ ps1 ++ ps2)) = true) ∧
  (∀ o, S (Input.usage c0 "anth/x" (NativeResponse.body (anthC (num 10) (num 20) (num 30) (num 5))))
    o → o = Obs.usage ⟨10, 30, 20, 5, 0⟩ ⟨1, 50000⟩ none)

/-- A translated reply shows the stamp it is given as its `id` and `created`, whatever the stamp is.
Stated for three fixed answers: Anthropic, Gemini and Responses. -/
def ReplyStamp (S : Forma.System Input Obs) : Prop :=
  ∀ s : ReplyMeta,
    Answers S (Input.reply pA (withMs []) s
      (NativeResponse.body (anthC (num 10) (num 20) (num 30) (num 5)))) (stampShown s) ∧
    Answers S (Input.reply pG (withMs []) s (NativeResponse.body gemCT)) (stampShown s) ∧
    Answers S (Input.reply pR (withMs []) s (NativeResponse.body respDetails)) (stampShown s)

/-! ## Laws: every input has an answer, streams, requests, targets, routed requests, cost,
`explain`, tool-call arguments, windows, units, the ledger -/

def nat (n : Nat) : Json := .num (Int.ofNat n) 0

def itemList : Json.Items → List Json
  | .nil => []
  | .cons h t => h :: itemList t

/-- The first member with key `k`. -/
def memberGet (k : String) : Json.Members → Option Json
  | .nil => none
  | .cons k' v t => if k' = k then some v else memberGet k t

/-- How many members of an object have key `k` (top level only). -/
def keyCount (k : String) : Json.Members → Nat
  | .nil => 0
  | .cons k' _ t => (if k' = k then 1 else 0) + keyCount k t

def field (j : Json) (k : String) : Option Json :=
  match j with
  | .obj ms => memberGet k ms
  | _ => none

/-- `field` through an optional value. -/
def get_021 (j : Option Json) (k : String) : Option Json := j.bind (fun x => field x k)

/-- The elements of an optional array (none if it is not an array). -/
def elems (j : Option Json) : List Json :=
  match j with
  | some (.arr is) => itemList is
  | _ => []

/-- Element `i` of an optional array. -/
def nth (j : Option Json) (i : Nat) : Option Json := (elems j)[i]?

mutual
/-- How many members with key `k` occur anywhere in a value. -/
def countKey (k : String) : Json → Nat
  | .arr is => countKeyItems k is
  | .obj ms => countKeyMembers k ms
  | _ => 0
def countKeyItems (k : String) : Json.Items → Nat
  | .nil => 0
  | .cons h t => countKey k h + countKeyItems k t
def countKeyMembers (k : String) : Json.Members → Nat
  | .nil => 0
  | .cons k' v t => (if k' = k then 1 else 0) + countKey k v + countKeyMembers k t
end

def prefixB : List Char → List Char → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => a == b && prefixB as bs

def infixB (p : List Char) : List Char → Bool
  | [] => p.isEmpty
  | c :: cs => prefixB p (c :: cs) || infixB p cs

def has (s t : String) : Bool := infixB s.toList t.toList

mutual
/-- `s` occurs inside some string or key anywhere in a value. -/
def mentions (s : String) : Json → Bool
  | .str t => has s t
  | .arr is => mentionsItems s is
  | .obj ms => mentionsMembers s ms
  | _ => false
def mentionsItems (s : String) : Json.Items → Bool
  | .nil => false
  | .cons h t => mentions s h || mentionsItems s t
def mentionsMembers (s : String) : Json.Members → Bool
  | .nil => false
  | .cons k v t => has s k || mentions s v || mentionsMembers s t
end

def txt (s : String) : Part := ⟨.text s, none, false⟩

def userText (s : String) : Turn := ⟨.user, [txt s]⟩

def conv1 (q : String) : Conversation := ⟨[], [], [userText q]⟩

def isGem : Module → Bool
  | .gemini _ => true
  | _ => false

/-- An Anthropic content block of a response, in its documented key order. -/
inductive ABlock where
  | text (s : String)
  | thinking (thinking : String) (signature : String)
  | redacted (data : String)
  | toolUse (id : String) (name : String) (input : Json.Members)

def ABlock.json : ABlock → Json
  | .text s => obj [("type", str "text"), ("text", str s)]
  | .thinking t g => obj [("type", str "thinking"), ("thinking", str t), ("signature", str g)]
  | .redacted d => obj [("type", str "redacted_thinking"), ("data", str d)]
  | .toolUse i n a => obj [("type", str "tool_use"), ("id", str i), ("name", str n), ("input", .obj a)]

/-- An Anthropic Messages response body with its id and model
(https://platform.claude.com/docs/en/api/messages). -/
def anthMsgIM (id model : String) (content : List Json) (stop : String) (inTok outTok : Nat) : Json :=
  obj [("id", str id), ("type", str "message"), ("role", str "assistant"),
       ("model", str model), ("content", arr content), ("stop_reason", str stop),
       ("stop_sequence", .null),
       ("usage", obj [("input_tokens", nat inTok), ("output_tokens", nat outTok)])]

def anthMsg (model : String) (content : List Json) (stop : String) (inTok outTok : Nat) : Json :=
  anthMsgIM "msg_01" model content stop inTok outTok

def anth_021 : Profile :=
  { module := .anthropic .anthropic, issuer := "anthropic", account := "ws-1",
    model := "claude-opus-4-5", modelFamily := "claude-opus", accountBound := true,
    modelRule := .any,
    efforts := [(.none, "none"), (.low, "low"), (.medium, "medium"), (.high, "high"), (.max, "max")],
    foreignReasoning := .drop, hideProvider := false, contextLimit := 1000000 }

def gem : Profile :=
  { module := .gemini .aiStudio, issuer := "google", account := "proj-1",
    model := "gemini-3-pro", modelFamily := "gemini-3", accountBound := true,
    modelRule := .exact,
    efforts := [(.minimal, "MINIMAL"), (.low, "LOW"), (.medium, "MEDIUM"), (.high, "HIGH")],
    foreignReasoning := .drop, hideProvider := false, contextLimit := 1000000 }

def hi : Conversation := conv1 "Hello"

def usage (i o : Nat) : Usage := ⟨some i, some o, none, none⟩

def aStart : String :=
  "event: message_start\ndata: {\"type\":\"message_start\",\"message\":{\"id\":\"msg_01\",\"type\":\"message\",\"role\":\"assistant\",\"model\":\"claude-opus-4-5\",\"content\":[],\"stop_reason\":null,\"stop_sequence\":null,\"usage\":{\"input_tokens\":12,\"output_tokens\":1}}}\n\n"

def aMsgStop : String := "event: message_stop\ndata: {\"type\":\"message_stop\"}\n\n"

def umsg (s : String) : Json := obj [("role", str "user"), ("content", str s)]

/-- A client request with these messages, an explicit limit and effort. -/
def creq (ms : List Json) : Json :=
  obj [("model", str "client-model"), ("messages", arr ms), ("max_tokens", nat 1000),
       ("reasoning_effort", str "high")]

/-- The same, streamed. -/
def creqStream (ms : List Json) : Json :=
  obj [("model", str "client-model"), ("messages", arr ms), ("max_tokens", nat 1000),
       ("reasoning_effort", str "high"), ("stream", .bool true)]

/-- The settings `creq` means: everything else at its documented default. -/
def stHigh : Settings :=
  { effort := .high, toolChoice := .auto, maxOutputTokens := some 1000, stream := false,
    parallelToolCalls := true, strictTools := false, textOnly := false, temperature := none,
    topP := none, stopSequences := [], endUser := none, streamUsage := false, seed := none,
    n := none, responseFormat := none, logprobs := none, topLogprobs := none,
    presencePenalty := none, frequencyPenalty := none, logitBias := none }

def wToolJson : Json :=
  obj [("type", str "function"),
       ("function", obj [("name", str "get_weather"), ("description", str "Weather"),
                         ("parameters", obj [("type", str "object")])])]

def stamp0_021 : ReplyMeta := ⟨"chatcmpl-gw1", 1700000000⟩

def choice0 (h : HttpReply) : Option Json := nth (field h.body "choices") 0

def message0 (h : HttpReply) : Option Json := get_021 (choice0 h) "message"

/-- A gateway error, for refused cases: any message. -/
def gwErr (c : ErrorClass) (s : Nat) : NeutralError :=
  { cls := c, status := s, message := "error", origin := .gateway "rule", retryable := false,
    retryAfter := none, param := none, size := none }

def rat (n d : Nat) : Ratio := ⟨n, d⟩

def ratN (n : Nat) : Ratio := ⟨n, 1⟩

def opts : List Strategy → Strategy.Options
  | [] => .nil
  | s :: t => .cons s (opts t)

def wts : List (Ratio × Strategy) → Strategy.Weights
  | [] => .nil
  | (w, s) :: t => .cons w s (wts t)

def dep_021 (id : String) : Strategy := .single (.deployment id)

def provA : ProviderCfg :=
  ⟨"a", .anthropic .anthropic, .url "https://api.anthropic.com", "env:ANTHROPIC_KEY", false⟩

def provG : ProviderCfg :=
  ⟨"g", .gemini .aiStudio, .url "https://generativelanguage.googleapis.com", "env:GEMINI_KEY", true⟩

def provO : ProviderCfg :=
  ⟨"o", .responses .openai, .url "https://api.openai.com", "env:OPENAI_KEY", true⟩

def provD : ProviderCfg :=
  ⟨"d", .chat .reasoningContent .always, .url "https://api.deepseek.com", "env:DEEPSEEK_KEY", true⟩

def bigEfforts : List (Effort × String) := [(.low, "low"), (.medium, "medium"), (.high, "high")]

def tier200k : PriceTier := ⟨200000, ratN 6, rat 45 2, none, none, none⟩

def priceBig : Price := ⟨ratN 3, ratN 15, rat 3 10, rat 15 4, none, [tier200k]⟩

def priceSmall : Price := ⟨rat 1 2, ratN 2, rat 1 20, ratN 0, none, []⟩

def modelBig : ModelCfg :=
  ⟨"big", ⟨true, true, true, 200000, 32000, false⟩, bigEfforts, priceBig, none⟩

def modelSmall : ModelCfg := ⟨"small", ⟨true, false, false, 1000, 4000, false⟩, [], priceSmall, none⟩

def depl (model provider name issuer : String) : DeploymentCfg :=
  ⟨model, provider, name, issuer, true, none, none, none, none, none, none, .drop, false⟩

def dX : DeploymentCfg := depl "big" "a" "claude-x" "anthropic"

def dY : DeploymentCfg := depl "big" "a" "claude-y" "anthropic"

def dG : DeploymentCfg := depl "small" "g" "flash" "google"

def dO : DeploymentCfg := depl "big" "o" "gpt-x" "openai"

def dD : DeploymentCfg := depl "small" "d" "ds" "deepseek"

def onRL : List String := ["rate_limited", "overloaded"]

/-- Ordered fallback a/claude-x then g/flash; one retry; stick turn. -/
def rMain : RouteCfg := ⟨"main", .fallback (opts [dep_021 "a/claude-x", dep_021 "g/flash"]), .turn, onRL, 1⟩

def lbTree : Strategy :=
  .loadbalance (wts [(ratN 1, dep_021 "a/claude-x"), (ratN 1, dep_021 "a/claude-y")])

def rLb : RouteCfg := ⟨"lb", lbTree, .chat, ["rate_limited"], 0⟩

def rTurnLb : RouteCfg := ⟨"turnlb", lbTree, .turn, ["rate_limited"], 0⟩

def rReqLb : RouteCfg := ⟨"reqlb", lbTree, .request, ["rate_limited"], 0⟩

def dmTree : Strategy :=
  .decisionModel "clf" (.cons "fast" (dep_021 "g/flash") (.cons "smart" (dep_021 "a/claude-x") .nil))
    (opts [dep_021 "a/claude-y"])

def rDm : RouteCfg := ⟨"dm", dmTree, .request, [], 0⟩

def rGfirst : RouteCfg :=
  ⟨"gfirst", .fallback (opts [dep_021 "g/flash", dep_021 "a/claude-x"]), .request, ["rate_limited"], 0⟩

def rCheap : RouteCfg := ⟨"cheap", .single (.model "small"), .turn, ["rate_limited"], 0⟩

def allRoutes : List String := ["main", "lb", "turnlb", "reqlb", "dm", "gfirst", "cheap"]

def key1 : KeyCfg := ⟨"k1", allRoutes, some ⟨ratN 10, .month⟩, none, none, none, ["team-a"]⟩

def key2 : KeyCfg := ⟨"k2", ["cheap"], none, none, none, none, []⟩

def keyOld : KeyCfg := ⟨"kold", ["main"], none, none, none, some 1000, []⟩

def key3 : KeyCfg := ⟨"k3", ["main"], none, some 5, none, none, []⟩

/-- order and data_collection may be set by a client; nothing else. -/
def ovr : OverridesCfg := ⟨true, false, false, false, false, true⟩

def cfg : Config :=
  ⟨1, [provA, provG, provO, provD], [modelBig, modelSmall], [dX, dY, dG, dO, dD],
   [rMain, rLb, rTurnLb, rReqLb, rDm, rGfirst, rCheap], ⟨2, 60⟩, [key1, key2, keyOld, key3], ovr⟩

def rq (route : String) (ms : List Json) : Json := obj [("model", str route), ("messages", arr ms)]

def now0 : Nat := 1700000000

def rMax : Nat := 4294967295

def q0_021 : RouteQuery :=
  { config := cfg, secret := "s3cret", key := "k1", request := rq "main" [umsg "Hi"], attempts := [],
    health := [], meter := ⟨ratN 0, 0, 0⟩, now := now0, random := 0, classifier := none }

def perr (c : ErrorClass) (status : Nat) (retryable : Bool) : NeutralError :=
  { cls := c, status := status, message := "upstream", origin := .provider ⟨status, some "error", none,
    "upstream"⟩, retryable := retryable, retryAfter := none, param := none, size := none }

def eRL : NeutralError := perr .rateLimited 429 true

def hPaused (id : String) (untilT : Nat) : HealthEntry := ⟨id, some untilT, [], none, 0, 0⟩

def callJ : Json :=
  obj [("id", str "call_1"), ("type", str "function"),
       ("function", obj [("name", str "get_weather"), ("arguments", str "{\"city\":\"Paris\"}")])]

/-- An assistant message carrying the route state `st` in its `"provant"` member. -/
def asstS (s st : String) : Json :=
  obj [("role", str "assistant"), ("content", str s), ("provant", obj [("route", str st)])]

def asstCall (st : String) : Json :=
  obj [("role", str "assistant"), ("content", .null), ("tool_calls", arr [callJ]),
       ("provant", obj [("route", str st)])]

/-- The chat goes on with a new user message: a turn boundary. -/
def contUser (route st : String) : Json := rq route [umsg "Hi", asstS "Hello" st, umsg "More"]

/-- The chat goes on with a tool result: inside a tool loop. -/
def contTool (route st : String) : Json :=
  obj [("model", str route), ("messages", arr [umsg "Weather?", asstCall st, toolMsg]),
       ("tools", arr [wToolJson])]

def anthUsage (inp out cr cw : Nat) : Json :=
  obj [("id", str "msg_01"), ("type", str "message"), ("role", str "assistant"),
       ("model", str "claude-x"), ("content", arr [obj [("type", str "text"), ("text", str "Hi")]]),
       ("stop_reason", str "end_turn"), ("stop_sequence", .null),
       ("usage", obj [("input_tokens", nat inp), ("cache_creation_input_tokens", nat cw),
                      ("cache_read_input_tokens", nat cr), ("output_tokens", nat out)])]

def skipWs : List Char → List Char
  | c :: r => if c = ' ' ∨ c = '\n' ∨ c = '\r' ∨ c = '\t' then skipWs r else c :: r
  | [] => []

def hexVal (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - 48)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 87)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 55)
  else none

def hex4 : List Char → Option (Nat × List Char)
  | a :: b :: c :: d :: r =>
    match hexVal a, hexVal b, hexVal c, hexVal d with
    | some w, some x, some y, some z => some (((w * 16 + x) * 16 + y) * 16 + z, r)
    | _, _, _, _ => none
  | _ => none

def consFst (c : Char) : Option (List Char × List Char) → Option (List Char × List Char)
  | some (s, r) => some (c :: s, r)
  | none => none

/-- The body of a JSON string after its opening quote: its characters and what follows the
closing quote. `\uXXXX` with surrogate pairs is decoded. -/
def pStr : Nat → List Char → Option (List Char × List Char)
  | 0, _ => none
  | _ + 1, [] => none
  | _ + 1, '"' :: r => some ([], r)
  | n + 1, '\\' :: e :: r =>
    if e = 'u' then
      match hex4 r with
      | none => none
      | some (x, r') =>
        if 0xD800 ≤ x ∧ x < 0xDC00 then
          match r' with
          | '\\' :: 'u' :: r'' =>
            match hex4 r'' with
            | some (y, r3) =>
              if 0xDC00 ≤ y ∧ y < 0xE000 then
                consFst (Char.ofNat (0x10000 + (x - 0xD800) * 1024 + (y - 0xDC00))) (pStr n r3)
              else none
            | none => none
          | _ => none
        else consFst (Char.ofNat x) (pStr n r')
    else if e = '"' then consFst '"' (pStr n r)
    else if e = '\\' then consFst '\\' (pStr n r)
    else if e = '/' then consFst '/' (pStr n r)
    else if e = 'b' then consFst (Char.ofNat 8) (pStr n r)
    else if e = 'f' then consFst (Char.ofNat 12) (pStr n r)
    else if e = 'n' then consFst '\n' (pStr n r)
    else if e = 'r' then consFst '\r' (pStr n r)
    else if e = 't' then consFst '\t' (pStr n r)
    else none
  | n + 1, c :: r => consFst c (pStr n r)

def isDigit (c : Char) : Bool := decide ('0' ≤ c) && decide (c ≤ '9')

/-- A run of digits: their value, their count, what follows. -/
def pDigits : List Char → Nat × Nat × List Char
  | c :: r =>
    if isDigit c then
      let (v, k, r') := pDigits r
      (v + (c.toNat - 48) * 10 ^ k, k + 1, r')
    else (0, 0, c :: r)
  | [] => (0, 0, [])

/-- A JSON number as `mantissa * 10 ^ (-exponent)`, its digits kept as written. -/
def pNum (cs : List Char) : Option (Json × List Char) :=
  let (neg, r0) := match cs with
    | '-' :: r => (true, r)
    | r => (false, r)
  let (iv, ik, r1) := pDigits r0
  if ik = 0 then none else
  let (fv, fk, r2) := match r1 with
    | '.' :: r => pDigits r
    | r => (0, 0, r)
  let m : Nat := iv * 10 ^ fk + fv
  let (eneg, ev, ek, r3) := match r2 with
    | 'e' :: '-' :: r => let (v, k, r') := pDigits r; (true, v, k, r')
    | 'E' :: '-' :: r => let (v, k, r') := pDigits r; (true, v, k, r')
    | 'e' :: '+' :: r => let (v, k, r') := pDigits r; (false, v, k, r')
    | 'E' :: '+' :: r => let (v, k, r') := pDigits r; (false, v, k, r')
    | 'e' :: r => let (v, k, r') := pDigits r; (false, v, k, r')
    | 'E' :: r => let (v, k, r') := pDigits r; (false, v, k, r')
    | r => (false, 0, 1, r)
  if ek = 0 then none else
  let (mm, ex) : Nat × Nat :=
    if eneg then (m, fk + ev)
    else if ev ≤ fk then (m, fk - ev) else (m * 10 ^ (ev - fk), 0)
  some (.num (if neg then -(Int.ofNat mm) else Int.ofNat mm) ex, r3)

mutual
/-- One JSON value at the head of the input (fuel: the input's length). -/
def pVal : Nat → List Char → Option (Json × List Char)
  | 0, _ => none
  | n + 1, cs =>
    match skipWs cs with
    | 'n' :: 'u' :: 'l' :: 'l' :: r => some (.null, r)
    | 't' :: 'r' :: 'u' :: 'e' :: r => some (.bool true, r)
    | 'f' :: 'a' :: 'l' :: 's' :: 'e' :: r => some (.bool false, r)
    | '"' :: r =>
      match pStr (r.length + 1) r with
      | some (s, r') => some (.str (String.ofList s), r')
      | none => none
    | '[' :: r =>
      match skipWs r with
      | ']' :: r' => some (.arr .nil, r')
      | _ =>
        match pItems n r with
        | some (is, r') => some (.arr is, r')
        | none => none
    | '{' :: r =>
      match skipWs r with
      | '}' :: r' => some (.obj .nil, r')
      | _ =>
        match pMems n r with
        | some (ms, r') => some (.obj ms, r')
        | none => none
    | c :: r => pNum (c :: r)
    | [] => none
/-- The elements of an array after `[`, through the closing `]`. -/
def pItems : Nat → List Char → Option (Json.Items × List Char)
  | 0, _ => none
  | n + 1, cs =>
    match pVal n cs with
    | none => none
    | some (v, r) =>
      match skipWs r with
      | ',' :: r' =>
        match pItems n r' with
        | some (t, r'') => some (.cons v t, r'')
        | none => none
      | ']' :: r' => some (.cons v .nil, r')
      | _ => none
/-- The members of an object after `{`, through the closing `}`. -/
def pMems : Nat → List Char → Option (Json.Members × List Char)
  | 0, _ => none
  | n + 1, cs =>
    match skipWs cs with
    | '"' :: r =>
      match pStr (r.length + 1) r with
      | none => none
      | some (k, r1) =>
        match skipWs r1 with
        | ':' :: r2 =>
          match pVal n r2 with
          | none => none
          | some (v, r3) =>
            match skipWs r3 with
            | ',' :: r4 =>
              match pMems n r4 with
              | some (t, r5) => some (.cons (String.ofList k) v t, r5)
              | none => none
            | '}' :: r4 => some (.cons (String.ofList k) v .nil, r4)
            | _ => none
        | _ => none
    | _ => none
end

/-- The JSON text `s` is exactly one value. -/
def readJson (s : String) : Option Json :=
  match pVal (s.length + 1) s.toList with
  | some (j, r) => if skipWs r = [] then some j else none
  | none => none

/-- The `data:` lines of SSE text, in order, without `data:` and the spaces after it. -/
def dataLines (s : String) : List String :=
  (s.splitOn "\n").filterMap (fun l =>
    match l.toList with
    | 'd' :: 'a' :: 't' :: 'a' :: ':' :: r =>
      some (String.ofList ((r.dropWhile (fun c => c = ' ')).reverse.dropWhile (fun c => c = '\r')).reverse)
    | _ => none)

/-- Every `data:` payload of the pieces, in order. -/
def payloads (ps : List String) : List String := ps.flatMap dataLines

/-- The JSON payloads (`[DONE]` and anything not JSON left out). -/
def chunks (ps : List String) : List Json := (payloads ps).filterMap readJson

/-- A JSON number. A literal whose written exponent (sign and leading zeros aside) is 50 or more
is `Json.numLit`, its text exactly as written, and 10^exponent is not computed for it; any other
literal is read by `pNum`. -/
def pNumL (cs : List Char) : Option (Json × List Char) :=
  let r0 := match cs with
    | '-' :: r => r
    | r => r
  let (_, ik, r1) := pDigits r0
  if ik = 0 then none else
  let r2 := match r1 with
    | '.' :: r => (pDigits r).2.2
    | r => r
  let (ev, ek, r3) := match r2 with
    | 'e' :: '-' :: r => pDigits r
    | 'E' :: '-' :: r => pDigits r
    | 'e' :: '+' :: r => pDigits r
    | 'E' :: '+' :: r => pDigits r
    | 'e' :: r => pDigits r
    | 'E' :: r => pDigits r
    | r => (0, 1, r)
  if ek ≠ 0 ∧ 50 ≤ ev then
    some (.numLit (String.ofList (cs.take (cs.length - r3.length))), r3)
  else pNum cs

mutual
/-- `pVal` with numbers read by `pNumL`. -/
def pValL : Nat → List Char → Option (Json × List Char)
  | 0, _ => none
  | n + 1, cs =>
    match skipWs cs with
    | 'n' :: 'u' :: 'l' :: 'l' :: r => some (.null, r)
    | 't' :: 'r' :: 'u' :: 'e' :: r => some (.bool true, r)
    | 'f' :: 'a' :: 'l' :: 's' :: 'e' :: r => some (.bool false, r)
    | '"' :: r =>
      match pStr (r.length + 1) r with
      | some (s, r') => some (.str (String.ofList s), r')
      | none => none
    | '[' :: r =>
      match skipWs r with
      | ']' :: r' => some (.arr .nil, r')
      | _ =>
        match pItemsL n r with
        | some (is, r') => some (.arr is, r')
        | none => none
    | '{' :: r =>
      match skipWs r with
      | '}' :: r' => some (.obj .nil, r')
      | _ =>
        match pMemsL n r with
        | some (ms, r') => some (.obj ms, r')
        | none => none
    | c :: r => pNumL (c :: r)
    | [] => none
/-- `pItems` with numbers read by `pNumL`. -/
def pItemsL : Nat → List Char → Option (Json.Items × List Char)
  | 0, _ => none
  | n + 1, cs =>
    match pValL n cs with
    | none => none
    | some (v, r) =>
      match skipWs r with
      | ',' :: r' =>
        match pItemsL n r' with
        | some (t, r'') => some (.cons v t, r'')
        | none => none
      | ']' :: r' => some (.cons v .nil, r')
      | _ => none
/-- `pMems` with numbers read by `pNumL`. -/
def pMemsL : Nat → List Char → Option (Json.Members × List Char)
  | 0, _ => none
  | n + 1, cs =>
    match skipWs cs with
    | '"' :: r =>
      match pStr (r.length + 1) r with
      | none => none
      | some (k, r1) =>
        match skipWs r1 with
        | ':' :: r2 =>
          match pValL n r2 with
          | none => none
          | some (v, r3) =>
            match skipWs r3 with
            | ',' :: r4 =>
              match pMemsL n r4 with
              | some (t, r5) => some (.cons (String.ofList k) v t, r5)
              | none => none
            | '}' :: r4 => some (.cons (String.ofList k) v .nil, r4)
            | _ => none
        | _ => none
    | _ => none
end

/-- The JSON text `s` is exactly one value, its numbers read by `pNumL`: the reader of a client that
keeps a literal with an exponent of 50 or more as its text. -/
def readJsonL (s : String) : Option Json :=
  match pValL (s.length + 1) s.toList with
  | some (j, r) => if skipWs r = [] then some j else none
  | none => none

/-- The JSON payloads as that client reads them. -/
def chunksL (ps : List String) : List Json := (payloads ps).filterMap readJsonL

/-- The last payload is `[DONE]`. -/
def endsDone (ps : List String) : Bool := (payloads ps).getLast? = some "[DONE]"

/-- A client `tool_calls` entry as folded: index, id, name, arguments so far. -/
structure CallAcc where
  index : Nat
  id : Option Json
  name : Option Json
  arguments : String
  deriving DecidableEq

/-- The assistant message a client builds from the deltas, the OpenAI way. -/
structure Acc where
  role : Option Json
  content : String
  reasoningContent : String
  reasoning : String
  calls : List CallAcc
  provant : Option Json
  finish : Option Json
  usage : Option Json
  deriving DecidableEq

def Acc.empty : Acc := ⟨none, "", "", "", [], none, none, none⟩

def strOf : Option Json → String
  | some (.str s) => s
  | _ => ""

def natOf : Option Json → Option Nat
  | some (.num (.ofNat n) 0) => some n
  | _ => none

/-- One `tool_calls` delta: a new index opens a call with its id and name, a known one appends
its arguments fragment. -/
def addCall (cs : List CallAcc) (tc : Json) : List CallAcc :=
  match natOf (field tc "index") with
  | none => cs
  | some i =>
    let frag := strOf (get_021 (field tc "function") "arguments")
    if cs.any (fun c => c.index = i) then
      cs.map (fun c => if c.index = i then { c with arguments := c.arguments ++ frag } else c)
    else cs ++ [⟨i, field tc "id", get_021 (field tc "function") "name", frag⟩]

def someNonNull : Option Json → Option Json
  | some .null => none
  | x => x

/-- Fold one chunk. -/
def foldChunk (a : Acc) (j : Json) : Acc :=
  let ch := nth (field j "choices") 0
  let d := get_021 ch "delta"
  { role := match a.role with
      | some r => some r
      | none => someNonNull (get_021 d "role"),
    content := a.content ++ strOf (get_021 d "content"),
    reasoningContent := a.reasoningContent ++ strOf (get_021 d "reasoning_content"),
    reasoning := a.reasoning ++ strOf (get_021 d "reasoning"),
    calls := (elems (get_021 d "tool_calls")).foldl addCall a.calls,
    provant := match someNonNull (get_021 d "provant") with
      | some s => some s
      | none => a.provant,
    finish := match someNonNull (get_021 ch "finish_reason") with
      | some f => some f
      | none => a.finish,
    usage := match someNonNull (field j "usage") with
      | some u => some u
      | none => a.usage }

/-- What a client accumulates from these pieces. -/
def accOf (ps : List String) : Acc := (chunks ps).foldl foldChunk Acc.empty

/-- What a client that reads JSON with `readJsonL` accumulates from these pieces. -/
def accOfL (ps : List String) : Acc := (chunksL ps).foldl foldChunk Acc.empty

/-- The UTF-8 bytes of a text. -/
def utf8 (s : String) : List UInt8 := s.toUTF8.data.toList

/-- The bytes of a cut, joined. -/
def bytesOf_021 (bs : List ByteArray) : List UInt8 := (bs.map (fun b => b.data.toList)).flatten

/-- Letters and digits only, nonempty: a text no JSON writer escapes and no `<think>` tag
starts. -/
def plain (t : String) : Prop := t ≠ "" ∧ ∀ c ∈ t.toList, c.isAlphanum = true

def aEv (name body : String) : String := "event: " ++ name ++ "\ndata: " ++ body ++ "\n\n"

def aToolAt (i : Nat) (id name : String) : String :=
  aEv "content_block_start" ("{\"type\":\"content_block_start\",\"index\":" ++ toString i ++
    ",\"content_block\":{\"type\":\"tool_use\",\"id\":\"" ++ id ++ "\",\"name\":\"" ++ name ++
    "\",\"input\":{}}}")

def aDelta (i : Nat) (kind key t : String) : String :=
  aEv "content_block_delta" ("{\"type\":\"content_block_delta\",\"index\":" ++ toString i ++
    ",\"delta\":{\"type\":\"" ++ kind ++ "\",\"" ++ key ++ "\":\"" ++ t ++ "\"}}")

def aArgs (i : Nat) (t : String) : String := aDelta i "input_json_delta" "partial_json" t

def aStopAt (i : Nat) : String :=
  aEv "content_block_stop" ("{\"type\":\"content_block_stop\",\"index\":" ++ toString i ++ "}")

def aEnd (stop : String) (out : Nat) : String :=
  aEv "message_delta" ("{\"type\":\"message_delta\",\"delta\":{\"stop_reason\":\"" ++ stop ++
    "\",\"stop_sequence\":null},\"usage\":{\"output_tokens\":" ++ toString out ++ "}}") ++ aMsgStop

/-- A tool call whose arguments arrive in two fragments. -/
def aToolStream : String :=
  aStart ++ aToolAt 0 "toolu_01" "get_weather" ++ aArgs 0 "{\\\"city\\\":" ++
  aArgs 0 " \\\"Paris\\\"}" ++ aStopAt 0 ++ aEnd "tool_use" 7

def gData (parts : String) (tail : String) : String :=
  "data: {\"candidates\":[{\"content\":{\"role\":\"model\",\"parts\":[" ++ parts ++ "]}" ++ tail ++
  ",\"index\":0}]}\n\n"

def rEv (name body : String) : String := "event: " ++ name ++ "\ndata: " ++ body ++ "\n\n"

def rCreated : String :=
  rEv "response.created" "{\"type\":\"response.created\",\"sequence_number\":0,\"response\":{\"id\":\"resp_1\",\"object\":\"response\",\"created_at\":1700000000,\"status\":\"in_progress\",\"model\":\"gpt-x\",\"output\":[]}}"

def rMsgAdded (oi : Nat) : String :=
  rEv "response.output_item.added" ("{\"type\":\"response.output_item.added\",\"sequence_number\":1,\"output_index\":" ++ toString oi ++ ",\"item\":{\"type\":\"message\",\"id\":\"msg_1\",\"status\":\"in_progress\",\"role\":\"assistant\",\"content\":[]}}")

def rPartAdded (oi : Nat) : String :=
  rEv "response.content_part.added" ("{\"type\":\"response.content_part.added\",\"sequence_number\":2,\"item_id\":\"msg_1\",\"output_index\":" ++ toString oi ++ ",\"content_index\":0,\"part\":{\"type\":\"output_text\",\"text\":\"\",\"annotations\":[]}}")

def rTextDelta (oi : Nat) (t : String) : String :=
  rEv "response.output_text.delta" ("{\"type\":\"response.output_text.delta\",\"sequence_number\":3,\"item_id\":\"msg_1\",\"output_index\":" ++ toString oi ++ ",\"content_index\":0,\"delta\":\"" ++ t ++ "\"}")

/-- The text with every JSON whitespace character outside string literals removed (`inStr`: inside
a string; `esc`: the previous character was a backslash inside a string). -/
def dropWsGo : Bool → Bool → List Char → List Char
  | _, _, [] => []
  | false, _, c :: cs =>
    if c = ' ' ∨ c = '\n' ∨ c = '\r' ∨ c = '\t' then dropWsGo false false cs
    else c :: dropWsGo (decide (c = '"')) false cs
  | true, true, c :: cs => c :: dropWsGo true false cs
  | true, false, c :: cs => c :: dropWsGo (decide (c ≠ '"')) (decide (c = '\\')) cs

def dropWs (s : String) : List Char := dropWsGo false false s.toList

/-- `b` re-serialises `a`: both are JSON, the same value, and differ only in whitespace between
tokens. -/
def Reser (a b : String) : Prop :=
  readJson a ≠ none ∧ readJson b = readJson a ∧ dropWs b = dropWs a

/-- Every argument string of `as` re-serialised, one for one. -/
def ReserAll (as ss : List String) : Prop :=
  ss.length = as.length ∧ ∀ (i : Nat) (a b : String), as[i]? = some a → ss[i]? = some b → Reser a b

/-- `Reser` with both texts read by `readJsonL`. -/
def ReserL (a b : String) : Prop :=
  readJsonL a ≠ none ∧ readJsonL b = readJsonL a ∧ dropWs b = dropWs a

/-- Every argument string of `as` re-serialised as `ReserL` says, one for one. -/
def ReserAllL (as ss : List String) : Prop :=
  ss.length = as.length ∧ ∀ (i : Nat) (a b : String), as[i]? = some a → ss[i]? = some b → ReserL a b

/-- The members of an object with the first member `k` changed by `f`. -/
def modMem (k : String) (f : Json → Json) : Json.Members → Json.Members
  | .nil => .nil
  | .cons k' v t => if k' = k then .cons k' (f v) t else .cons k' v (modMem k f t)

def modField (k : String) (f : Json → Json) : Json → Json
  | .obj ms => .obj (modMem k f ms)
  | j => j

/-- The tool calls of an assistant message. -/
def callsOf (msg : Json) : List Json := elems (field msg "tool_calls")

/-- The `function.arguments` strings of an assistant message's tool calls, in order. -/
def argsOf_021 (msg : Json) : List String :=
  (callsOf msg).map (fun c => strOf (get_021 (field c "function") "arguments"))

def setArgsList : List Json → List String → List Json
  | c :: cs, s :: ss => modField "function" (modField "arguments" (fun _ => str s)) c :: setArgsList cs ss
  | cs, [] => cs
  | [], _ => []

/-- The message with its tool calls' arguments replaced by `ss`, one for one. -/
def withArgs (msg : Json) (ss : List String) : Json :=
  modField "tool_calls" (fun tc => arr (setArgsList (elems (some tc)) ss)) msg

def callJson (c : CallAcc) : Json :=
  obj [("id", c.id.getD .null), ("type", str "function"),
       ("function", obj [("name", c.name.getD .null), ("arguments", str c.arguments)])]

/-- The assistant message a client assembles from a folded stream: role, content (null when
empty), tool calls (index order, arguments as streamed) and the `provant` member. -/
def accMsg (a : Acc) : Json :=
  obj ([("role", str "assistant"), ("content", if a.content = "" then .null else str a.content)] ++
       (if a.calls = [] then [] else [("tool_calls", arr (a.calls.map callJson))]) ++
       (match a.provant with
        | some s => [("provant", s)]
        | none => []))

/-- A client request with max_tokens 100 and the weather tool. -/
def creqW (ms : List Json) : Json :=
  obj [("model", str "client-model"), ("messages", arr ms), ("max_tokens", nat 100),
       ("tools", arr [wToolJson])]

def berlinBody : Json :=
  anthMsg "claude-opus-4-5"
    [ABlock.json (.toolUse "toolu_01" "get_weather" (mems [("city", str "Berlin")]))] "tool_use" 12 7

def berlinUnitBody : Json :=
  anthMsg "claude-opus-4-5"
    [ABlock.json (.toolUse "toolu_01" "get_weather" (mems [("city", str "Berlin"), ("unit", str "c")]))]
    "tool_use" 12 9

/-- The id of the message's first tool call. -/
def callId (msg : Json) : Json := (get_021 (nth (field msg "tool_calls") 0) "id").getD (str "")

def toolRes (msg : Json) : Json :=
  obj [("role", str "tool"), ("tool_call_id", callId msg), ("content", str "{\"temp\":14}")]

/-- The next turn: user "x", the assistant message sent back, the tool result. -/
def followUp (msg : Json) : Json := creqW [umsg "x", msg, toolRes msg]

/-- A Gemini chunk with text `t` and the end of the stream (finishReason, usage 3 + 2). -/
def gStopWith (t : String) : String :=
  "data: {\"candidates\":[{\"content\":{\"role\":\"model\",\"parts\":[{\"text\":\"" ++ t ++
  "\"}]},\"finishReason\":\"STOP\",\"index\":0}],\"usageMetadata\":{\"promptTokenCount\":3,\"candidatesTokenCount\":2,\"totalTokenCount\":5}}\n\n"

/-- A long line: 2000 characters of text in one event. -/
def bigA : String := String.ofList (List.replicate 2000 'a')

/-- The same event cut after its first 1000 characters, mid-line. -/
def gBigHead : String := String.ofList ((gStopWith bigA).toList.take 1000)

def gBigTail : String := String.ofList ((gStopWith bigA).toList.drop 1000)

/-- A Gemini chunk with text `t` carrying a thoughtSignature, ending the stream. -/
def gSignedStop (t : String) : String :=
  gData ("{\"text\":\"" ++ t ++ "\",\"thoughtSignature\":\"c2lnWq9\"}") ",\"finishReason\":\"STOP\""

/-- The completed event of a Responses stream whose message text is `t`. -/
def rCompletedT (t : String) : String :=
  rEv "response.completed" ("{\"type\":\"response.completed\",\"sequence_number\":9,\"response\":{\"id\":\"resp_1\",\"object\":\"response\",\"created_at\":1700000000,\"status\":\"completed\",\"model\":\"gpt-x\",\"output\":[{\"type\":\"message\",\"id\":\"msg_1\",\"status\":\"completed\",\"role\":\"assistant\",\"content\":[{\"type\":\"output_text\",\"text\":\"" ++ t ++ "\",\"annotations\":[]}]}],\"usage\":{\"input_tokens\":1000,\"input_tokens_details\":{\"cached_tokens\":200},\"output_tokens\":500,\"output_tokens_details\":{\"reasoning_tokens\":100},\"total_tokens\":1500}}}")

def wName (i : Nat) : String := "w" ++ toString i

def wId (i : Nat) : String := "a/" ++ wName i

def wDepsGo : Nat → List (Ratio × Nat) → List DeploymentCfg
  | _, [] => []
  | i, _ :: t => depl "big" "a" (wName i) "anthropic" :: wDepsGo (i + 1) t

def wOptsGo : Nat → List (Ratio × Nat) → Strategy.Weights
  | _, [] => .nil
  | i, (w, _) :: t => .cons w (dep_021 (wId i)) (wOptsGo (i + 1) t)

def wHealthGo : Nat → List (Ratio × Nat) → List HealthEntry
  | _, [] => []
  | i, (_, k) :: t => (if k = 1 then [hPaused (wId i) (now0 + 30)] else []) ++ wHealthGo (i + 1) t

def wTriedGo : Nat → List (Ratio × Nat) → List Attempt
  | _, [] => []
  | i, (_, k) :: t => (if k = 2 then [⟨wId i, eRL⟩] else []) ++ wTriedGo (i + 1) t

def cfgW (ws : List (Ratio × Nat)) : Config :=
  ⟨1, [provA], [modelBig], wDepsGo 0 ws,
   [⟨"w", .loadbalance (wOptsGo 0 ws), .request, ["rate_limited"], 0⟩], ⟨2, 60⟩,
   [⟨"k1", ["w"], none, none, none, none, []⟩], ovr⟩

def qW (ws : List (Ratio × Nat)) (r : Nat) : RouteQuery :=
  { q0_021 with config := cfgW ws, request := rq "w" [umsg "Hi"], random := r,
                health := wHealthGo 0 ws, attempts := wTriedGo 0 ws }

/-- The sum of the weights of the open targets. -/
def wSum : List (Ratio × Nat) → Ratio
  | [] => ⟨0, 1⟩
  | (w, k) :: t =>
    let s := wSum t
    if k = 0 then ⟨w.num * s.den + s.num * w.den, w.den * s.den⟩ else s

def two32 : Nat := 4294967296

def w111 : List (Ratio × Nat) := [(ratN 1, 0), (ratN 1, 0), (ratN 1, 0)]

/-- Every input has an answer. -/
def Total (S : Forma.System Spec.Input Spec.Obs) : Prop := ∀ i, ∃ o, S i o

def retryableClass : ErrorClass → Bool
  | .rateLimited | .overloaded | .serverError | .timeout | .streamInterrupted => true
  | _ => false

/-- On every module, `decodeStream` of a text stream does not depend on how the text is cut into
chunks. This is about a stream read whole; `SessionReadsBack` is about sessions. -/
def StreamChunking (S : Forma.System Spec.Input Spec.Obs) : Prop :=
  ∀ p c ch o, S (.decodeStream p c (.text ch)) o ↔ S (.decodeStream p c (.text [String.join ch])) o

/-- A request that `encode` writes for a Responses provider has `store` false and no
`previous_response_id`, and on OpenAI and Azure it asks for the encrypted reasoning. One for Gemini
Interactions has `store` false and no `previous_interaction_id`. -/
def Stateless (S : Forma.System Spec.Input Spec.Obs) : Prop :=
  (∀ p h c st r, p.module = .responses h → S (.encode p c st) (.request r) →
    field r.body "store" = some (.bool false) ∧ field r.body "previous_response_id" = none ∧
    (h ≠ .xai → str "reasoning.encrypted_content" ∈ elems (field r.body "include"))) ∧
  (∀ p c st r, p.module = .geminiInteractions → S (.encode p c st) (.request r) →
    field r.body "store" = some (.bool false) ∧ field r.body "previous_interaction_id" = none)

def findDep (c : Config) (id : String) : Option DeploymentCfg :=
  c.deployments.find? (fun d => depId d == id)

def findModel (c : Config) (n : String) : Option ModelCfg := c.models.find? (fun m => m.name == n)

def findProv (c : Config) (n : String) : Option ProviderCfg := c.providers.find? (fun p => p.name == n)

def findKey (c : Config) (n : String) : Option KeyCfg := c.keys.find? (fun k => k.name == n)

def findRoute (c : Config) (n : String) : Option RouteCfg := c.routes.find? (fun r => r.name == n)

def modelOfDep (c : Config) (id : String) : Option ModelCfg :=
  (findDep c id).bind (fun d => findModel c d.model)

/-- The deployments the leaves of a tree name (a model leaf: all deployments of that model),
through `ref` up to `fuel` levels. -/
def modelDeps (c : Config) (n : String) : List String :=
  (c.deployments.filter (fun d => d.model == n)).map depId

def leafDeps (c : Config) : Leaf → List String
  | .deployment id => [id]
  | .model n => modelDeps c n

mutual
def treeDeps (c : Config) : Nat → Strategy → List String
  | _, .leaf l => leafDeps c l
  | 0, .ref _ => []
  | f + 1, .ref rn => match findRoute c rn with
    | some r => treeDeps c f r.strategy
    | none => []
  | f, .guard _ s => treeDeps c f s
  | f, .first os => optsDeps c f os
  | f, .weighted ws => wtsDeps c f ws
  | _, .single l => leafDeps c l
  | f, .fallback os => optsDeps c f os
  | f, .loadbalance ws => wtsDeps c f ws
  | f, .conditional bs os => brDeps c f bs ++ optsDeps c f os
  | f, .decisionModel _ cs os => chDeps c f cs ++ optsDeps c f os
def optsDeps (c : Config) : Nat → Strategy.Options → List String
  | _, .nil => []
  | f, .cons s t => treeDeps c f s ++ optsDeps c f t
def wtsDeps (c : Config) : Nat → Strategy.Weights → List String
  | _, .nil => []
  | f, .cons _ s t => treeDeps c f s ++ wtsDeps c f t
def brDeps (c : Config) : Nat → Strategy.Branches → List String
  | _, .nil => []
  | f, .cons _ s t => treeDeps c f s ++ brDeps c f t
def chDeps (c : Config) : Nat → Strategy.Choices → List String
  | _, .nil => []
  | f, .cons _ s t => treeDeps c f s ++ chDeps c f t
end

/-- Every deployment the route named `rn` can reach. -/
def routeDeps (c : Config) (rn : String) : List String :=
  match findRoute c rn with
  | some r => treeDeps c (c.routes.length + 1) r.strategy
  | none => []

/-- The route a client request names: its `"model"`. -/
def routeName (req : Json) : Option String :=
  match field req "model" with
  | some (.str s) => some s
  | _ => none

def msgsOf (req : Json) : List Json := elems (field req "messages")

/-- Image parts in the messages' content arrays. -/
def imageCount (req : Json) : Nat :=
  ((msgsOf req).flatMap (fun m => elems (field m "content"))).countP
    (fun it => field it "type" == some (str "image_url"))

/-- A nonempty `tools` array, or a tool message. -/
def needsTools (req : Json) : Bool :=
  (match field req "tools" with
   | some (.arr (.cons _ _)) => true
   | _ => false) ||
  (msgsOf req).any (fun m => field m "role" == some (str "tool"))

def needsReasoning (req : Json) : Bool :=
  match field req "reasoning_effort" with
  | some (.str s) => s != "none"
  | _ => false

/-- Message contents given as one string. -/
def stringContents (req : Json) : List String :=
  (msgsOf req).filterMap (fun m => match field m "content" with
    | some (.str s) => some s
    | _ => none)

def strItems (l : List Json) : List String :=
  l.filterMap (fun j => match j with
    | .str s => some s
    | _ => none)

/-- The client's `provider.order`, when it is given. -/
def orderOverride (req : Json) : Option (List String) :=
  match get_021 (field req "provider") "order" with
  | some (.arr is) => some (strItems (itemList is))
  | _ => none

def denyCollection (req : Json) : Bool :=
  get_021 (field req "provider") "data_collection" == some (str "deny")

/-- `a = b` as numbers. -/
def req (a b : Ratio) : Prop := a.num * b.den = b.num * a.den

def radd (a b : Ratio) : Ratio := ⟨a.num * b.den + b.num * a.den, a.den * b.den⟩

def rscale (n : Nat) (a : Ratio) : Ratio := ⟨n * a.num, a.den⟩

/-- The profile a target is sent with. Its `maxOutput` is the model's configured max output, the
output limit of a target that requires one. -/
def profileOf (p : ProviderCfg) (d : DeploymentCfg) (m : ModelCfg) : Profile :=
  { module := p.module, issuer := d.issuer, account := (d.accountScope.map ("scope:" ++ ·)).getD p.name,
    model := d.name,
    modelFamily := m.name, accountBound := d.accountBound || d.accountScope.isSome,
    modelRule := d.modelRule.getD (if d.accountScope.isSome then .exact else .sameFamily),
    efforts := m.efforts, foreignReasoning := d.foreignReasoning, hideProvider := false,
    contextLimit := 33554432, maxOutput := some m.capabilities.maxOutput,
    requestTail := d.requestTail && d.accountScope.isNone }

/-- Failures of a health row inside the cooldown, not in the future. -/
def recentFails (h : HealthEntry) (now cooldown : Nat) : Nat :=
  (h.failures.filter (fun f => decide (f ≤ now ∧ now - f < cooldown))).length

def healthRow (q : RouteQuery) (id : String) : Option HealthEntry :=
  q.health.find? (fun h => h.deployment == id)

/-- The highest tier whose threshold is below the request's input. -/
def tierGo (total : Nat) : List PriceTier → Nat → Option Nat → Option Nat
  | [], _, acc => acc
  | t :: ts, i, acc => tierGo total ts (i + 1) (if t.aboveInputTokens < total then some i else acc)

def tierOf (ts : List PriceTier) (total : Nat) : Option Nat := tierGo total ts 0 none

/-- in, out, cache_read, cache_write, reasoning prices of the tier (none: base). -/
def ratesOf (p : Price) (tier : Option Nat) : Ratio × Ratio × Ratio × Ratio × Ratio :=
  let base := (p.input, p.output, p.cacheRead, p.cacheWrite, p.reasoning.getD p.output)
  match tier with
  | none => base
  | some i =>
    match p.tiers[i]? with
    | some t => (t.input, t.output, t.cacheRead.getD p.cacheRead, t.cacheWrite.getD p.cacheWrite,
                 t.reasoning.getD (p.reasoning.getD t.output))
    | none => base

/-- Σ count × price / 1e6, not reduced. -/
def costOf (p : Price) (u : UsageRecord) (tier : Option Nat) : Ratio :=
  match ratesOf p tier with
  | (pi, po, pr, pw, ps) =>
    let s := radd (rscale u.input pi) (radd (rscale u.cacheRead pr) (radd (rscale u.cacheWrite pw)
               (radd (rscale u.output po) (rscale u.reasoning ps))))
    ⟨s.num, s.den * 1000000⟩

/-- A members list with one member added at the end. -/
def appendMem : Json.Members → String → Json → Json.Members
  | .nil, k, v => .cons k v .nil
  | .cons k' v' t, k, v => .cons k' v' (appendMem t k v)

def attemptsFrom (errs : Nat → NeutralError) : Nat → List String → List Attempt
  | _, [] => []
  | i, d :: ds => ⟨d, errs i⟩ :: attemptsFrom errs (i + 1) ds

/-- `ds` is a run of the host's loop: decision `k`, given the attempts at `ds[0..k)` failed with
`errs 0 .. errs (k-1)`, tries `ds[k]`. -/
def Chain (S : Forma.System Spec.Input Spec.Obs) (q : RouteQuery) (errs : Nat → NeutralError) (ds : List String) : Prop :=
  ∀ k, k < ds.length → ∃ d t,
    S (.route { q with attempts := attemptsFrom errs 0 (ds.take k) }) (.routed d) ∧
    targetOf d = some t ∧ ds[k]? = some t.deployment

/-- The deployments a path tries: each failed one, then the one it is sent to. -/
def triedOf (p : Path) : List String :=
  p.steps.filterMap (fun s => match s with
    | .failed d _ => some d
    | _ => none) ++
  (match p.finish with
   | .sent d => [d]
   | _ => [])

/-- A target is a deployment of the config that the key and the route allow and the client's
overrides permit. Its model has the capabilities the request needs (vision, tools, reasoning). It is
sent with the profile, endpoint, key reference and timeouts of its config. Its context window holds
each text content alone (at four bytes per token) and the images alone (at 1600 tokens each); the
law says nothing about their sum. -/
def TargetAllowed (S : Forma.System Spec.Input Spec.Obs) : Prop :=
  ∀ q d t, S (.route q) (.routed d) → targetOf d = some t →
    ∃ rn k dp m p, routeName q.request = some rn ∧ findKey q.config q.key = some k ∧
      rn ∈ k.routes ∧ t.deployment ∈ routeDeps q.config rn ∧
      findDep q.config t.deployment = some dp ∧
      findModel q.config dp.model = some m ∧ findProv q.config dp.provider = some p ∧
      t.provider = dp.provider ∧ t.profile = profileOf p dp m ∧ t.endpoint = p.endpoint ∧
      t.keyRef = p.key ∧ t.timeout = dp.timeout ∧ t.ttftTimeout = dp.ttftTimeout ∧
      (0 < imageCount q.request → m.capabilities.vision = true) ∧
      (needsTools q.request = true → m.capabilities.tools = true) ∧
      (needsReasoning q.request = true → m.capabilities.reasoning = true) ∧
      1600 * imageCount q.request ≤ m.capabilities.context ∧
      (∀ s ∈ stringContents q.request, s.utf8ByteSize ≤ 4 * m.capabilities.context) ∧
      (∀ l, orderOverride q.request = some l → l ≠ [] → t.deployment ∈ l ∨ t.provider ∈ l) ∧
      (denyCollection q.request = true → p.dataCollection = false)

/-- `chatRouted` answers what `chat` answers for the request without its `provider` member. Stated
for requests that have no `route` member anywhere and no `provider` member but one added last. The
route state a message carries changes nothing: stated for every state in two fixed conversations. -/
def ChatRoutedIsChat (S : Forma.System Spec.Input Spec.Obs) : Prop :=
  (∀ p ms pv o, keyCount "provider" ms = 0 → countKey "route" (.obj ms) = 0 →
    (S (.chatRouted p (.obj ms)) o ↔ S (.chat p (.obj ms)) o) ∧
    (S (.chatRouted p (.obj (appendMem ms "provider" pv))) o ↔ S (.chat p (.obj ms)) o)) ∧
  (∀ p st st' o, S (.chatRouted p (contUser "lb" st)) o ↔ S (.chatRouted p (contUser "lb" st')) o) ∧
  (∀ p st st' o, S (.chatRouted p (contTool "lb" st)) o ↔ S (.chatRouted p (contTool "lb" st')) o)

/-- `replyRouted` is `reply` with the route state put in: the same status, the state in a successful
reply, and a stream that differs at most in its last piece. Stated for requests without a `provider`
member, and without a `route` member anywhere. -/
def ReplyRoutedIsReply (S : Forma.System Spec.Input Spec.Obs) : Prop :=
  ∀ p ms m resp st o', keyCount "provider" ms = 0 → countKey "route" (.obj ms) = 0 →
    S (.replyRouted p (.obj ms) m resp st) o' →
    ∃ o, S (.reply p (.obj ms) m resp) o ∧
      ((∃ h h', o = .client h ∧ o' = .client h' ∧ h'.status = h.status ∧
         (h.status = 200 → mentions st h'.body = true)) ∨
       (∃ ps ps', o = .clientStream ps ∧ o' = .clientStream ps' ∧ ps'.length = ps.length ∧
         ps'.dropLast = ps.dropLast))

/-- The cost of a `usage` record is the sum of its counts times the model's prices, exact and in
lowest terms. The prices are those of the tier that applies (`tierOf`), chosen by input + cache
reads + cache writes. The amount is not stated when that tier has no reasoning price of its own and
the answer has reasoning tokens. -/
def UsageCost (S : Forma.System Spec.Input Spec.Obs) : Prop :=
  ∀ c d r u x tier, S (.usage c d r) (.usage u x tier) →
    ∃ m, modelOfDep c d = some m ∧
      tier = tierOf m.price.tiers (u.input + u.cacheRead + u.cacheWrite) ∧
      Nat.gcd x.num x.den = 1 ∧ 0 < x.den ∧
      ((tier = none ∨ u.reasoning = 0 ∨
        ∃ i pt, tier = some i ∧ m.price.tiers[i]? = some pt ∧ pt.reasoning ≠ none) →
        req x (costOf m.price u tier))

/-- The deployments a request has tried, followed by the one the router sends it to next, begin a
path that `explain` lists for the route; those of an exhausted request are a whole path. Stated for
deployments the router itself chose, one after the other (`Chain`), for requests without a
`provider` member, and for errors whose retry flag follows their class. -/
def ExplainComplete (S : Forma.System Spec.Input Spec.Obs) : Prop :=
  ∀ c rn ps paths checks q errs ds d,
    S (.explain c rn ps) (.explained paths checks) → q.config = c →
    routeName q.request = some rn → field q.request "provider" = none →
    (∀ i, (errs i).retryable = retryableClass (errs i).cls) →
    Chain S q errs ds →
    S (.route { q with attempts := attemptsFrom errs 0 ds }) (.routed d) →
    (∀ t, targetOf d = some t →
      ∃ p ∈ paths, List.IsPrefix (ds ++ [t.deployment]) (triedOf p)) ∧
    (∀ n e h, d = .fail (.exhausted n e) h →
      ∃ p ∈ paths, triedOf p = ds ∧ ∃ cl, p.finish = .exhausted cl)

/-- Feeding the cut `bs` from state `st`, one step per run of bytes, ends in `st'` and shows
`out` (all pieces, in order); `fbs` is each step's fallback. -/
def Feeds (S : Forma.System Spec.Input Spec.Obs) : StreamState → List ByteArray → StreamState → List String → List (Option NeutralError) → Prop
  | st, [], st', out, fbs => st' = st ∧ out = [] ∧ fbs = []
  | st, b :: bs, st', out, fbs =>
    ∃ s1 p1 f1 out' fbs', S (.streamFeed st b) (.streamed s1 p1 f1) ∧ Feeds S s1 bs st' out' fbs' ∧
      out = p1 ++ out' ∧ fbs = f1 :: fbs'

/-- A stream of `p` for request `r` began in `s0` (nothing shown, no fallback). -/
def Begun (S : Forma.System Spec.Input Spec.Obs) (p : Profile) (r : Json) (m : ReplyMeta) (rt : Option String) (s0 : StreamState) : Prop :=
  S (.streamStart p r m rt) (.streamed s0 [] none)

/-- Two client requests get the same answer from `chat`. -/
def SameChat (S : Forma.System Spec.Input Spec.Obs) (p : Profile) (r r' : Json) : Prop := ∀ o, S (.chat p r) o ↔ S (.chat p r') o

/-- The assistant message of a non-stream reply, its tool-call arguments written again as the same
JSON value with any whitespace, gives the same provider request when the client sends it back as the
decoded turn gives. Stated for the reply to the request `Hello`, sent back before the message
`Go on.`, and for a turn with a part (an empty answer has no arguments). -/
def ArgsReadback (S : Forma.System Spec.Input Spec.Obs) : Prop :=
  ∀ p m resp h msg t sr us ss r,
    S (.reply p (creq [umsg "Hello"]) m (.body resp)) (.client h) →
    message0 h = some msg →
    S (.decode p hi resp) (.turn t sr us) →
    t.parts ≠ [] →
    ReserAll (argsOf_021 msg) ss →
    (S (.chat p (creq [umsg "Hello", withArgs msg ss, umsg "Go on."])) (.request r) ↔
     S (.encode p ⟨[], [], [userText "Hello", t, userText "Go on."]⟩ stHigh) (.request r))

/-- `ArgsReadback` for a stream: the message a client assembles from the deltas of a whole stream,
its arguments as the provider wrote them or written again with any whitespace, gives the provider
request that the decoded turn gives. The client keeps a number literal whose exponent is 50 or
more as its text (`readJsonL`). Stated for the same conversation, and for a turn that some
non-stream answer decodes to as well. -/
def ArgsReadbackStream (S : Forma.System Spec.Input Spec.Obs) : Prop :=
  ∀ p m s0 bs st out fbs w b t sr us st' fin fb ss r,
    Begun S p (creqStream [umsg "Hello"]) m none s0 → Feeds S s0 bs st out fbs → bytesOf_021 bs = utf8 w →
    S (.decodeStream p hi (.text [w])) (.turn t sr us) →
    S (.decode p hi b) (.turn t sr us) →
    S (.streamFinish st .clean) (.streamed st' fin fb) →
    ReserAllL (argsOf_021 (accMsg (accOfL (out ++ fin)))) ss →
    (S (.chat p (creq [umsg "Hello", withArgs (accMsg (accOfL (out ++ fin))) ss, umsg "Go on."]))
        (.request r) ↔
     S (.encode p ⟨[], [], [userText "Hello", t, userText "Go on."]⟩ stHigh) (.request r))

/-- Checked on fixed cases: two Anthropic answers and one Anthropic stream, each with one tool call,
sent back with the tool result. Compact, spaced and reformatted arguments, and members in another
order, are accepted and give the same request. When the message carries `provant`, other values,
unparsable text and an extra member are refused with a 400. -/
def ArgsExamples (S : Forma.System Spec.Input Spec.Obs) : Prop :=
  (∀ h msg, S (.reply anth_021 (creqW [umsg "x"]) stamp0_021 (.body berlinBody)) (.client h) →
    message0 h = some msg →
    (∃ r, S (.chat anth_021 (followUp msg)) (.request r)) ∧
    SameChat S anth_021 (followUp (withArgs msg ["{\"city\": \"Berlin\"}"])) (followUp msg) ∧
    SameChat S anth_021 (followUp (withArgs msg ["{\"city\":\"Berlin\"}"])) (followUp msg) ∧
    SameChat S anth_021 (followUp (withArgs msg [" {\n  \"city\" :\t\"Berlin\"\r\n}\n"])) (followUp msg) ∧
    (get_021 (some msg) "provant" ≠ none →
      (∀ o, S (.chat anth_021 (followUp (withArgs msg ["{\"city\":\"Paris\"}"]))) o →
        ∃ h', o = .client h' ∧ h'.status = 400) ∧
      (∀ o, S (.chat anth_021 (followUp (withArgs msg ["{\"city\": \"Berlin\""]))) o →
        ∃ h', o = .client h' ∧ h'.status = 400) ∧
      (∀ o, S (.chat anth_021 (followUp (withArgs msg ["{\"city\":\"Berlin\",\"unit\":\"c\"}"]))) o →
        ∃ h', o = .client h' ∧ h'.status = 400) ∧
      (∀ o, S (.chat anth_021 (followUp (withArgs msg ["{\"city\":\"Berlin \"}"]))) o →
        ∃ h', o = .client h' ∧ h'.status = 400))) ∧
  (∀ h msg, S (.reply anth_021 (creqW [umsg "x"]) stamp0_021 (.body berlinUnitBody)) (.client h) →
    message0 h = some msg →
    (∃ r, S (.chat anth_021 (followUp msg)) (.request r)) ∧
    SameChat S anth_021 (followUp (withArgs msg ["{\"unit\": \"c\", \"city\": \"Berlin\"}"])) (followUp msg) ∧
    SameChat S anth_021 (followUp (withArgs msg ["{\"unit\":\"c\",\"city\":\"Berlin\"}"])) (followUp msg)) ∧
  (∀ m s0 bs st out fbs st' fin fb, Begun S anth_021 (creqStream [umsg "Hello"]) m none s0 →
    Feeds S s0 bs st out fbs → bytesOf_021 bs = utf8 aToolStream →
    S (.streamFinish st .clean) (.streamed st' fin fb) →
    (∃ r, S (.chat anth_021 (followUp (accMsg (accOf (out ++ fin))))) (.request r)) ∧
    SameChat S anth_021 (followUp (withArgs (accMsg (accOf (out ++ fin))) ["{\"city\":\"Paris\"}"]))
      (followUp (accMsg (accOf (out ++ fin)))) ∧
    SameChat S anth_021 (followUp (withArgs (accMsg (accOf (out ++ fin))) ["{\"city\": \"Paris\"}"]))
      (followUp (accMsg (accOf (out ++ fin)))))

/-- A long event fed in any cut gives its whole text once, the finish reason and `[DONE]`, without
fallback. Stated for any text of ASCII letters and digits in two shapes: a Gemini chunk with a
`thoughtSignature`, which goes into `provant`, and a Responses stream whose `response.completed`
repeats the whole text. -/
def StreamLongEvents (S : Forma.System Spec.Input Spec.Obs) : Prop :=
  (∀ p r m rt s0 bs st out fbs t st' fin fb, isGem p.module = true → plain t → Begun S p r m rt s0 →
    Feeds S s0 bs st out fbs → bytesOf_021 bs = utf8 (gSignedStop t) →
    S (.streamFinish st .clean) (.streamed st' fin fb) →
    (accOf (out ++ fin)).content = t ∧ (accOf (out ++ fin)).finish = some (str "stop") ∧
    (accOf (out ++ fin)).provant ≠ none ∧ endsDone (out ++ fin) = true ∧ fb = none) ∧
  (∀ p r m rt s0 bs st out fbs t h st' fin fb, p.module = .responses h → plain t →
    Begun S p r m rt s0 → Feeds S s0 bs st out fbs →
    bytesOf_021 bs = utf8 (rCreated ++ rMsgAdded 0 ++ rPartAdded 0 ++ rTextDelta 0 t ++ rCompletedT t) →
    S (.streamFinish st .clean) (.streamed st' fin fb) →
    (accOf (out ++ fin)).content = t ∧ (accOf (out ++ fin)).finish = some (str "stop") ∧
    endsDone (out ++ fin) = true ∧ fb = none)

/-- The route sends query `q` to deployment `id` (as `send`, or as `next` after a failed one). -/
def Picks (S : Forma.System Spec.Input Spec.Obs) (q : RouteQuery) (id : String) : Prop :=
  ∀ o, S (.route q) o → ∃ t st, (o = .routed (.send t st) ∨ ∃ l, o = .routed (.next l t st)) ∧
    t.deployment = id

/-- A route with one weighted choice, any list of positive weights, each target open, paused or
already tried, and at least one open. Every random number below 2^32 picks an open target. Open
target `i` is picked by `w_i / Σ w * 2^32` of these numbers, `Σ w` over the open targets, up to at
most `n`, the number of targets. -/
def WeightedFair (S : Forma.System Spec.Input Spec.Obs) : Prop :=
  ∀ ws : List (Ratio × Nat), (∀ x ∈ ws, 0 < x.1.num ∧ 0 < x.1.den ∧ x.2 ≤ 2) → (∃ x ∈ ws, x.2 = 0) →
    ∃ f : Nat → Nat,
      (∀ r, r < two32 → (ws[f r]?).map Prod.snd = some 0 ∧ Picks S (qW ws r) (wId (f r))) ∧
      ∀ i w, ws[i]? = some (w, 0) →
        (List.range two32).countP (fun r => f r = i) * (w.den * (wSum ws).num) ≤
          w.num * (wSum ws).den * two32 + ws.length * (w.den * (wSum ws).num) ∧
        w.num * (wSum ws).den * two32 ≤
          (List.range two32).countP (fun r => f r = i) * (w.den * (wSum ws).num) +
            ws.length * (w.den * (wSum ws).num)

/-- The random number `r` gives u = (r mod 2^32) / 2^32, which falls into the cumulative weight
intervals of the open targets, in order. Weights 1,1,1: randoms 0..11 pick w0, the thirds split at
2^32/3 and 2·2^32/3; w0 paused or already tried: the rest split at 2^31; weights 1,2 and 1/3,2/3
split at 2^32/3. -/
def WeightedExamples_021 (S : Forma.System Spec.Input Spec.Obs) : Prop :=
  (∀ r, r < 12 → Picks S (qW w111 r) (wId 0)) ∧
  Picks S (qW w111 1431655760) (wId 0) ∧ Picks S (qW w111 1431655770) (wId 1) ∧
  Picks S (qW w111 2147483648) (wId 1) ∧
  Picks S (qW w111 2863311525) (wId 1) ∧ Picks S (qW w111 2863311540) (wId 2) ∧
  Picks S (qW w111 rMax) (wId 2) ∧ Picks S (qW w111 (two32 + 5)) (wId 0) ∧
  -- w0 paused: w1 and w2 share u by halves
  Picks S (qW [(ratN 1, 1), (ratN 1, 0), (ratN 1, 0)] 0) (wId 1) ∧
  Picks S (qW [(ratN 1, 1), (ratN 1, 0), (ratN 1, 0)] 2147483640) (wId 1) ∧
  Picks S (qW [(ratN 1, 1), (ratN 1, 0), (ratN 1, 0)] 2147483656) (wId 2) ∧
  Picks S (qW [(ratN 1, 1), (ratN 1, 0), (ratN 1, 0)] 2576980377) (wId 2) ∧
  -- w1 paused: w0 and w2
  Picks S (qW [(ratN 1, 0), (ratN 1, 1), (ratN 1, 0)] 2147483640) (wId 0) ∧
  Picks S (qW [(ratN 1, 0), (ratN 1, 1), (ratN 1, 0)] 2147483656) (wId 2) ∧
  -- w0 already tried with a rate limit: the next is chosen among w1, w2 by halves
  Picks S (qW [(ratN 1, 2), (ratN 1, 0), (ratN 1, 0)] 0) (wId 1) ∧
  Picks S (qW [(ratN 1, 2), (ratN 1, 0), (ratN 1, 0)] 2576980377) (wId 2) ∧
  -- unequal and fractional weights
  Picks S (qW [(ratN 1, 0), (ratN 2, 0)] 1431655760) (wId 0) ∧
  Picks S (qW [(ratN 1, 0), (ratN 2, 0)] 1431655770) (wId 1) ∧
  Picks S (qW [(ratN 1, 0), (ratN 2, 0)] rMax) (wId 1) ∧
  Picks S (qW [(rat 1 3, 0), (rat 2 3, 0)] 1431655760) (wId 0) ∧
  Picks S (qW [(rat 1 3, 0), (rat 2 3, 0)] 1431655770) (wId 1) ∧
  -- one target takes every random
  Picks S (qW [(rat 7 2, 0)] 0) (wId 0) ∧ Picks S (qW [(rat 7 2, 0)] rMax) (wId 0)

/-- Checked on fixed cases: eight wrong answers are refused. Four are for a long Gemini line: its
text doubled, one character short, only the part before a cut, and a gateway error. Four are for
configs with weighted routes: the config refused for a non-positive weight, or a deployment it has
called unknown. -/
def WrongAnswersRefused (S : Forma.System Spec.Input Spec.Obs) : Prop :=
  ∀ x ∈ ([
    (.decodeStream gem hi (.text [gStopWith bigA]),
      .turn ⟨.assistant, [txt (bigA ++ bigA)]⟩ .endTurn (usage 3 2)),
    (.decodeStream gem hi (.text [gStopWith bigA]),
      .turn ⟨.assistant, [txt (String.ofList (List.replicate 1999 'a'))]⟩ .endTurn (usage 3 2)),
    (.decodeStream gem hi (.text [gBigHead, gBigTail]),
      .turn ⟨.assistant, [txt gBigHead]⟩ .other (usage 0 0)),
    (.decodeStream gem hi (.text [gStopWith bigA]), .error (gwErr .serverError 502)),
    (.route (qW w111 0), .invalidConfig ⟨"routes", .nonPositiveWeight⟩),
    (.route (qW [(rat 1 3, 0), (rat 2 3, 0)] 0), .invalidConfig ⟨"routes.w", .nonPositiveWeight⟩),
    (.usage (cfgW w111) "a/w0" (.body (anthUsage 100 50 0 0)), .usageError (.unknownDeployment "a/w0")),
    (.usage (cfgW w111) "a/w0" (.body (anthUsage 100 50 0 0)),
      .invalidConfig ⟨"routes", .nonPositiveWeight⟩)
  ] : List (Spec.Input × Spec.Obs)), ¬ S x.1 x.2

def r0 : Ratio := ⟨0, 1⟩

def rmul (a b : Ratio) : Ratio := ⟨a.num * b.num, a.den * b.den⟩

/-- USD to credits worth `r` USD each: x / r, not reduced. -/
def perRate (x r : Ratio) : Ratio := ⟨x.num * r.den, x.den * r.num⟩

def daysFromCivil (y m d : Nat) : Nat :=
  let y' := if m ≤ 2 then y - 1 else y
  let era := y' / 400
  let yoe := y' - era * 400
  let mp := if 2 < m then m - 3 else m + 9
  let doy := (153 * mp + 2) / 5 + d - 1
  let doe := yoe * 365 + yoe / 4 - yoe / 100 + doy
  era * 146097 + doe - 719468

/-- Year, month (1..12), day (1..31) of day number `z`. -/
def civilFromDays (z : Nat) : Nat × Nat × Nat :=
  let z' := z + 719468
  let era := z' / 146097
  let doe := z' - era * 146097
  let yoe := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
  let doy := doe - (365 * yoe + yoe / 4 - yoe / 100)
  let mp := (5 * doy + 2) / 153
  let d := doy - (153 * mp + 2) / 5 + 1
  let m := if mp < 10 then mp + 3 else mp - 9
  (yoe + era * 400 + (if m ≤ 2 then 1 else 0), m, d)

def monthStart (t : Nat) : Nat :=
  match civilFromDays (t / 86400) with
  | (y, m, _) => daysFromCivil y m 1 * 86400

def monthNext (t : Nat) : Nat :=
  match civilFromDays (t / 86400) with
  | (y, m, _) => if m = 12 then daysFromCivil (y + 1) 1 1 * 86400 else daysFromCivil y (m + 1) 1 * 86400

/-- A target `admit` sends to, through a budget guard or not, is one the router may choose: a
deployment of the requested route that the key allows, healthy, with the capabilities the request
needs (vision, tools, reasoning), and sent with the profile and endpoint of its config. -/
def DowngradeAllowed (S : Forma.System Spec.Input Spec.Obs) : Prop :=
  ∀ q b u d ws t, S (.admit q b) (.admitted u d ws) → targetOf d = some t →
    ∃ rn k dp m p, routeName q.request = some rn ∧ findKey q.config q.key = some k ∧
      rn ∈ k.routes ∧ t.deployment ∈ routeDeps q.config rn ∧
      findDep q.config t.deployment = some dp ∧
      findModel q.config dp.model = some m ∧ findProv q.config dp.provider = some p ∧
      t.provider = dp.provider ∧ t.profile = profileOf p dp m ∧ t.endpoint = p.endpoint ∧
      (0 < imageCount q.request → m.capabilities.vision = true) ∧
      (needsTools q.request = true → m.capabilities.tools = true) ∧
      (needsReasoning q.request = true → m.capabilities.reasoning = true) ∧
      (∀ h, healthRow q t.deployment = some h → (∀ x, h.pausedUntil = some x → x ≤ q.now) ∧
        recentFails h q.now q.config.health.cooldownSeconds ≤ q.config.health.allowedFails)

/-- USD to credits divides by the rate and credits to USD multiplies by it, exactly and in lowest
terms, and a conversion there and back gives the amount again. USD stays as it is. Tokens, requests
and a credit worth 0 are `notConvertible`. Stated for amounts and credit rates of positive
denominator; `ConvertZeroDenominator` covers an amount of denominator 0. -/
def UnitExact (S : Forma.System Spec.Input Spec.Obs) : Prop :=
  (∀ x d o, 0 < x.den → S (.convert .usd x d) o →
    ∃ y, o = .converted y ∧ req y x ∧ Nat.gcd y.num y.den = 1 ∧ 0 < y.den) ∧
  (∀ rt x o, 0 < rt.num → 0 < rt.den → 0 < x.den → S (.convert (.credits rt) x .toUnit) o →
    ∃ y, o = .converted y ∧ req y (perRate x rt) ∧ Nat.gcd y.num y.den = 1 ∧ 0 < y.den) ∧
  (∀ rt x o, 0 < rt.num → 0 < rt.den → 0 < x.den → S (.convert (.credits rt) x .toUsd) o →
    ∃ y, o = .converted y ∧ req y (rmul x rt) ∧ Nat.gcd y.num y.den = 1 ∧ 0 < y.den) ∧
  (∀ u x y z d d', 0 < x.den → (∀ rt, u = .credits rt → 0 < rt.den) → d ≠ d' → S (.convert u x d) (.converted y) →
    S (.convert u y d') (.converted z) → req z x) ∧
  (∀ x d o, 0 < x.den → S (.convert .tokens x d) o → o = .notConvertible .tokens) ∧
  (∀ x d o, 0 < x.den → S (.convert .requests x d) o → o = .notConvertible .requests) ∧
  (∀ rt x d o, rt.num = 0 → 0 < rt.den → 0 < x.den → S (.convert (.credits rt) x d) o →
    o = .notConvertible (.credits rt))

/-- The window a moment is in, and its reset, are a function of the kind, the anchor and the moment.
A calendar window is the UTC day or month, whatever the anchor. A rolling window is one of the
periods of N hours or N days laid end to end from the anchor, before it as well as after it. A
rolling window of length 0 is none. -/
def Windows (S : Forma.System Spec.Input Spec.Obs) : Prop :=
  (∀ a t o, S (.windowOf .calendarDay a t) o → o = .window (t - t % 86400) (t - t % 86400 + 86400)) ∧
  (∀ a t o, S (.windowOf .calendarMonth a t) o → o = .window (monthStart t) (monthNext t)) ∧
  (∀ n a t o, 0 < n → a ≤ t → S (.windowOf (.rollingHours n) a t) o →
    o = .window (a + (t - a) / (3600 * n) * (3600 * n)) (a + ((t - a) / (3600 * n) + 1) * (3600 * n))) ∧
  (∀ n a t o, 0 < n → a ≤ t → S (.windowOf (.rollingDays n) a t) o →
    o = .window (a + (t - a) / (86400 * n) * (86400 * n)) (a + ((t - a) / (86400 * n) + 1) * (86400 * n))) ∧
  (∀ n a t s x, 0 < n → t < a → S (.windowOf (.rollingHours n) a t) (.window s x) →
    x = s + 3600 * n ∧ s ≤ t ∧ t < x ∧ s ≤ a ∧ (a - s) % (3600 * n) = 0) ∧
  (∀ n a t s x, 0 < n → t < a → S (.windowOf (.rollingDays n) a t) (.window s x) →
    x = s + 86400 * n ∧ s ≤ t ∧ t < x ∧ s ≤ a ∧ (a - s) % (86400 * n) = 0) ∧
  (∀ a t o, S (.windowOf (.rollingHours 0) a t) o → o = .noWindow) ∧
  (∀ a t o, S (.windowOf (.rollingDays 0) a t) o → o = .noWindow)

def ledger0 : Ledger := ⟨[], [], [], [], []⟩

/-- The key of a counter's window: scope, owner, limit, start (the reset is stored, not keyed). -/
def wkey (w : WindowRef) : Scope × String × String × Nat := (w.scope, w.owner, w.limit, w.start)

def sameKey (a b : WindowRef) : Bool := decide (wkey a = wkey b)

/-- A mark (of either kind) of the window `w`. -/
def markOn (w : WindowRef) (m : Mark) : Bool :=
  decide ((m.scope, m.owner, m.limit, m.start) = wkey w)

def recAt (L : Ledger) (id : String) : Option LedgerRecord :=
  L.records.find? (fun r => r.record.requestId == id)

def ctrRow (L : Ledger) (w : WindowRef) : Option Counter := L.counters.find? (fun c => sameKey c.window w)

def balRow (L : Ledger) (o : Scope × String) : Option BalanceRow :=
  L.balances.find? (fun b => decide (b.owner = o))

def opAt (L : Ledger) (id : String) : Option BalanceOp := L.ops.find? (fun x => x.opId == id)

/-- Amount spent in the window (no row: 0). -/
def ctrAt (L : Ledger) (w : WindowRef) : Ratio := ((ctrRow L w).map Counter.spent).getD r0

def am0 : Amount := ⟨0, 1⟩

/-- The owner's balance (no row: 0). -/
def balAt (L : Ledger) (o : Scope × String) : Amount := ((balRow L o).map BalanceRow.amount).getD am0

def aOfR (r : Ratio) : Amount := ⟨(r.num : Int), r.den⟩

def aadd (a b : Amount) : Amount := ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den⟩

def asub (a b : Amount) : Amount := ⟨a.num * (b.den : Int) - b.num * (a.den : Int), a.den * b.den⟩

/-- Equal as numbers. -/
def aeq (a b : Amount) : Prop := a.num * (b.den : Int) = b.num * (a.den : Int)

/-- Rows of one table have distinct keys. -/
def Keyed (L : Ledger) : Prop :=
  (L.records.map (fun r => r.record.requestId)).Nodup ∧ (L.counters.map (fun c => wkey c.window)).Nodup ∧
  (L.balances.map BalanceRow.owner).Nodup ∧ (L.ops.map BalanceOp.opId).Nodup ∧ L.marks.Nodup

def unitOk : BillingUnit → Prop
  | .credits x => 0 < x.den
  | _ => True

def sourceOk : PriceSource → Prop
  | .markup x => 0 < x.den
  | _ => True

/-- Every rational of a charge record has a denominator. -/
def recordOk (r : ChargeRecord) : Prop :=
  0 < r.cost.den ∧ 0 < r.charge.den ∧ 0 < r.metered.audioSeconds.den ∧ unitOk r.unit ∧ sourceOk r.source

def refusalOk : BillingRefusal → Prop
  | .limitReached w => 0 < w.spent.den ∧ 0 < w.amount.den ∧ 0 < w.overdraft.den
  | .balanceExhausted _ _ a od => 0 < a.den ∧ 0 < od.den
  | _ => True

/-- A well-formed event (with well-formed settings): its id is not empty, every rational has a
denominator, a record names each window once. -/
def SoundEv (st : LedgerCfg) : LedgerEvent → Prop
  | .charged r _ => (∀ x, st.balanceLow = some x → 0 < x.den) ∧ r.requestId ≠ "" ∧ recordOk r ∧
      (r.windows.map wkey).Nodup
  | .balanceOp op => (∀ x, st.balanceLow = some x → 0 < x.den) ∧ op.opId ≠ "" ∧ 0 < op.amount.den
  | .refused id _ _ ref => (∀ x, st.balanceLow = some x → 0 < x.den) ∧ id ≠ "" ∧ refusalOk ref

/-- The rows of the state an event touches: the record of its request id, the counters and marks of
the record's windows, the named balance (a charge); the op of its op id and the owner's balance (a
balance operation); nothing (a refusal). -/
def restrict (L : Ledger) : LedgerEvent → Ledger
  | .charged r _ =>
    ⟨L.records.filter (fun x => x.record.requestId == r.requestId),
     L.counters.filter (fun c => r.windows.any (sameKey c.window)),
     L.balances.filter (fun b => decide (r.balance = some b.owner)), [],
     L.marks.filter (fun m => r.windows.any (fun w => markOn w m))⟩
  | .balanceOp op =>
    ⟨[], [], L.balances.filter (fun b => decide (b.owner = op.owner)), L.ops.filter (fun x => x.opId == op.opId), []⟩
  | .refused _ _ _ _ => ledger0

/-- A write's key is one the event touches. -/
def writeIn : LedgerEvent → LedgerWrite → Bool
  | .charged r _, .insertRecord x => x.record.requestId == r.requestId
  | .charged r _, .upsertCounter c => r.windows.any (sameKey c.window)
  | .charged r _, .upsertBalance b => decide (r.balance = some b.owner)
  | .charged r _, .insertMark m => r.windows.any (fun w => markOn w m)
  | .balanceOp op, .upsertBalance b => decide (b.owner = op.owner)
  | .balanceOp op, .insertOp x => x.opId == op.opId
  | _, _ => false

/-- Writing one row: the row of its key becomes the one given. -/
def applyW (L : Ledger) : LedgerWrite → Ledger
  | .insertRecord x => { L with records := x :: L.records.filter (fun y => y.record.requestId != x.record.requestId) }
  | .upsertCounter c => { L with counters := c :: L.counters.filter (fun y => !(sameKey y.window c.window)) }
  | .upsertBalance b => { L with balances := b :: L.balances.filter (fun y => !(decide (y.owner = b.owner))) }
  | .insertOp x => { L with ops := x :: L.ops.filter (fun y => y.opId != x.opId) }
  | .insertMark m => { L with marks := m :: L.marks.filter (fun y => y != m) }

def applyWs (L : Ledger) (ws : List LedgerWrite) : Ledger := ws.foldl applyW L

/-- The same rows by key (first match), whatever their order. -/
def Same (A B : Ledger) : Prop :=
  (∀ id, recAt A id = recAt B id) ∧ (∀ w, ctrRow A w = ctrRow B w) ∧ (∀ o, balRow A o = balRow B o) ∧
  (∀ id, opAt A id = opAt B id) ∧ (∀ m, m ∈ A.marks ↔ m ∈ B.marks)

/-- `es` applied one by one from `L` (each well-formed, each stepped on the whole state) reaches
`L'` and sends `hs`. -/
def Reach (S : Forma.System Spec.Input Spec.Obs) (c : Config) (bl : Billing) (st : LedgerCfg) :
    Ledger → List LedgerEvent → Ledger → List Webhook → Prop
  | L, [], L', hs => L' = L ∧ hs = []
  | L, e :: es, L', hs => SoundEv st e ∧ ∃ L1 ws h1 hd hs',
      S (.ledgerStep c bl st L e) (.ledgerStepped L1 ws h1 hd) ∧ Reach S c bl st L1 es L' hs' ∧ hs = h1 ++ hs'

/-- The charges of the records that name the window. -/
def chargesOn (k : WindowRef) : List LedgerRecord → Ratio
  | [] => r0
  | x :: xs => if x.record.windows.any (sameKey k) then radd x.record.charge (chargesOn k xs) else chargesOn k xs

/-- The charges of the records that name the balance. -/
def chargesOf (o : Scope × String) : List LedgerRecord → Amount
  | [] => am0
  | x :: xs => if x.record.balance = some o then aadd (aOfR x.record.charge) (chargesOf o xs) else chargesOf o xs

/-- The top-ups and adjustments of the balance. -/
def opsOf (o : Scope × String) : List BalanceOp → Amount
  | [] => am0
  | x :: xs => if x.owner = o then aadd x.amount (opsOf o xs) else opsOf o xs

/-- Stepping the whole state and stepping its slice (the rows of the keys the event touches) give
the same rows to write, webhooks and headers, and the slice after is the state after restricted to
those keys. Writing the rows into the state before gives the state after. The writes touch only the
event's keys and insert only keys that are absent. Stated for a state without a repeated key
(`Keyed`). -/
def StepLocal (S : Forma.System Spec.Input Spec.Obs) : Prop :=
  ∀ c bl st L e L1 ws hs h, Keyed L → S (.ledgerStep c bl st L e) (.ledgerStepped L1 ws hs h) →
    (∀ o, S (.ledgerStep c bl st (restrict L e) e) o →
      ∃ s2, o = .ledgerStepped s2 ws hs h ∧ Same s2 (restrict L1 e)) ∧
    Same L1 (applyWs L ws) ∧ (∀ x ∈ ws, writeIn e x = true) ∧
    (∀ x, LedgerWrite.insertRecord x ∈ ws → recAt L x.record.requestId = none) ∧
    (∀ x, LedgerWrite.insertOp x ∈ ws → opAt L x.opId = none) ∧
    (∀ m, LedgerWrite.insertMark m ∈ ws → m ∉ L.marks)

/-- After any sequence of events from the empty state, every counter is the sum of the charges of
the ledger rows that name its window, and every balance is its top-ups and adjustments minus the
charges that name it. No key repeats. -/
def CountersAreSums (S : Forma.System Spec.Input Spec.Obs) : Prop :=
  ∀ c bl st es L hs, Reach S c bl st ledger0 es L hs →
    Keyed L ∧ (∀ k, req (ctrAt L k) (chargesOn k L.records)) ∧
    (∀ o, aeq (balAt L o) (asub (opsOf o L.ops) (chargesOf o L.records)))

/-! ## Laws: `load` and handles, the sums of a report -/

/-- Two ratios are the same number. -/
def ratEq (a b : Ratio) : Prop := a.num * b.den = b.num * a.den

/-- A ratio in lowest terms with a denominator of at least 1. -/
def lowest (a : Ratio) : Prop := 1 ≤ a.den ∧ Nat.gcd a.num a.den = 1

def rzero : Ratio := ⟨0, 1⟩

def rsum (xs : List Ratio) : Ratio := xs.foldr radd rzero

/-- Two units are the same unit: credits when their rates are the same number. -/
def sameUnit : BillingUnit → BillingUnit → Bool
  | .usd, .usd => true
  | .credits a, .credits b => a.num * b.den == b.num * a.den
  | .tokens, .tokens => true
  | .requests, .requests => true
  | _, _ => false

def unitRank : BillingUnit → Nat
  | .usd => 0
  | .credits _ => 1
  | .tokens => 2
  | .requests => 3

/-- The order of the charge entries: `usd`, `credits` by ascending rate, `tokens`, `requests`. -/
def unitLt (a b : BillingUnit) : Prop :=
  match a, b with
  | .credits x, .credits y => x.num * y.den < y.num * x.den
  | _, _ => unitRank a < unitRank b

/-- A unit as it must be shown: a credits rate in lowest terms. -/
def unitShown : BillingUnit → Prop
  | .credits r => lowest r
  | _ => True

def inPeriod (start stop : Nat) (r : LedgerRecord) : Prop := start ≤ r.time ∧ r.time < stop

def inPeriodB (start stop : Nat) (r : LedgerRecord) : Bool := decide (start ≤ r.time ∧ r.time < stop)

def period (rows : List LedgerRecord) (start stop : Nat) : List LedgerRecord :=
  rows.filter (inPeriodB start stop)

def pad2 (n : Nat) : String := if n < 10 then "0" ++ toString n else toString n

def pad4 (n : Nat) : String :=
  if n < 10 then "000" ++ toString n
  else if n < 100 then "00" ++ toString n
  else if n < 1000 then "0" ++ toString n
  else toString n

/-- The UTC calendar date of a Unix time, `YYYY-MM-DD` (days from civil, H. Hinnant). -/
def dayOf (t : Nat) : String :=
  let z := t / 86400 + 719468
  let era := z / 146097
  let doe := z - era * 146097
  let yoe := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
  let doy := doe - (365 * yoe + yoe / 4 - yoe / 100)
  let mp := (5 * doy + 2) / 153
  let d := doy - (153 * mp + 2) / 5 + 1
  let m := if mp < 10 then mp + 3 else mp - 9
  let y := yoe + era * 400 + (if m ≤ 2 then 1 else 0)
  pad4 y ++ "-" ++ pad2 m ++ "-" ++ pad2 d

/-- The key a grouping reads from a row. -/
def keyOf (g : Grouping) (r : LedgerRecord) : Option String :=
  match g with
  | .user => some r.record.user
  | .account => r.record.account
  | .plan => some r.record.plan
  | .model => some r.record.model
  | .route => some r.record.route
  | .deployment => some r.record.deployment
  | .day => some (dayOf r.time)
  | .label k => (r.record.labels.find? (fun p => p.1 == k)).map (fun p => p.2)

/-- The order of the groups: the missing key first, then `String`'s `<`. -/
def keyLt : Option String → Option String → Prop
  | none, some _ => True
  | some a, some b => a < b
  | _, _ => False

def tokAdd (a b : UsageRecord) : UsageRecord :=
  ⟨a.input + b.input, a.cacheRead + b.cacheRead, a.cacheWrite + b.cacheWrite, a.output + b.output,
    a.reasoning + b.reasoning⟩

def tokSum (xs : List LedgerRecord) : UsageRecord :=
  xs.foldr (fun r acc => tokAdd r.record.metered.tokens acc) ⟨0, 0, 0, 0, 0⟩

def costSum (xs : List LedgerRecord) : Ratio := rsum (xs.map (fun r => r.record.cost))

/-- The exact sum of the charges of the rows in a unit. -/
def chargeIn (xs : List LedgerRecord) (u : BillingUnit) : Ratio :=
  rsum ((xs.filter (fun r => sameUnit r.record.unit u)).map (fun r => r.record.charge))

/-- The sum of the charge entries of a unit (0 when there is none). -/
def entryIn (cs : List UnitCharge) (u : BillingUnit) : Ratio :=
  rsum ((cs.filter (fun c => sameUnit c.unit u)).map (fun c => c.charge))

/-- `s` is the sums of the rows `xs`: their number, their tokens field by field, their cost exact
in lowest terms, and one charge entry per unit present, ordered, each the exact sum in lowest terms
of the rows' charges in that unit. -/
def SumsOf (xs : List LedgerRecord) (s : Spec.ReportSums) : Prop :=
  s.requests = xs.length ∧
  s.tokens = tokSum xs ∧
  ratEq s.cost (costSum xs) ∧ lowest s.cost ∧
  List.Pairwise (fun a b => unitLt a.unit b.unit) s.charges ∧
  (∀ c ∈ s.charges, unitShown c.unit ∧ lowest c.charge ∧
      (∃ r ∈ xs, sameUnit r.record.unit c.unit = true) ∧ ratEq c.charge (chargeIn xs c.unit)) ∧
  (∀ r ∈ xs, ∃ c ∈ s.charges, sameUnit c.unit r.record.unit = true)

/-- A row whose cost, charge or credits rate has denominator 0. -/
def badRow (r : LedgerRecord) : Prop :=
  r.record.cost.den = 0 ∨ r.record.charge.den = 0 ∨
    (∃ q, r.record.unit = .credits q ∧ q.den = 0)

def tok (input output : Nat) : UsageRecord := ⟨input, 0, 0, output, 0⟩

def sums (n input output : Nat) (cost : Ratio) (charges : List UnitCharge) : Spec.ReportSums :=
  ⟨n, tok input output, cost, charges⟩

/-- `load` answers a handle with exactly the config and billing section given, or the error of a
check. A billing error comes only when there is a billing section. -/
def LoadShape (S : Forma.System Input Obs) : Prop :=
  ∀ c b o, S (.load c b) o →
    (∃ h, o = .loaded h ∧ h.config = c ∧ h.billing = b) ∨
    (∃ e, o = .invalidConfig e) ∨
    (∃ e bl, o = .invalidBilling e ∧ b = some bl)

/-- `load` answers a config error exactly when `usage` and `charge` answer the same one, with or
without a billing section, and a billing error exactly when `charge` answers the same one. -/
def LoadErrors (S : Forma.System Input Obs) : Prop :=
  (∀ c d r e, S (.usage c d r) (.invalidConfig e) ↔ S (.load c none) (.invalidConfig e)) ∧
  (∀ c bl e, S (.load c (some bl)) (.invalidConfig e) ↔ S (.load c none) (.invalidConfig e)) ∧
  (∀ c bl q e, S (.charge c bl q) (.invalidConfig e) ↔ S (.load c (some bl)) (.invalidConfig e)) ∧
  (∀ c bl q e, S (.charge c bl q) (.invalidBilling e) ↔ S (.load c (some bl)) (.invalidBilling e))

/-- Through a handle that `load` answered, each of the fourteen handle commands answers exactly what
its plain command answers with the loaded config and billing section. The six billing commands
answer `noBilling` when no billing section was loaded. -/
def HandleAgrees (S : Forma.System Input Obs) : Prop :=
  ∀ c b h, S (.load c b) (.loaded h) →
    (∀ a o, S (.routeH h a) o ↔ S (.route (queryOf c a)) o) ∧
    (∀ d r o, S (.usageH h d r) o ↔ S (.usage c d r) o) ∧
    (∀ r ps o, S (.explainH h r ps) o ↔ S (.explain c r ps) o) ∧
    (∀ p r o, S (.chatRoutedH h p r) o ↔ S (.chatRouted p r) o) ∧
    (∀ p r st resp state o,
      S (.replyRoutedH h p r st resp state) o ↔ S (.replyRouted p r st resp state) o) ∧
    (∀ d r o, S (.embeddingsRoutedH h d r) o ↔ S (.embeddingsRouted c d r) o) ∧
    (∀ a o, S (.routeEmbeddingsH h a) o ↔ S (.routeEmbeddings (queryOf c a)) o) ∧
    (∀ d o, S (.dialectOfH h d) o ↔ S (.dialectOf c d) o) ∧
    (match b with
     | none =>
        (∀ a ba o, S (.admitH h a ba) o ↔ o = .noBilling) ∧
        (∀ q o, S (.chargeH h q) o ↔ o = .noBilling) ∧
        (∀ st sl ev o, S (.ledgerStepH h st sl ev) o ↔ o = .noBilling) ∧
        (∀ u cs bal now o, S (.usageViewH h u cs bal now) o ↔ o = .noBilling) ∧
        (∀ a ba o, S (.admitEmbeddingsH h a ba) o ↔ o = .noBilling) ∧
        (∀ q o, S (.chargeAnswerH h q) o ↔ o = .noBilling)
     | some bl =>
        (∀ a ba o, S (.admitH h a ba) o ↔ S (.admit (queryOf c a) (billingOf bl ba)) o) ∧
        (∀ q o, S (.chargeH h q) o ↔ S (.charge c bl q) o) ∧
        (∀ st sl ev o, S (.ledgerStepH h st sl ev) o ↔ S (.ledgerStep c bl st sl ev) o) ∧
        (∀ u cs bal now o,
          S (.usageViewH h u cs bal now) o ↔ S (.usageView c bl u cs bal now) o) ∧
        (∀ a ba o,
          S (.admitEmbeddingsH h a ba) o ↔ S (.admitEmbeddings (queryOf c a) (billingOf bl ba)) o) ∧
        (∀ q o, S (.chargeAnswerH h q) o ↔ S (.chargeAnswer c bl q) o))

/-- A report depends on the rows, not on the order the database returned them in. -/
def ReportDeterministic_handles (S : Forma.System Input Obs) : Prop :=
  ∀ rows rows' start stop g gs t, rows.Perm rows' →
    S (.report rows start stop g) (.reported gs t) → S (.report rows' start stop g) (.reported gs t)

/-- The groups of a report are the keys of the rows of the period, in ascending order, each with the
exact sums of its rows. The total is the exact sums of all rows of the period. -/
def ReportSums (S : Forma.System Input Obs) : Prop :=
  ∀ rows start stop g gs t, S (.report rows start stop g) (.reported gs t) →
    let P := period rows start stop
    SumsOf P t ∧
    List.Pairwise (fun a b => keyLt a.key b.key) gs ∧
    (∀ gr ∈ gs, 0 < gr.sums.requests ∧ SumsOf (P.filter (fun r => keyOf g r == gr.key)) gr.sums) ∧
    (∀ r ∈ P, ∃ gr ∈ gs, gr.key = keyOf g r)

/-- Rows without a denominator 0 are reported. A row of the period with a denominator 0 makes the
answer a `zeroDenominator` error. -/
def ReportMalformed (S : Forma.System Input Obs) : Prop :=
  (∀ rows start stop g, (∀ r ∈ rows, ¬ badRow r) →
    ∃ gs t, S (.report rows start stop g) (.reported gs t)) ∧
  (∀ rows start stop g o, (∃ r ∈ rows, inPeriod start stop r ∧ badRow r) →
    S (.report rows start stop g) o → ∃ p, o = .ledgerError (.zeroDenominator p))

/-- The totals of two consecutive periods add up to the total of both: requests, tokens, cost, and
the charge in every unit. The law says nothing about the groups. -/
def ReportAdditive (S : Forma.System Input Obs) : Prop :=
  ∀ rows a b c g gs1 t1 gs2 t2 gs t, a ≤ b → b ≤ c →
    S (.report rows a b g) (.reported gs1 t1) → S (.report rows b c g) (.reported gs2 t2) →
    S (.report rows a c g) (.reported gs t) →
    t.requests = t1.requests + t2.requests ∧ t.tokens = tokAdd t1.tokens t2.tokens ∧
    ratEq t.cost (radd t1.cost t2.cost) ∧
    ∀ u, ratEq (entryIn t.charges u) (radd (entryIn t1.charges u) (entryIn t2.charges u))

/-- In a report over the period of a window, grouped by the window's scope, the group of the
window's owner has in each unit the exact sum of the charges of the owner's rows. -/
def ReportCounter (S : Forma.System Input Obs) : Prop :=
  ∀ rows (w : WindowRef) gs t,
    S (.report rows w.start w.resetsAt (if w.scope = .user then .user else .account))
      (.reported gs t) →
    ∀ u, ratEq
      (entryIn ((gs.filter (fun gr => gr.key == some w.owner)).flatMap (fun gr => gr.sums.charges)) u)
      (chargeIn ((period rows w.start w.resetsAt).filter (fun r =>
        if w.scope = .user then r.record.user == w.owner else r.record.account == some w.owner)) u)

/-! ## Laws: weighted routes, failures and retries -/

def two31 : Nat := 2147483648

/-- ⌊0.4 · 2^32⌋, ⌊0.3 · 2^32⌋, ⌊0.6 · 2^32⌋, ⌊0.2 · 2^32⌋. -/
def r04 : Nat := 1717986918

def r03 : Nat := 1288490188

def r06 : Nat := 2576980377

def r02 : Nat := 858993459

def dep_weighted (id : String) : Strategy := .single (.deployment id)

def depl_weighted (name : String) : DeploymentCfg :=
  ⟨"big", "a", name, "anthropic", true, none, none, none, none, none, none, .drop, false⟩

def spare : String := "a/spare"

def onRO : List String := ["rate_limited", "overloaded"]

def eOver : NeutralError := perr .overloaded 529 true

def e500 : NeutralError := perr .serverError 500 true

def eBad : NeutralError := perr .invalidRequest 400 false

def wDepsGo_weighted : Nat → List (Ratio × Nat) → List DeploymentCfg
  | _, [] => []
  | i, _ :: t => depl_weighted (wName i) :: wDepsGo_weighted (i + 1) t

def wOptsGo_weighted : Nat → List (Ratio × Nat) → Strategy.Weights
  | _, [] => .nil
  | i, (w, _) :: t => .cons w (dep_weighted (wId i)) (wOptsGo_weighted (i + 1) t)

/-- The failed attempts of this request, in config order. -/
def wTriedGo_weighted : Nat → List (Ratio × Nat) → List Attempt
  | _, [] => []
  | i, (_, k) :: t =>
    (if k = 2 then [⟨wId i, eRL⟩] else if k = 3 then [⟨wId i, eOver⟩] else []) ++ wTriedGo_weighted (i + 1) t

def lb (ws : List (Ratio × Nat)) : Strategy := .loadbalance (wOptsGo_weighted 0 ws)

def routesW (ws : List (Ratio × Nat)) : List RouteCfg :=
  [⟨"w", lb ws, .request, onRO, 0⟩, ⟨"wt", lb ws, .turn, onRO, 0⟩, ⟨"wc", lb ws, .chat, onRO, 0⟩,
   ⟨"wr", lb ws, .request, onRO, 1⟩,
   ⟨"nest", .fallback (opts [lb ws, dep_weighted spare]), .request, onRO, 0⟩]

def cfgWith (ws : List (Ratio × Nat)) (extra : List RouteCfg) : Config :=
  ⟨1, [provA], [modelBig], wDepsGo_weighted 0 ws ++ [depl_weighted "spare"], routesW ws ++ extra, ⟨2, 60⟩,
   [⟨"k1", (routesW ws ++ extra).map RouteCfg.name, none, none, none, none, []⟩], ovr⟩

def cfgW_weighted (ws : List (Ratio × Nat)) : Config := cfgWith ws []

/-- A weighted choice inside a weighted choice (three deployments): `ww` = weighted
[1: weighted [1: a/w0, 1: a/w1], 1: a/w2]. -/
def wwTree : Strategy :=
  .weighted (wts [(ratN 1, .weighted (wts [(ratN 1, dep_weighted (wId 0)), (ratN 1, dep_weighted (wId 1))])),
                  (ratN 1, dep_weighted (wId 2))])

def cfgV (ws : List (Ratio × Nat)) : Config := cfgWith ws [⟨"ww", wwTree, .request, onRO, 0⟩]

def rq_weighted (route : String) : Json :=
  obj [("model", str route), ("messages", arr [obj [("role", str "user"), ("content", str "Hi")]])]

/-- One request on route `route`: health and failed attempts as `ws` says, random `r`. -/
def wq (route : String) (ws : List (Ratio × Nat)) (r : Nat) : RouteQuery :=
  { config := cfgW_weighted ws, secret := "s3cret", key := "k1", request := rq_weighted route,
    attempts := wTriedGo_weighted 0 ws, health := wHealthGo 0 ws, meter := ⟨ratN 0, 0, 0⟩, now := now0,
    random := r, classifier := none }

/-- The same with the attempts given. -/
def wqA (route : String) (ws : List (Ratio × Nat)) (r : Nat) (as : List Attempt) : RouteQuery :=
  { wq route ws r with attempts := as }

/-- The nested route `ww` of `cfgV`. -/
def vq (ws : List (Ratio × Nat)) (r : Nat) : RouteQuery := { wq "ww" ws r with config := cfgV ws }

/-- Weights all positive, states 0..3. -/
def WellFormed (ws : List (Ratio × Nat)) : Prop :=
  ∀ x ∈ ws, 0 < x.1.num ∧ 0 < x.1.den ∧ x.2 ≤ 3

/-- |R|: how many targets are open. -/
def nOpen (ws : List (Ratio × Nat)) : Nat := (ws.filter (fun x => x.2 == 0)).length

def lastErr (as : List Attempt) : Option NeutralError := as.getLast?.map Attempt.error

/-- Weights 1,1,1, the third failed with a rate limit. -/
def w3f : List (Ratio × Nat) := [(ratN 1, 0), (ratN 1, 0), (ratN 1, 2)]

/-- Weights 1,1,1, all failed. -/
def wAllF : List (Ratio × Nat) := [(ratN 1, 2), (ratN 1, 2), (ratN 1, 2)]

def askOf (q : RouteQuery) : RouteAsk :=
  ⟨q.secret, q.key, q.request, q.attempts, q.health, q.meter, q.now, q.random, q.classifier⟩

/-- `route` has exactly one answer for every question. -/
def RouteDetermined (S : Forma.System Input Obs) : Prop :=
  (∀ q, ∃ o, S (.route q) o) ∧ (∀ q o o', S (.route q) o → S (.route q) o' → o = o')

/-- The count of randoms `r < 2^32` that `f` maps to `i` is w_i / Σ_R w · 2^32 up to |R|. -/
def FairCount (ws : List (Ratio × Nat)) (f : Nat → Nat) : Prop :=
  ∀ i w, ws[i]? = some (w, 0) →
    (List.range two32).countP (fun r => f r = i) * (w.den * (wSum ws).num) ≤
      w.num * (wSum ws).den * two32 + nOpen ws * (w.den * (wSum ws).num) ∧
    w.num * (wSum ws).den * two32 ≤
      (List.range two32).countP (fun r => f r = i) * (w.den * (wSum ws).num) +
        nOpen ws * (w.den * (wSum ws).num)

/-- `WeightedFair` with failures: any list of positive weights, each target open, paused, or failed
in this request with a class in `on`, and at least one open. One map of the random numbers (taken
mod 2^32) names an open target, the same on the five routes of `routesW` (three stick rules, a
retry, an enclosing fallback) and with the failures in reverse order. Open target `i` gets
`w_i / Σ w * 2^32` of the numbers, `Σ w` over the open targets, up to at most the number of open
targets. -/
def WeightedFairAfterFailures (S : Forma.System Input Obs) : Prop :=
  ∀ ws, WellFormed ws → (∃ x ∈ ws, x.2 = 0) →
    ∃ f : Nat → Nat,
      (∀ r, r < two32 → (ws[f r]?).map Prod.snd = some 0) ∧
      (∀ r, ∀ route ∈ ["w", "wt", "wc", "wr", "nest"],
        Picks S (wq route ws r) (wId (f (r % two32))) ∧
        Picks S (wqA route ws r (wTriedGo_weighted 0 ws).reverse) (wId (f (r % two32)))) ∧
      FairCount ws f

/-- Whatever the random number, a weighted choice with an open target never sends to a failed or
paused one. The decision is `next` from the last failed deployment, or `send` when nothing failed.
Stated for any list of positive weights on the five routes of `routesW`. -/
def NoFailedChoice (S : Forma.System Input Obs) : Prop :=
  ∀ ws r, WellFormed ws → (∃ x ∈ ws, x.2 = 0) →
    ∀ route ∈ ["w", "wt", "wc", "wr", "nest"], ∀ o, S (.route (wq route ws r)) o →
      ∃ t st i w, ws[i]? = some (w, 0) ∧ t.deployment = wId i ∧
        (match (wTriedGo_weighted 0 ws).getLast? with
         | none => o = .routed (.send t st)
         | some a => o = .routed (.next a.deployment t st))

/-- When every target of a weighted choice has failed or is paused, and at least one failed, the
request is exhausted, with the number of attempts and the last error; inside a fallback the next
option (`a/spare`) is taken instead. When every target is paused and none failed, there is no
target. Stated for any list of positive weights on the five routes of `routesW` (the last case on
the four without a fallback). -/
def ExhaustedNode (S : Forma.System Input Obs) : Prop :=
  (∀ ws r e, WellFormed ws → (∀ x ∈ ws, x.2 ≠ 0) → lastErr (wTriedGo_weighted 0 ws) = some e →
    (∀ route ∈ ["w", "wt", "wc", "wr"], ∀ o, S (.route (wq route ws r)) o →
      ∃ rep, o = .routed (.fail (.exhausted (wTriedGo_weighted 0 ws).length e) rep)) ∧
    (∀ o, S (.route (wq "nest" ws r)) o → ∃ t st l, o = .routed (.next l t st) ∧ t.deployment = spare)) ∧
  (∀ ws r, WellFormed ws → ws ≠ [] → (∀ x ∈ ws, x.2 = 1) →
    ∀ route ∈ ["w", "wt", "wc", "wr"], ∀ o, S (.route (wq route ws r)) o →
      ∃ sk rep, o = .routed (.fail (.noTarget sk) rep))

/-- Retries on the same deployment come before any other choice. Stated for every random number and
five fixed histories. A retryable error whose class is not in `on` is retried on its deployment
while the attempts there are at most `retries`, and then the request is exhausted; a non-retryable
error ends the request; an error in `on` leaves the deployment, and the next choice excludes it. -/
def RetriesFirst (S : Forma.System Input Obs) : Prop :=
  ∀ r,
    (∀ o, S (.route (wqA "wr" w111 r [⟨wId 2, e500⟩])) o →
      ∃ t st, o = .routed (.retry t st) ∧ t.deployment = wId 2) ∧
    (∀ o, S (.route (wqA "wr" w111 r [⟨wId 2, e500⟩, ⟨wId 2, e500⟩])) o →
      ∃ rep, o = .routed (.fail (.exhausted 2 e500) rep)) ∧
    (∀ o, S (.route (wqA "w" w111 r [⟨wId 2, e500⟩])) o →
      ∃ rep, o = .routed (.fail (.exhausted 1 e500) rep)) ∧
    (∀ o, S (.route (wqA "wr" w111 r [⟨wId 2, eBad⟩])) o →
      ∃ rep, o = .routed (.fail (.exhausted 1 eBad) rep)) ∧
    (∀ o, S (.route (wqA "wr" w111 r [⟨wId 2, e500⟩, ⟨wId 2, eRL⟩])) o →
      ∃ t st, o = .routed (.next (wId 2) t st) ∧
        t.deployment = (if r % two32 < two31 then wId 0 else wId 1))

/-- Checked on fixed cases: listed weights, failures and random numbers (a few parts for every
random number). The numbers are split over the targets still open, in proportion to their weights,
and a single one left takes them all. When all have failed the request is exhausted, or inside a
fallback the next option is taken. A weighted choice inside a weighted choice follows the same
rule. -/
def WeightedFailExamples (S : Forma.System Input Obs) : Prop :=
  -- weights 1,1,1, third failed: the first two halves
  (∀ r, r < 12 → Picks S (wq "w" w3f r) (wId 0)) ∧
  Picks S (wq "w" w3f 1431655770) (wId 0) ∧ Picks S (wq "w" w3f r04) (wId 0) ∧
  Picks S (wq "w" w3f (two31 - 1)) (wId 0) ∧ Picks S (wq "w" w3f two31) (wId 1) ∧
  Picks S (wq "w" w3f r06) (wId 1) ∧ Picks S (wq "w" w3f rMax) (wId 1) ∧
  Picks S (wq "w" w3f (two32 + 5)) (wId 0) ∧ Picks S (wq "w" w3f (two32 + two31)) (wId 1) ∧
  Picks S (wq "wt" w3f r04) (wId 0) ∧ Picks S (wq "wc" w3f r04) (wId 0) ∧
  Picks S (wq "nest" w3f r04) (wId 0) ∧ Picks S (wq "nest" w3f rMax) (wId 1) ∧
  -- the same with an overload as the failure
  Picks S (wq "w" [(ratN 1, 0), (ratN 1, 0), (ratN 1, 3)] r04) (wId 0) ∧
  Picks S (wq "w" [(ratN 1, 0), (ratN 1, 0), (ratN 1, 3)] two31) (wId 1) ∧
  -- weights 1,1,1, second failed: w0 and w2 by halves
  Picks S (wq "w" [(ratN 1, 0), (ratN 1, 2), (ratN 1, 0)] r04) (wId 0) ∧
  Picks S (wq "w" [(ratN 1, 0), (ratN 1, 2), (ratN 1, 0)] (two31 - 1)) (wId 0) ∧
  Picks S (wq "w" [(ratN 1, 0), (ratN 1, 2), (ratN 1, 0)] two31) (wId 2) ∧
  Picks S (wq "w" [(ratN 1, 0), (ratN 1, 2), (ratN 1, 0)] r06) (wId 2) ∧
  -- weights 1,1,1, first failed: w1 and w2 by halves
  Picks S (wq "w" [(ratN 1, 2), (ratN 1, 0), (ratN 1, 0)] 0) (wId 1) ∧
  Picks S (wq "w" [(ratN 1, 2), (ratN 1, 0), (ratN 1, 0)] r04) (wId 1) ∧
  Picks S (wq "w" [(ratN 1, 2), (ratN 1, 0), (ratN 1, 0)] r06) (wId 2) ∧
  -- weights 1,2,1, third failed: 1/3, 2/3
  Picks S (wq "w" [(ratN 1, 0), (ratN 2, 0), (ratN 1, 2)] 0) (wId 0) ∧
  Picks S (wq "w" [(ratN 1, 0), (ratN 2, 0), (ratN 1, 2)] r03) (wId 0) ∧
  Picks S (wq "w" [(ratN 1, 0), (ratN 2, 0), (ratN 1, 2)] 1431655765) (wId 0) ∧
  Picks S (wq "w" [(ratN 1, 0), (ratN 2, 0), (ratN 1, 2)] 1431655766) (wId 1) ∧
  Picks S (wq "w" [(ratN 1, 0), (ratN 2, 0), (ratN 1, 2)] rMax) (wId 1) ∧
  -- weights 1,2,1, first failed: 2/3, 1/3
  Picks S (wq "w" [(ratN 1, 2), (ratN 2, 0), (ratN 1, 0)] 2863311530) (wId 1) ∧
  Picks S (wq "w" [(ratN 1, 2), (ratN 2, 0), (ratN 1, 0)] 2863311531) (wId 2) ∧
  -- fractional weights 1/3, 2/3, 1, third failed: 1/3, 2/3
  Picks S (wq "w" [(rat 1 3, 0), (rat 2 3, 0), (ratN 1, 2)] 1431655765) (wId 0) ∧
  Picks S (wq "w" [(rat 1 3, 0), (rat 2 3, 0), (ratN 1, 2)] 1431655766) (wId 1) ∧
  -- all but one failed: that one, whatever r and whatever order the failures came in
  (∀ r, Picks S (wq "w" [(ratN 1, 2), (ratN 1, 0), (ratN 1, 2)] r) (wId 1)) ∧
  (∀ r, Picks S (wqA "w" [(ratN 1, 2), (ratN 1, 0), (ratN 1, 2)] r [⟨wId 2, eRL⟩, ⟨wId 0, eRL⟩])
    (wId 1)) ∧
  -- paused and failed together: weights 1,1,1,1, w0 paused, w3 failed: w1, w2 by halves
  Picks S (wq "w" [(ratN 1, 1), (ratN 1, 0), (ratN 1, 0), (ratN 1, 2)] r04) (wId 1) ∧
  Picks S (wq "w" [(ratN 1, 1), (ratN 1, 0), (ratN 1, 0), (ratN 1, 2)] two31) (wId 2) ∧
  -- all failed: exhausted, with the count and the last error; in a fallback, the next option
  (∀ r o, S (.route (wq "w" wAllF r)) o → ∃ rep, o = .routed (.fail (.exhausted 3 eRL) rep)) ∧
  (∀ r o, S (.route (wq "nest" wAllF r)) o →
    ∃ t st, o = .routed (.next (wId 2) t st) ∧ t.deployment = spare) ∧
  -- a weighted choice inside a weighted choice: a failed child of the outer one is removed; a
  -- child that may still reach a deployment keeps its weight
  Picks S (vq [(ratN 1, 0), (ratN 1, 0), (ratN 1, 2)] r04) (wId 0) ∧
  Picks S (vq [(ratN 1, 0), (ratN 1, 0), (ratN 1, 2)] r06) (wId 1) ∧
  Picks S (vq [(ratN 1, 2), (ratN 1, 0), (ratN 1, 0)] r04) (wId 1) ∧
  Picks S (vq [(ratN 1, 2), (ratN 1, 0), (ratN 1, 0)] r06) (wId 2)

/-- Without failures, weights 1,1,1 split at 2^32/3 and 2·2^32/3; a paused target's share is split
over the rest; weights 1,2 split at 2^32/3; nested weights rescale r. -/
def WeightedExamples_weighted (S : Forma.System Input Obs) : Prop :=
  (∀ r, r < 12 → Picks S (wq "w" w111 r) (wId 0)) ∧
  Picks S (wq "w" w111 1431655760) (wId 0) ∧ Picks S (wq "w" w111 1431655770) (wId 1) ∧
  Picks S (wq "w" w111 two31) (wId 1) ∧
  Picks S (wq "w" w111 2863311525) (wId 1) ∧ Picks S (wq "w" w111 2863311540) (wId 2) ∧
  Picks S (wq "w" w111 rMax) (wId 2) ∧ Picks S (wq "w" w111 (two32 + 5)) (wId 0) ∧
  Picks S (wq "w" [(ratN 1, 1), (ratN 1, 0), (ratN 1, 0)] 2147483640) (wId 1) ∧
  Picks S (wq "w" [(ratN 1, 1), (ratN 1, 0), (ratN 1, 0)] 2147483656) (wId 2) ∧
  Picks S (wq "w" [(ratN 1, 0), (ratN 2, 0)] 1431655760) (wId 0) ∧
  Picks S (wq "w" [(ratN 1, 0), (ratN 2, 0)] 1431655770) (wId 1) ∧
  Picks S (wq "w" [(rat 7 2, 0)] 0) (wId 0) ∧ Picks S (wq "w" [(rat 7 2, 0)] rMax) (wId 0) ∧
  Picks S (vq w111 r02) (wId 0) ∧ Picks S (vq w111 r03) (wId 1) ∧ Picks S (vq w111 r06) (wId 2)

/-- The decision of `admit` for an admitted request is the one `route` gives for the same question.
Stated for any list of weights on the five routes of `routesW`, which have no budget guard. -/
def AdmitFollows (S : Forma.System Input Obs) : Prop :=
  ∀ ws r b u d wins, ∀ route ∈ ["w", "wt", "wc", "wr", "nest"],
    S (.admit (wq route ws r) b) (.admitted u d wins) → S (.route (wq route ws r)) (.routed d)

/-- A config with the routes of `routesW` and positive weights loads. Through any handle that `load`
answered, `routeH` and `admitH` answer what `route` and `admit` answer. One fixed case: with the
last of three equal targets failed, `routeH` moves on to the first one for the random number ⌊0.4 ·
2^32⌋. -/
def HandleFollows (S : Forma.System Input Obs) : Prop :=
  (∀ ws, ws ≠ [] → WellFormed ws → ∃ h, S (.load (cfgW_weighted ws) none) (.loaded h)) ∧
  (∀ c b h, S (.load c b) (.loaded h) →
    (∀ a o, S (.routeH h a) o ↔ S (.route (queryOf c a)) o) ∧
    (∀ bl, b = some bl → ∀ a ba o, S (.admitH h a ba) o ↔ S (.admit (queryOf c a) (billingOf bl ba)) o)) ∧
  (∀ h, S (.load (cfgW_weighted w3f) none) (.loaded h) → ∀ o, S (.routeH h (askOf (wq "w" w3f r04))) o →
    ∃ t st, o = .routed (.next (wId 2) t st) ∧ t.deployment = wId 0)

/-! ## Laws: the sums of a merge -/

/-- The zero ratio in lowest terms. -/
def zr : Ratio := ⟨0, 1⟩

/-- The zero token counts. -/
def zt : UsageRecord := ⟨0, 0, 0, 0, 0⟩

/-- The zero sums: what a report of no rows totals. -/
def zeroSums : Spec.ReportSums := ⟨0, zt, zr, []⟩

/-- The empty report answer. -/
def emptyPart : ReportPart := ⟨[], zeroSums⟩

def usd (c : Ratio) : UnitCharge := ⟨BillingUnit.usd, c⟩

def rsum_units (xs : List Ratio) : Ratio := xs.foldl radd zr

/-- Same value. -/
def rEq (a b : Ratio) : Prop := a.num * b.den = b.num * a.den

/-- In lowest terms, with a positive denominator. -/
def lowest_units (r : Ratio) : Prop := 0 < r.den ∧ Nat.gcd r.num r.den = 1

def unitRank_units : BillingUnit → Nat
  | BillingUnit.usd => 0
  | BillingUnit.credits _ => 1
  | BillingUnit.tokens => 2
  | BillingUnit.requests => 3

/-- The order `report` gives units: usd, credits by ascending rate, tokens, requests (strict). -/
def unitLt_units (a b : BillingUnit) : Prop :=
  match a, b with
  | BillingUnit.credits r, BillingUnit.credits s => r.num * s.den < s.num * r.den
  | _, _ => unitRank_units a < unitRank_units b

/-- One unit: the same kind, credits of the same rate by value. -/
def sameUnit_units (a b : BillingUnit) : Bool :=
  match a, b with
  | BillingUnit.credits r, BillingUnit.credits s => r.num * s.den == s.num * r.den
  | _, _ => unitRank_units a == unitRank_units b

def unitLowest : BillingUnit → Prop
  | BillingUnit.credits r => lowest_units r
  | _ => True

def natSum (f : Spec.ReportSums → Nat) (xs : List Spec.ReportSums) : Nat :=
  (xs.map f).foldl (fun a b => a + b) 0

/-- `out` is the exact sum of `xs`: counts added, cost added exactly and written in lowest terms. -/
def CountsOf (xs : List Spec.ReportSums) (out : Spec.ReportSums) : Prop :=
  out.requests = natSum (fun s => s.requests) xs ∧
  out.tokens.input = natSum (fun s => s.tokens.input) xs ∧
  out.tokens.cacheRead = natSum (fun s => s.tokens.cacheRead) xs ∧
  out.tokens.cacheWrite = natSum (fun s => s.tokens.cacheWrite) xs ∧
  out.tokens.output = natSum (fun s => s.tokens.output) xs ∧
  out.tokens.reasoning = natSum (fun s => s.tokens.reasoning) xs ∧
  lowest_units out.cost ∧ rEq out.cost (rsum_units (xs.map (fun s => s.cost)))

/-- The charges of `out` are those of `xs` added per unit: one entry per unit present, strictly in
unit order (so never two of one unit), each the exact sum of exactly that unit's entries, in lowest
terms with its rate in lowest terms; no unit lost, none invented. -/
def ChargesOf (xs : List Spec.ReportSums) (out : Spec.ReportSums) : Prop :=
  List.Pairwise (fun a b => unitLt_units a.unit b.unit) out.charges ∧
  (∀ c ∈ out.charges, lowest_units c.charge ∧ unitLowest c.unit ∧
    rEq c.charge (rsum_units (((xs.flatMap (fun s => s.charges)).filter
      (fun d => sameUnit_units d.unit c.unit)).map (fun d => d.charge)))) ∧
  (∀ d ∈ xs.flatMap (fun s => s.charges), ∃ c ∈ out.charges, sameUnit_units d.unit c.unit = true) ∧
  (∀ c ∈ out.charges, ∃ d ∈ xs.flatMap (fun s => s.charges), sameUnit_units d.unit c.unit = true)

/-- The sums of every input group with key `k`. -/
def keySums (ps : List ReportPart) (k : Option String) : List Spec.ReportSums :=
  ((ps.flatMap (fun p => p.groups)).filter (fun g => decide (g.key = k))).map (fun g => g.sums)

def unitZero : BillingUnit → Bool
  | BillingUnit.credits r => r.den == 0
  | _ => false

def chargesZero (pre : String) : Nat → List UnitCharge → Option String
  | _, [] => none
  | j, c :: cs =>
    if c.charge.den = 0 then some (pre ++ ".charges[" ++ toString j ++ "].charge")
    else if unitZero c.unit then some (pre ++ ".charges[" ++ toString j ++ "].unit")
    else chargesZero pre (j + 1) cs

def sumsZero (pre : String) (s : Spec.ReportSums) : Option String :=
  if s.cost.den = 0 then some (pre ++ ".cost") else chargesZero pre 0 s.charges

def groupsZero (i : Nat) : Nat → List ReportGroup → Option String
  | _, [] => none
  | j, g :: gs =>
    match sumsZero ("parts[" ++ toString i ++ "].groups[" ++ toString j ++ "].sums") g.sums with
    | some p => some p
    | none => groupsZero i (j + 1) gs

def partsZero : Nat → List ReportPart → Option String
  | _, [] => none
  | i, p :: ps =>
    match groupsZero i 0 p.groups with
    | some e => some e
    | none =>
      match sumsZero ("parts[" ++ toString i ++ "].total") p.total with
      | some e => some e
      | none => partsZero (i + 1) ps

/-- `reportMerge` has at most one answer for an input. -/
def MergeDeterministic (S : Forma.System Input Obs) : Prop :=
  ∀ ps o o', S (Input.reportMerge ps) o → S (Input.reportMerge ps) o' → o = o'

/-- `reportMerge` has an answer for every input. -/
def MergeTotal (S : Forma.System Input Obs) : Prop :=
  ∀ ps, ∃ o, S (Input.reportMerge ps) o

/-- A zero denominator gives its error, naming the first; none gives a report. -/
def MergeZeroDen_units (S : Forma.System Input Obs) : Prop :=
  (∀ ps p, partsZero 0 ps = some p →
    S (Input.reportMerge ps) (Obs.ledgerError (LedgerError.zeroDenominator p))) ∧
  (∀ ps o, partsZero 0 ps = none → S (Input.reportMerge ps) o → ∃ g t, o = Obs.reported g t)

/-- The keys of a merge are exactly the keys of the parts, ascending and distinct. The counts and
the cost of each group, and of the total, are the exact sums over the parts. -/
def MergeSums (S : Forma.System Input Obs) : Prop :=
  ∀ ps gs t, S (Input.reportMerge ps) (Obs.reported gs t) →
    List.Pairwise (fun a b => keyLt a.key b.key) gs ∧
    (∀ k, (∃ g ∈ gs, g.key = k) ↔ (∃ p ∈ ps, ∃ g ∈ p.groups, g.key = k)) ∧
    (∀ g ∈ gs, CountsOf (keySums ps g.key) g.sums) ∧
    CountsOf (ps.map (fun p => p.total)) t

/-- A merge adds the charges of each unit and never mixes units, in every group and in the total. -/
def MergeUnits (S : Forma.System Input Obs) : Prop :=
  ∀ ps gs t, S (Input.reportMerge ps) (Obs.reported gs t) →
    (∀ g ∈ gs, ChargesOf (keySums ps g.key) g.sums) ∧ ChargesOf (ps.map (fun p => p.total)) t

/-- The merge of the reports of chunks of rows is the report of all the rows, in any order and any
partition. -/
def MergeIsConcat_units (S : Forma.System Input Obs) : Prop :=
  ∀ (chunks : List (List LedgerRecord)) (parts : List ReportPart) (rows : List LedgerRecord)
    (start stop : Nat) (grouping : Grouping) (o : Obs),
    chunks.length = parts.length →
    (∀ cp ∈ chunks.zip parts,
      S (Input.report cp.1 start stop grouping) (Obs.reported cp.2.groups cp.2.total)) →
    rows.Perm chunks.flatten →
    S (Input.report rows start stop grouping) o →
    S (Input.reportMerge parts) o

/-- Merging some parts first, and then the rest with that answer, gives a report exactly when
merging them all gives it. -/
def MergeAssoc (S : Forma.System Input Obs) : Prop :=
  ∀ ps qs g t gs' t', S (Input.reportMerge ps) (Obs.reported g t) →
    (S (Input.reportMerge (⟨g, t⟩ :: qs)) (Obs.reported gs' t') ↔
      S (Input.reportMerge (ps ++ qs)) (Obs.reported gs' t'))

/-- The order of the parts changes no report. -/
def MergeComm_units (S : Forma.System Input Obs) : Prop :=
  ∀ ps qs g t, ps.Perm qs → S (Input.reportMerge ps) (Obs.reported g t) →
    S (Input.reportMerge qs) (Obs.reported g t)

/-- The empty report adds nothing; nothing merges to it; a report merged alone is itself. -/
def MergeUnit_units (S : Forma.System Input Obs) : Prop :=
  S (Input.reportMerge []) (Obs.reported [] zeroSums) ∧
  (∀ ps o, S (Input.reportMerge (ps ++ [emptyPart])) o ↔ S (Input.reportMerge ps) o) ∧
  (∀ ps g t, S (Input.reportMerge (emptyPart :: ps)) (Obs.reported g t) ↔
    S (Input.reportMerge ps) (Obs.reported g t)) ∧
  (∀ rows start stop grouping g t,
    S (Input.report rows start stop grouping) (Obs.reported g t) →
    S (Input.reportMerge [⟨g, t⟩]) (Obs.reported g t))

/-! ## Laws: `report` and `reportMerge` answer everything, denominators 0, copies, order of the
parts -/

/-- Sums of rows. -/
def sums_ordering (n : Nat) (u : UsageRecord) (cost : Ratio) (charges : List UnitCharge) : Spec.ReportSums :=
  { requests := n, tokens := u, cost := cost, charges := charges }

/-- The row's amounts all have a denominator other than 0: cost, charge, credits rate. -/
def GoodRow (r : LedgerRecord) : Prop :=
  r.record.cost.den ≠ 0 ∧ r.record.charge.den ≠ 0 ∧
    ∀ q, r.record.unit = BillingUnit.credits q → q.den ≠ 0

/-- The sums' amounts all have a denominator other than 0. -/
def GoodSums (s : Spec.ReportSums) : Prop :=
  s.cost.den ≠ 0 ∧ ∀ c ∈ s.charges, c.charge.den ≠ 0 ∧
    ∀ q, c.unit = BillingUnit.credits q → q.den ≠ 0

/-- Every amount of the part has a denominator other than 0. -/
def GoodPart (p : ReportPart) : Prop :=
  GoodSums p.total ∧ ∀ g ∈ p.groups, GoodSums g.sums

/-- A row is in the period `[start, stop)`. -/
def InPeriod (start stop : Nat) (r : LedgerRecord) : Prop := start ≤ r.time ∧ r.time < stop

/-- Key order of a report: the missing key first, then `String`'s `<`. -/
def KeyLt : Option String → Option String → Prop
  | none, some _ => True
  | some a, some b => a < b
  | _, _ => False

/-- Token counts times `n`. -/
def scaleTk (n : Nat) (u : UsageRecord) : UsageRecord :=
  { input := n * u.input, cacheRead := n * u.cacheRead, cacheWrite := n * u.cacheWrite,
    output := n * u.output, reasoning := n * u.reasoning }

/-- The requests of a list of groups, summed. -/
def groupRequests (gs : List ReportGroup) : Nat := (gs.map fun g => g.sums.requests).sum

/-- An answer is a report. -/
def IsReported (o : Obs) : Prop := ∃ gs t, o = Obs.reported gs t

/-- An answer is the error of a denominator 0. -/
def IsZeroDen (o : Obs) : Prop := ∃ p, o = Obs.ledgerError (LedgerError.zeroDenominator p)

/-- `report` has one answer for each input. -/
def ReportDeterministic_ordering (S : Forma.System Input Obs) : Prop :=
  ∀ rows start stop g o o', S (Input.report rows start stop g) o →
    S (Input.report rows start stop g) o' → o = o'

/-- `report` answers every input, of any size, with a report or a `zeroDenominator` error, and with
a report when no amount of its rows has a denominator 0. -/
def ReportAnswers (S : Forma.System Input Obs) : Prop :=
  ∀ rows start stop g,
    (∃ o, S (Input.report rows start stop g) o) ∧
    (∀ o, S (Input.report rows start stop g) o → IsReported o ∨ IsZeroDen o) ∧
    ((∀ r ∈ rows, GoodRow r) → ∀ o, S (Input.report rows start stop g) o → IsReported o)

/-- `reportMerge` answers every list of parts, of any length, with a report or a `zeroDenominator`
error, and with a report when no amount of the parts has a denominator 0. -/
def MergeAnswers (S : Forma.System Input Obs) : Prop :=
  ∀ ps,
    (∃ o, S (Input.reportMerge ps) o) ∧
    (∀ o, S (Input.reportMerge ps) o → IsReported o ∨ IsZeroDen o) ∧
    ((∀ p ∈ ps, GoodPart p) → ∀ o, S (Input.reportMerge ps) o → IsReported o)

/-- A row of the period whose cost has denominator 0 makes `report` answer a `zeroDenominator`
error. -/
def ReportZeroDen (S : Forma.System Input Obs) : Prop :=
  ∀ rows start stop g r, r ∈ rows → InPeriod start stop r → r.record.cost.den = 0 →
    ∀ o, S (Input.report rows start stop g) o → IsZeroDen o

/-- A part whose total cost has denominator 0 makes `reportMerge` an error. -/
def MergeZeroDen_ordering (S : Forma.System Input Obs) : Prop :=
  ∀ ps p, p ∈ ps → p.total.cost.den = 0 → ∀ o, S (Input.reportMerge ps) o → IsZeroDen o

/-- A report counts every row of the period once: the total's requests are the rows of the
period, the groups' requests add up to it, no group is empty, keys strictly ascend. -/
def ReportCounts_ordering (S : Forma.System Input Obs) : Prop :=
  ∀ rows start stop g gs t, S (Input.report rows start stop g) (Obs.reported gs t) →
    t.requests = (rows.filter fun r => decide (start ≤ r.time ∧ r.time < stop)).length ∧
    groupRequests gs = t.requests ∧
    (∀ x ∈ gs, 0 < x.sums.requests) ∧
    List.Pairwise (fun a b => KeyLt a.key b.key) gs

/-- The report of `n` copies of one row of the period, a row without a denominator 0, has `n`
requests, `n` times the row's tokens and cost, and one group (none for `n = 0`) whose sums are the
total. -/
def ReportReplicate (S : Forma.System Input Obs) : Prop :=
  ∀ r n start stop g gs t, GoodRow r → InPeriod start stop r →
    S (Input.report (List.replicate n r) start stop g) (Obs.reported gs t) →
    t.requests = n ∧ t.tokens = scaleTk n r.record.metered.tokens ∧
    t.cost.num * r.record.cost.den = n * r.record.cost.num * t.cost.den ∧ t.cost.den ≠ 0 ∧
    gs.length = min n 1 ∧ ∀ x ∈ gs, x.sums = t

/-- The order of well-formed rows changes no answer of `report`. -/
def ReportOrderFree_ordering (S : Forma.System Input Obs) : Prop :=
  ∀ rows rows' start stop g o o', List.Perm rows rows' → (∀ r ∈ rows, GoodRow r) →
    S (Input.report rows start stop g) o → S (Input.report rows' start stop g) o' → o = o'

/-- A merge counts every part once: the requests and the input and output tokens of its total are
the sums over the parts' totals, and its groups' requests add up to those of the parts' groups. The
keys ascend strictly. The other token counts are in `MergeSums`. -/
def MergeCounts (S : Forma.System Input Obs) : Prop :=
  ∀ ps gs t, S (Input.reportMerge ps) (Obs.reported gs t) →
    t.requests = (ps.map fun p => p.total.requests).sum ∧
    t.tokens.input = (ps.map fun p => p.total.tokens.input).sum ∧
    t.tokens.output = (ps.map fun p => p.total.tokens.output).sum ∧
    groupRequests gs = (ps.map fun p => groupRequests p.groups).sum ∧
    List.Pairwise (fun a b => KeyLt a.key b.key) gs

/-- The order of the parts changes no answer of `reportMerge`. Stated for parts without a
denominator 0. -/
def MergeOrderFree (S : Forma.System Input Obs) : Prop :=
  ∀ ps ps' o o', List.Perm ps ps' → (∀ p ∈ ps, GoodPart p) →
    S (Input.reportMerge ps) o → S (Input.reportMerge ps') o' → o = o'

/-- Splitting rows into any number of chunks and merging the chunks' reports answers what the
report of all the rows answers. -/
def MergeIsConcat_ordering (S : Forma.System Input Obs) : Prop :=
  ∀ (chunks : List (List LedgerRecord)) (ps : List ReportPart) start stop g o,
    chunks.length = ps.length →
    (∀ cp ∈ chunks.zip ps,
      S (Input.report cp.1 start stop g) (Obs.reported cp.2.groups cp.2.total)) →
    S (Input.report chunks.flatten start stop g) o → S (Input.reportMerge ps) o

/-! ## Laws: one answer per input, shape and order of reports and merges, empty and single ones -/

/-- The sums of no row. -/
def zero_counting : Spec.ReportSums := ⟨0, ⟨0, 0, 0, 0, 0⟩, ⟨0, 1⟩, []⟩

/-- The rows of the period `[start, stop)`. -/
def inPeriod_counting (rows : List LedgerRecord) (start stop : Nat) : List LedgerRecord :=
  rows.filter (fun r => decide (start ≤ r.time) && decide (r.time < stop))

/-- The handle an input carries, if any: the fourteen commands through a handle. -/
def handleOf : Input → Option Handle
  | Input.routeH h _ => some h
  | Input.admitH h _ _ => some h
  | Input.chargeH h _ => some h
  | Input.ledgerStepH h _ _ _ => some h
  | Input.usageViewH h _ _ _ _ => some h
  | Input.chatRoutedH h _ _ => some h
  | Input.replyRoutedH h _ _ _ _ _ => some h
  | Input.usageH h _ _ => some h
  | Input.explainH h _ _ => some h
  | Input.embeddingsRoutedH h _ _ => some h
  | Input.routeEmbeddingsH h _ => some h
  | Input.admitEmbeddingsH h _ _ => some h
  | Input.dialectOfH h _ => some h
  | Input.chargeAnswerH h _ => some h
  | _ => none

/-- An input without a handle, or with a handle that `load` answered, has at most one answer. -/
def Deterministic (S : Forma.System Input Obs) : Prop :=
  ∀ i o o', (∀ h, handleOf i = some h → ∃ c b, S (Input.load c b) (Obs.loaded h)) →
    S i o → S i o' → o = o'

/-- `report` answers a report or a `zeroDenominator` error, and nothing else. -/
def ReportShape (S : Forma.System Input Obs) : Prop :=
  ∀ rows start stop g o, S (Input.report rows start stop g) o →
    (∃ gs t, o = Obs.reported gs t) ∨ ∃ p, o = Obs.ledgerError (LedgerError.zeroDenominator p)

/-- `reportMerge` answers a report or a `zeroDenominator` error, and nothing else. -/
def MergeShape (S : Forma.System Input Obs) : Prop :=
  ∀ parts o, S (Input.reportMerge parts) o →
    (∃ gs t, o = Obs.reported gs t) ∨ ∃ p, o = Obs.ledgerError (LedgerError.zeroDenominator p)

/-- The report of no row has no group and the zero total, whatever the period and the grouping. -/
def ReportNothing (S : Forma.System Input Obs) : Prop :=
  ∀ start stop g, S (Input.report [] start stop g) (Obs.reported [] zero_counting)

/-- The merge of no part has no group and the zero total. -/
def MergeNothing (S : Forma.System Input Obs) : Prop :=
  S (Input.reportMerge []) (Obs.reported [] zero_counting)

/-- The groups of a report ascend strictly by key, so no key comes twice. -/
def ReportOrdered (S : Forma.System Input Obs) : Prop :=
  ∀ rows start stop g gs t, S (Input.report rows start stop g) (Obs.reported gs t) →
    gs.Pairwise (fun a b => keyLt a.key b.key)

/-- The groups of a merge ascend strictly by key, so no key comes twice. -/
def MergeOrdered (S : Forma.System Input Obs) : Prop :=
  ∀ parts gs t, S (Input.reportMerge parts) (Obs.reported gs t) →
    gs.Pairwise (fun a b => keyLt a.key b.key)

/-- Nothing lost or doubled: the total counts the rows of the period, and the groups share them. -/
def ReportCounts_counting (S : Forma.System Input Obs) : Prop :=
  ∀ rows start stop g gs t, S (Input.report rows start stop g) (Obs.reported gs t) →
    t.requests = (inPeriod_counting rows start stop).length ∧
    (gs.map (fun x => x.sums.requests)).foldr (· + ·) 0 = t.requests ∧
    ∀ x ∈ gs, 0 < x.sums.requests

/-- Two blocks of rows swapped give the same report. -/
def ReportOrderFree_counting (S : Forma.System Input Obs) : Prop :=
  ∀ r1 r2 start stop g gs t, S (Input.report (r1 ++ r2) start stop g) (Obs.reported gs t) →
    S (Input.report (r2 ++ r1) start stop g) (Obs.reported gs t)

/-- Two blocks of parts swapped give the same report. -/
def MergeComm_counting (S : Forma.System Input Obs) : Prop :=
  ∀ ps qs gs t, S (Input.reportMerge (ps ++ qs)) (Obs.reported gs t) →
    S (Input.reportMerge (qs ++ ps)) (Obs.reported gs t)

/-- The merge of one report answer is that answer. -/
def MergeUnit_counting (S : Forma.System Input Obs) : Prop :=
  ∀ rows start stop g gs t, S (Input.report rows start stop g) (Obs.reported gs t) →
    S (Input.reportMerge [⟨gs, t⟩]) (Obs.reported gs t)

/-- The merge of the reports of two chunks is the report of both. -/
def MergeIsConcat_counting (S : Forma.System Input Obs) : Prop :=
  ∀ r1 r2 start stop g g1 t1 g2 t2 o,
    S (Input.report r1 start stop g) (Obs.reported g1 t1) →
    S (Input.report r2 start stop g) (Obs.reported g2 t2) →
    S (Input.report (r1 ++ r2) start stop g) o →
    S (Input.reportMerge [⟨g1, t1⟩, ⟨g2, t2⟩]) o

/-- The report of a single row of the period whose cost, and nothing else, has denominator 0 is an
error that names `rows[0].record.cost`. -/
def ReportZeroCost (S : Forma.System Input Obs) : Prop :=
  ∀ (r : ChargeRecord) time start stop g, r.cost.den = 0 → r.charge.den ≠ 0 →
    (∀ q, r.unit = BillingUnit.credits q → q.den ≠ 0) → start ≤ time → time < stop →
    S (Input.report [⟨r, time⟩] start stop g)
      (Obs.ledgerError (LedgerError.zeroDenominator "rows[0].record.cost"))

/-- The merge of a single part without groups whose total has a cost of denominator 0 is an error
that names `parts[0].total.cost`. -/
def MergeZeroCost (S : Forma.System Input Obs) : Prop :=
  ∀ t : Spec.ReportSums, t.cost.den = 0 →
    S (Input.reportMerge [⟨[], t⟩])
      (Obs.ledgerError (LedgerError.zeroDenominator "parts[0].total.cost"))

/-! ## Laws that join several statements -/

/-- Not `usage_invalid` of `usage`, and, where the answer is a usage record, input 0. -/
def readsZero : Obs → Bool
  | Obs.usage u _ _ => u.input == 0
  | Obs.usageError (UsageError.invalid _) => false
  | _ => true

/-- Not `usage_invalid` of `charge`, and, where the answer is a charge record, metered input 0. -/
def chargedZero : Obs → Bool
  | Obs.charged r => r.metered.tokens.input == 0
  | Obs.chargeError (ChargeError.usage (UsageError.invalid _)) => false
  | _ => true

/-- `UsageEveryModule` for every count: one answer for each of the nine deployments of the example
config, if that answer with counts 10 and 5 is read with input 10. A count that is present and not a
whole number below 2^53, as input or output, is `usage_invalid`, for `usage` and for `charge`. A
`null` count is never `usage_invalid`, and a `null` input with output 0 is read and charged as 0
where a usage is read at all. A whole number `n` below 2^53 as input (output 0), written `n * 10^e`
with exponent `e`, is read and charged as `n`. -/
def BadCount (S : Forma.System Input Obs) : Prop :=
  ∀ dm ∈ moduleAnswers,
    Answers S (Input.usage c0 dm.1 (NativeResponse.body (dm.2 (num 10) (num 5) (num 15))))
      (inputIs 10) →
      (∀ x, invalidCount x →
        Answers S (Input.usage c0 dm.1 (NativeResponse.body (dm.2 x (num 5) (num 15))))
          isInvalid ∧
        Answers S (Input.usage c0 dm.1 (NativeResponse.body (dm.2 (num 10) x (num 15))))
          isInvalid ∧
        Answers S (Input.charge c0 b0 (qOn dm.1 (NativeResponse.body (dm.2 x (num 5) (num 15)))))
          isChargeInvalid ∧
        Answers S (Input.charge c0 b0 (qOn dm.1 (NativeResponse.body (dm.2 (num 10) x (num 15)))))
          isChargeInvalid) ∧
      (Answers S (Input.usage c0 dm.1 (NativeResponse.body (dm.2 Json.null (num 5) (num 15))))
          (fun o => !isInvalid o) ∧
        Answers S (Input.usage c0 dm.1 (NativeResponse.body (dm.2 (num 10) Json.null (num 15))))
          (fun o => !isInvalid o) ∧
        Answers S (Input.charge c0 b0 (qOn dm.1 (NativeResponse.body (dm.2 Json.null (num 5) (num 15)))))
          (fun o => !isChargeInvalid o) ∧
        Answers S (Input.charge c0 b0 (qOn dm.1 (NativeResponse.body (dm.2 (num 10) Json.null (num 15)))))
          (fun o => !isChargeInvalid o) ∧
        Answers S (Input.usage c0 dm.1 (NativeResponse.body (dm.2 Json.null (num 0) (num 0))))
          readsZero ∧
        Answers S (Input.charge c0 b0 (qOn dm.1 (NativeResponse.body (dm.2 Json.null (num 0) (num 0)))))
          chargedZero) ∧
      (∀ n e, n < 2 ^ 53 →
        Answers S (Input.usage c0 dm.1 (NativeResponse.body
            (dm.2 (Json.num (Int.ofNat (n * 10 ^ e)) e) (num 0) (num n)))) (inputIs n) ∧
        Answers S (Input.charge c0 b0 (qOn dm.1 (NativeResponse.body
            (dm.2 (Json.num (Int.ofNat (n * 10 ^ e)) e) (num 0) (num n))))) (chargedInput n))

/-- `report` has at most one answer for an input, and a report stays the same when the rows come in
another order. -/
def ReportDeterministic (S : Forma.System Input Obs) : Prop :=
  ReportDeterministic_handles S ∧ ReportDeterministic_ordering S

/-- Merging the reports of chunks of rows, all for one period and grouping, answers what the report
of all the rows answers. The rows may be split in any way and come in any order. -/
def MergeIsConcat (S : Forma.System Input Obs) : Prop :=
  MergeIsConcat_units S ∧ MergeIsConcat_ordering S ∧ MergeIsConcat_counting S

/-- The report of a merge does not depend on the order of the parts. -/
def MergeComm (S : Forma.System Input Obs) : Prop :=
  MergeComm_units S ∧ MergeComm_counting S

/-- The merge of nothing is the empty report, an empty part first or last changes no report, and a
report merged alone stays as it is. -/
def MergeUnit (S : Forma.System Input Obs) : Prop :=
  MergeUnit_units S ∧ MergeUnit_counting S

/-- Checked on fixed cases: listed weights and random numbers, some with a target paused or already
tried. The random number, taken mod 2^32, falls into the weight intervals of the open targets, in
order: weights 1, 1, 1 split at 2^32/3 and 2·2^32/3, weights 1, 2 at 2^32/3. -/
def WeightedExamples (S : Forma.System Input Obs) : Prop :=
  WeightedExamples_021 S ∧ WeightedExamples_weighted S

/-- A report counts every row of the period once: the requests of its total are the rows of the
period, and the groups' requests add up to them. No group is empty, and the keys ascend strictly. -/
def ReportCounts (S : Forma.System Input Obs) : Prop :=
  ReportCounts_ordering S ∧ ReportCounts_counting S

/-- The order of the rows changes no report. Stated for any order of rows without a denominator 0,
and for two blocks of rows swapped when the answer is a report. -/
def ReportOrderFree (S : Forma.System Input Obs) : Prop :=
  ReportOrderFree_ordering S ∧ ReportOrderFree_counting S

/-- A denominator 0 in the parts makes `reportMerge` answer a `zeroDenominator` error that names the
first one (`partsZero`). Without one the answer is a report. -/
def MergeZeroDen (S : Forma.System Input Obs) : Prop :=
  MergeZeroDen_units S ∧ MergeZeroDen_ordering S

/-! ## Laws: a stream session reads back what it showed -/

/-- `e` is the malformed error of a stream: its message or the gateway rule it names says
`malText`. -/
def isMalErr (e : NeutralError) : Bool :=
  occurs malText e.message ||
    (match e.origin with
     | .gateway r => occurs malText r
     | .provider _ => false)

/-- An answer of `decodeStream` that is the malformed error. -/
def malObs : Spec.Obs → Bool
  | .error e => isMalErr e
  | _ => false

/-- A client SSE payload that is an error event saying `malText`. -/
def malChunk (j : Json) : Bool :=
  match field j "error" with
  | some e => textIn malText e
  | none => false

/-- The client pieces show the malformed error event. -/
def showsMal (ps : List String) : Bool := (chunks ps).any malChunk

/-- A stream that cannot spell the malformed error itself: `malText` is not in it, and no
`\u` escape (which could spell it inside a provider's string) either. -/
def quiet (w : String) : Bool := !(occurs malText w) && !(occurs "\\u" w)

/-- The modules whose sessions read SSE or NDJSON text that `decodeStream` reads as text: all but
Bedrock Converse (AWS event-stream frames) and Gemini Interactions (no client stream). -/
def textSession (m : Module) : Bool :=
  match m with
  | .bedrockConverse => false
  | .geminiInteractions => false
  | _ => true

/-- A chat-wire session of `p` for the request `creqStream [umsg "Hello"]` (the conversation
`hi`), stamp `m`, route state `rt`: begun, fed the cut `bs` (`out` the pieces of the feeds, `fbs`
their fallbacks), closed clean (`fin` its pieces, `fb` its fallback), ending in `st'`. -/
def ChatSession (S : Forma.System Spec.Input Spec.Obs) (p : Profile) (m : ReplyMeta) (rt : Option String)
    (bs : List ByteArray) (out : List String) (fbs : List (Option NeutralError)) (fin : List String)
    (fb : Option NeutralError) (st' : StreamState) : Prop :=
  ∃ s0 st, Begun S p (creqStream [umsg "Hello"]) m rt s0 ∧ Feeds S s0 bs st out fbs ∧
    S (.streamFinish st .clean) (.streamed st' fin fb)

/-- The same session on the Responses client wire (`streamStartAs .responses`). -/
def ResponsesSession (S : Forma.System Spec.Input Spec.Obs) (p : Profile) (m : ReplyMeta) (rt : Option String)
    (bs : List ByteArray) (out : List String) (fbs : List (Option NeutralError)) (fin : List String)
    (fb : Option NeutralError) (st' : StreamState) : Prop :=
  ∃ s0 ps0 st, S (.streamStartAs .responses p (creqStream [umsg "Hello"]) m rt) (.streamed s0 ps0 none) ∧
    Feeds S s0 bs st out fbs ∧ S (.streamFinish st .clean) (.streamed st' fin fb)

/-- No step of the session fell back. -/
def noFallback (fb : Option NeutralError) (fbs : List (Option NeutralError)) : Prop :=
  ∀ f ∈ fb :: fbs, f = none

/-- A chat session fed a text stream, cut in any way, and closed clean agrees with `decodeStream` of
the whole stream:
(a) it shows the malformed error event exactly when `decodeStream` answers the malformed error;
(b) if it does and no step fell back, it ends `interrupted`, and its report says so;
(c) if it ends `completed`, `decodeStream` does not answer the malformed error;
(d) if it ends `completed` and has no route state, the message it showed, sent back in the next
    request, gives the provider request that the turn of `decodeStream` gives.
Stated for the request `Hello`, on every module but Bedrock Converse and Gemini Interactions
(`textSession`). Parts (a), (b) and (c) cover only streams that contain neither the text of the
malformed error nor a `\u` escape (`quiet`). -/
def SessionReadsBack (S : Forma.System Spec.Input Spec.Obs) : Prop :=
  (∀ p m rt bs out fbs fin fb st' w o, textSession p.module = true → quiet w = true →
    ChatSession S p m rt bs out fbs fin fb st' → bytesOf_021 bs = utf8 w →
    S (.decodeStream p hi (.text [w])) o →
    (showsMal (out ++ fin) = true ↔ malObs o = true)) ∧
  (∀ p m rt bs out fbs fin fb st' w o, textSession p.module = true → quiet w = true →
    ChatSession S p m rt bs out fbs fin fb st' → bytesOf_021 bs = utf8 w →
    S (.decodeStream p hi (.text [w])) o → malObs o = true →
    noFallback fb fbs → st'.phase = .interrupted ∧
      ∀ r, S (.streamReport st') (.streamReported r) → r.phase = .interrupted) ∧
  (∀ p m rt bs out fbs fin fb st' w o, textSession p.module = true → quiet w = true →
    ChatSession S p m rt bs out fbs fin fb st' → bytesOf_021 bs = utf8 w → st'.phase = .completed →
    S (.decodeStream p hi (.text [w])) o → malObs o = false) ∧
  (∀ p m bs out fbs fin fb st' w t sr us r, textSession p.module = true →
    ChatSession S p m none bs out fbs fin fb st' → bytesOf_021 bs = utf8 w → st'.phase = .completed →
    S (.decodeStream p hi (.text [w])) (.turn t sr us) →
    (S (.chat p (creq [umsg "Hello", accMsg (accOfL (out ++ fin)), umsg "Go on."])) (.request r) ↔
     S (.encode p ⟨[], [], [userText "Hello", t, userText "Go on."]⟩ stHigh) (.request r)))

/-- The contradicting Responses streams, each with the text and the arguments its deltas show. -/
def rsContras : List (String × String × List String) :=
  [ (rsCallContra, "", [rsShown1]), (rsCallContraLate, "", [rsShown1]),
    (rsCallContraDone, "", [rsShown1]), (rsCallContraName, "", [rsShown1]),
    (rsCallContraId, "", [rsShown1]), (rsTextContra, "ab", []), (rsTextContraLate, "ab", []),
    (rsTextContraShort, "abc", []), (rsTextContraDone, "ab", []), (rsTextContraItem, "ab", []) ]

/-- The agreeing Responses streams, each with the text and the arguments a client assembles. -/
def rsAgrees : List (String × String × List String) :=
  [ (rsTextAgree, "ab", []), (rsTextAgreeBare, "ab", []), (rsCallAgree, "", [rsShown1]),
    (rsCallAgreeBare, "", [rsShown1]) ]

/-- On every Responses provider, `decodeStream` answers the malformed error for each of the ten
fixed streams of `rsContras`, whose closing events contradict what the deltas showed (the arguments,
the call's name or id, the text). Its session, in every cut, shows what the deltas showed and
nothing of the close, then the malformed error event and `[DONE]`; it ends `interrupted`, reported
so, without fallback. On the Responses client wire it ends `interrupted` without fallback too. -/
def SessionContradicts (S : Forma.System Spec.Input Spec.Obs) : Prop :=
  ∀ h p, p.module = .responses h → ∀ c ∈ rsContras,
    (∀ o, S (.decodeStream p hi (.text [c.1])) o → malObs o = true) ∧
    (∀ m rt bs out fbs fin fb st', ChatSession S p m rt bs out fbs fin fb st' →
      bytesOf_021 bs = utf8 c.1 →
      showsMal (out ++ fin) = true ∧ noFallback fb fbs ∧ st'.phase = .interrupted ∧
      (∀ r, S (.streamReport st') (.streamReported r) → r.phase = .interrupted) ∧
      (accOf (out ++ fin)).content = c.2.1 ∧
      (accOf (out ++ fin)).calls.map CallAcc.arguments = c.2.2 ∧
      (accOf (out ++ fin)).finish = none ∧ (accOf (out ++ fin)).provant = none ∧
      endsDone (out ++ fin) = true) ∧
    (∀ m rt bs out fbs fin fb st', ResponsesSession S p m rt bs out fbs fin fb st' →
      bytesOf_021 bs = utf8 c.1 →
      noFallback fb fbs ∧ st'.phase = .interrupted ∧
      ∀ r, S (.streamReport st') (.streamReported r) → r.phase = .interrupted)

/-- On every Responses provider, `decodeStream` answers a turn for each of the four fixed streams of
`rsAgrees`, whose closing events agree with the deltas. Its session, in every cut, shows no error,
does not fall back, and ends `completed` with a finish reason and `[DONE]`; the client assembles the
text and the arguments once. On the Responses client wire it ends `completed` without fallback
too. -/
def SessionAgrees (S : Forma.System Spec.Input Spec.Obs) : Prop :=
  ∀ h p, p.module = .responses h → ∀ c ∈ rsAgrees,
    (∀ o, S (.decodeStream p hi (.text [c.1])) o → isTurn o = true) ∧
    (∀ m rt bs out fbs fin fb st', ChatSession S p m rt bs out fbs fin fb st' →
      bytesOf_021 bs = utf8 c.1 →
      showsMal (out ++ fin) = false ∧ noFallback fb fbs ∧ st'.phase = .completed ∧
      (accOf (out ++ fin)).content = c.2.1 ∧
      (accOf (out ++ fin)).calls.map CallAcc.arguments = c.2.2 ∧
      (accOf (out ++ fin)).finish ≠ none ∧ endsDone (out ++ fin) = true) ∧
    (∀ m rt bs out fbs fin fb st', ResponsesSession S p m rt bs out fbs fin fb st' →
      bytesOf_021 bs = utf8 c.1 →
      noFallback fb fbs ∧ st'.phase = .completed)

/-- Checked on fixed cases: thirteen wrong answers of `decodeStream` are refused. A contradicting
Responses stream is read neither as the turn of its close nor as the turn of its deltas, and an
agreeing one is not refused as malformed. -/
def SessionRefusals (S : Forma.System Spec.Input Spec.Obs) : Prop :=
  ∀ x ∈ ([
    -- a contradicting Responses stream read as the close's turn or as the deltas' turn, whole or
    -- cut; an agreeing one refused as malformed
    (Input.decodeStream pR rsHi (StreamInput.text [rsCallContra]),
      Obs.turn (rsCall 2) StopReason.toolUse rsUsage),
    (Input.decodeStream pR rsHi (StreamInput.text [rsCallContra]),
      Obs.turn (rsCall 1) StopReason.toolUse rsUsage),
    (Input.decodeStream pR rsHi (StreamInput.text [rsCallContra]),
      Obs.turn (rsCall 2) StopReason.endTurn rsUsage),
    (Input.decodeStream pR rsHi
      (StreamInput.text [rsCreated, rsCallAdded "call_1" "f", rsArgsDelta rsA1,
        rsCompleted (rsCallItem "completed" "call_1" "f" rsA2)]),
      Obs.turn (rsCall 2) StopReason.toolUse rsUsage),
    (Input.decodeStream pZ rsHi (StreamInput.text [rsCallContraDone]),
      Obs.turn (rsCall 2) StopReason.toolUse rsUsage),
    (Input.decodeStream pX rsHi (StreamInput.text [rsCallContraLate]),
      Obs.turn (rsCall 2) StopReason.toolUse rsUsage),
    (Input.decodeStream pR rsHi (StreamInput.text [rsTextContra]),
      Obs.turn (rsText "xy") StopReason.endTurn rsUsage),
    (Input.decodeStream pR rsHi (StreamInput.text [rsTextContra]),
      Obs.turn (rsText "ab") StopReason.endTurn rsUsage),
    (Input.decodeStream pR rsHi (StreamInput.text [rsTextContraShort]),
      Obs.turn (rsText "ab") StopReason.endTurn rsUsage),
    (Input.decodeStream pR rsHi (StreamInput.text [rsTextContraShort]),
      Obs.turn (rsText "abc") StopReason.endTurn rsUsage),
    (Input.decodeStream pR rsHi (StreamInput.text [rsTextAgree]), Obs.error rsMalErr),
    (Input.decodeStream pR rsHi (StreamInput.text [rsTextAgreeBare]), Obs.error rsMalErr),
    (Input.decodeStream pR rsHi (StreamInput.text [rsCallAgree]), Obs.error rsMalErr)
  ] : List (Spec.Input × Spec.Obs)), ¬ S x.1 x.2

/-! ## Laws: a Responses client's reasoning items, leading system messages, `as_reasoning` -/

mutual
/-- No number literal anywhere in `j`. -/
def plainNum : Json → Bool
  | Json.numLit _ => false
  | Json.arr xs => plainNumItems xs
  | Json.obj ms => plainNumMembers ms
  | _ => true

def plainNumItems : Json.Items → Bool
  | Json.Items.nil => true
  | Json.Items.cons x rest => plainNum x && plainNumItems rest

def plainNumMembers : Json.Members → Bool
  | Json.Members.nil => true
  | Json.Members.cons _ v rest => plainNum v && plainNumMembers rest
end

/-- A chat completion whose message has text `t` and the sealed block `b` as `"provant"`. -/
def chatBodyB (t : String) (b : Json) : Json :=
  obj [("id", str "chatcmpl-1"), ("object", str "chat.completion"), ("created", num 1),
       ("model", str "m"),
       ("choices", arr [obj [("index", num 0),
         ("message", obj [("role", str "assistant"), ("content", str t), ("provant", b)]),
         ("finish_reason", str "stop")]]),
       ("usage", obj [("prompt_tokens", num 1), ("completion_tokens", num 1), ("total_tokens", num 2)])]

/-- Responses input items: a user message; a reasoning item (id `i`, summary `sm`, encrypted
content `e`); an assistant message of text `t` (with a `phase`, as Pydantic AI sends it) and the
members `x`. -/
def uItem (s : String) : Json := obj [("role", str "user"), ("content", str s)]
def rsItem (i : String) (sm : Json) (e : String) : Json :=
  obj [("id", str i), ("type", str "reasoning"), ("summary", sm), ("encrypted_content", str e)]
def aItem (t : String) (x : List (String × Json)) : Json :=
  obj ([("type", str "message"), ("role", str "assistant"), ("content", str t),
        ("phase", str "final_answer")] ++ x)

/-- A Responses request of input `xs`. -/
def respIn (xs : List Json) : Json := obj [("model", str "m"), ("input", arr xs)]

/-- When the message of a chat answer carries a sealed block (`provant`, an object), the first
output item of the Responses answer is a reasoning item with an `encrypted_content`, and no output
item has a `provant` member. Stated for any text and any block, in one shape of chat answer. -/
def ReasoningItemOut (S : Forma.System Input Obs) : Prop :=
  ∀ t ms hs o, S (Input.responsesReply ⟨200, hs, chatBodyB t (Json.obj ms)⟩) o →
    ∃ r i sm e rest, o = Obs.client r ∧ r.status = 200 ∧
      get r.body "output" = some (arr (rsItem i sm e :: rest)) ∧
      keyInItems "provant" (items (rsItem i sm e :: rest)) = false

/-- The reasoning item of such an answer, sent back before the assistant's message, is read exactly
as the same message carrying the block as `provant`. Stated for blocks without a number literal kept
as text (`plainNum`), in one shape of conversation. -/
def ReasoningItemRoundTrip (S : Forma.System Input Obs) : Prop :=
  ∀ t ms hs r i sm e rest, plainNum (Json.obj ms) = true →
    S (Input.responsesReply ⟨200, hs, chatBodyB t (Json.obj ms)⟩) (Obs.client r) →
    get r.body "output" = some (arr (rsItem i sm e :: rest)) →
    ∀ s t' o,
      (S (Input.responsesRead (respIn [uItem s, rsItem i sm e, aItem t' []])) o ↔
       S (Input.responsesRead (respIn [uItem s, aItem t' [("provant", Json.obj ms)]])) o)

/-- Checked on fixed cases: one request. A reasoning item whose `encrypted_content` is no block of
the gateway is read as the unsigned `reasoning_content` of the assistant message: its summary text,
never the encrypted content. -/
def ReasoningItemForeign (S : Forma.System Input Obs) : Prop :=
  Answers S (Input.responsesRead (respIn [uItem "q",
      rsItem "rs_9" (arr [obj [("type", str "summary_text"), ("text", str "RZQ")]]) "gAAAA-ENC", aItem "a" []]))
    (chatRequestWith (fun j => pairIn "reasoning_content" (str "RZQ") j && !valIn (str "gAAAA-ENC") j &&
      !keyIn "provant" j))

/-- A chat request of messages `ms` (output limit 100). -/
def sysMs (ms : List Json) : Json :=
  obj [("model", str "gpt"), ("messages", arr ms), ("max_tokens", num 100)]

/-- Checked on fixed cases: on the 15 target profiles, a system message `A` and a developer message
`B` before the first user message are answered as one system message with the two texts joined by a
blank line. -/
def LeadingSystemMerged (S : Forma.System Input Obs) : Prop :=
  ∀ p ∈ profiles, ∀ o,
    S (Input.chat p (sysMs [msg "system" "A", msg "developer" "B", msg "user" "hi"])) o ↔
    S (Input.chat p (sysMs [msg "system" "A\n\nB", msg "user" "hi"])) o

/-- The Responses request Pydantic AI's `OpenAIResponsesModel` sends on its second turn for a
model that thinks (encrypted reasoning, phases, store false), as captured. -/
def agentReq : Json :=
  obj [("model", str "m"), ("instructions", str "Be brief."),
    ("input", arr [obj [("role", str "system"), ("content", str "You add numbers.")],
      obj [("role", str "system"), ("content", str "Use the tool add.")],
      obj [("role", str "user"), ("content", str "add 1 and 1")],
      rsItem "rs_1" (arr [obj [("type", str "summary_text"), ("text", str "think")]]) "gAAAA-ENC",
      obj [("name", str "add"), ("arguments", str "{\"a\":1,\"b\":1}"), ("call_id", str "call_1"),
        ("type", str "function_call"), ("id", str "fc_1")],
      obj [("type", str "function_call_output"), ("call_id", str "call_1"), ("output", str "2")]]),
    ("include", arr [str "reasoning.encrypted_content"]),
    ("parallel_tool_calls", Json.bool true),
    ("reasoning", obj [("effort", str "medium"), ("summary", str "auto")]),
    ("store", Json.bool false), ("tool_choice", str "auto"),
    ("tools", arr [obj [("name", str "add"), ("parameters", obj [("type", str "object"),
      ("properties", obj [("a", obj [("type", str "integer")]), ("b", obj [("type", str "integer")])]),
      ("required", arr [str "a", str "b"])]), ("type", str "function"), ("strict", Json.bool true),
      ("description", str "Add.")]]),
    ("prompt_cache_key", str "k1"), ("prompt_cache_retention", str "24h"),
    ("safety_identifier", str "u-1")]

/-- Checked on fixed cases: the request `agentReq` is read into a chat request. -/
def AgentRequestRead (S : Forma.System Input Obs) : Prop :=
  Answers S (Input.responsesRead agentReq) isChatRequest

/-- A profile with foreign reasoning `as_reasoning`. -/
def asR (p : Profile) : Profile := { p with foreignReasoning := ForeignReasoning.asReasoning }

/-- Chat targets whose reasoning is plain text in its own field: `reasoning_content`, `reasoning`. -/
def pRC : Profile :=
  prof (Module.chat ReasoningCarrier.reasoningContent PassBack.always) "deepseek" "ds"
def pRS : Profile :=
  prof (Module.chat ReasoningCarrier.reasoning PassBack.always) "openrouter" "or"

/-- A chat request whose assistant message has a client's unsigned `reasoning_content` `RZQ`. -/
def rcReq : Json :=
  sysMs [msg "user" "q", obj [("role", str "assistant"), ("content", str "a"),
    ("reasoning_content", str "RZQ")], msg "user" "more"]

/-- Checked on fixed cases: one request with a client's unsigned reasoning text. On two chat targets
whose reasoning is plain text, an `as_reasoning` profile sends the text unchanged in the target's
own field, `reasoning_content` or `reasoning`. On the 15 target profiles it answers as the profile
with `drop` does. -/
def AsReasoning (S : Forma.System Input Obs) : Prop :=
  Answers S (Input.chat (asR pRC) rcReq)
    (requestWith (fun j => pairIn "reasoning_content" (str "RZQ") j)) ∧
  Answers S (Input.chat (asR pRS) rcReq) (requestWith (fun j => pairIn "reasoning" (str "RZQ") j)) ∧
  ∀ p ∈ profiles, ∀ o, S (Input.chat (asR p) rcReq) o ↔ S (Input.chat p rcReq) o


/-! ## Laws: system messages after the first turn, automatic caching -/

def midHistory : Json := sysMs [msg "user" "q", msg "assistant" "a", msg "system" "rule", msg "user" "next"]

def rolesAt (k : String) (rs : List String) (j : Json) : Bool :=
  decide ((elems (get j k)).map (fun m => get m "role") = rs.map (fun r => some (str r)))

def refusedAs (c : String) : Obs → Bool
  | .client r => r.status == 400 && decide (((get r.body "error").bind (get · "type")) = some (str c))
  | _ => false

/-- Checked on fixed cases: six requests with a system message after the first turn. Anthropic
Messages gets it after the user message or tool result that follows it; OpenAI chat and Responses
get it in its place. When nothing follows it, or when it asks to be cleared at the next user
message, Messages answers `unsupported_feature`. -/
def MidSystemProjection (S : Forma.System Input Obs) : Prop :=
  Answers S (.chat pA midHistory) (requestWith fun j =>
    rolesAt "messages" ["user", "assistant", "user", "system"] j && valIn (str "rule") j) ∧
  Answers S (.chat p0 midHistory) (requestWith (rolesAt "messages" ["user", "assistant", "system", "user"])) ∧
  Answers S (.chat pR midHistory) (requestWith (rolesAt "input" ["user", "assistant", "developer", "user"])) ∧
  Answers S (.chat pA (sysMs [msg "user" "q", callMsg false "{}", msg "system" "rule", toolMsg]))
    (requestWith fun j => rolesAt "messages" ["user", "assistant", "user", "system"] j &&
      pairIn "type" (str "tool_result") j) ∧
  Answers S (.chat pA (sysMs [msg "user" "q", msg "assistant" "a", msg "system" "rule"]))
    (refusedAs "unsupported_feature") ∧
  Answers S (.chat pA (sysMs [msg "user" "q", msg "assistant" "a",
    obj [("role", str "system"), ("content", str "temp"),
         ("provant", obj [("clear_at", str "next_user_message")])], msg "user" "next"]))
    (refusedAs "unsupported_feature")

def ephemeral : Json := obj [("type", str "ephemeral")]
def markedRequest (n : Nat) : Json := sysMs [obj [("role", str "user"), ("content", arr
  (List.replicate n (obj [("type", str "text"), ("text", str "x"), ("cache_control", ephemeral)])))]]

/-- Checked on fixed cases: six requests. On Anthropic's own API a request without a cache mark gets
a `cache_control` of its own, one with marks gets no other, four marks are accepted and five are
`invalid_request`. On Vertex and Bedrock nothing is added. -/
def DirectCache (S : Forma.System Input Obs) : Prop :=
  Answers S (.chat pA midHistory) (requestWith fun j => decide (get j "cache_control" = some ephemeral)) ∧
  Answers S (.chat pA (markedRequest 1)) (requestWith fun j =>
    (get j "cache_control").isNone && pairIn "cache_control" ephemeral j) ∧
  Answers S (.chat pA (markedRequest 4)) (requestWith fun j => (get j "cache_control").isNone) ∧
  Answers S (.chat pA (markedRequest 5)) (refusedAs "invalid_request") ∧
  Answers S (.chat pAV midHistory) (requestWith fun j => !keyIn "cache_control" j) ∧
  Answers S (.chat pAB midHistory) (requestWith fun j => !keyIn "cache_control" j)

/-- The next request of a chat on `route` whose first answer came from deployment `id` with the
state `st`: a tool result (`tool`) or a new user message, with `id` paused or healthy. Its random
number would draw the other deployment. -/
def nextOfChat (route st id : String) (tool paused : Bool) : RouteQuery :=
  { q0_021 with request := (if tool then contTool else contUser) route st, random := rMax,
                health := if paused then [hPaused id (now0 + 60)] else [] }

/-- StickRule: on a route over two deployments, `stick: chat` keeps a chat on its first deployment,
`turn` keeps it there for a tool result, `request` never; and a chat whose deployment is paused goes
to the other one, whatever the rule: it is not refused. Checked on fixed cases: one config, the
three rules, a tool result and a new user message, the deployment healthy and paused. -/
def StickRule (S : Forma.System Input Obs) : Prop :=
  ∀ route ∈ ["lb", "turnlb", "reqlb"], ∃ t st,
    S (.route { q0_021 with request := rq route [umsg "Hi"] }) (.routed (.send t st)) ∧
    ∀ tool paused, ∃ t' st',
      S (.route (nextOfChat route st t.deployment tool paused)) (.routed (.send t' st')) ∧
      (t'.deployment = t.deployment ↔ paused = false ∧ (route = "lb" ∨ route = "turnlb" ∧ tool = true))

/-- Explicit policy of the *message envelope*. Nested schemas, content parts and provider
payloads have separate codecs. No catch-all case for extensions. -/
def historyMember (role : Option String) (k : String) (v : Json) : Bool :=
  ["role", "content", "name"].contains k ||
    (k == "provant" && [some "assistant", some "system", some "developer"].contains role) ||
    (role == some "assistant" && (["tool_calls", "reasoning_content", "reasoning", "annotations", "refusal"].contains k ||
      (["audio", "function_call"].contains k && v == .null))) ||
    (k == "tool_call_id" && role == some "tool")

def historyMembers (role : Option String) : Json.Members → Prop
  | .nil => True
  | .cons k v rest => historyMember role k v = true ∧ historyMembers role rest

/-- Every member of every message in a forwarded chat request is a field of that role or
one of the explicitly documented presentation fields. Unknown keys cannot disappear. -/
def HistoryAccounted (S : Forma.System Input Obs) : Prop :=
  ∀ p j req xs, S (.chat p j) (.request req) → get j "messages" = some (.arr xs) →
    ∀ m ∈ itemsList xs, ∀ ms, m = .obj ms →
      historyMembers (match get m "role" with | some (.str r) => some r | _ => none) ms

def plainReq (fields : List (String × Json)) : Json :=
  sysMs [msg "user" "q", obj ([("role", str "assistant"), ("content", str "a")] ++ fields), msg "user" "more"]

/-- For *every* nonempty text, either spelling and the duplicate emitted by streams are
observationally identical to the canonical spelling. Any successful request to these two
plain reasoning targets must carry the exact input text in the target's field. -/
def PlainReasoning (S : Forma.System Input Obs) : Prop :=
  ∀ r : String, r ≠ "" → ∀ fields ∈ [[("reasoning", str r)], [("reasoning_content", str r)],
      [("reasoning_content", str r), ("reasoning", str r)]],
    ∀ p : Profile, ∀ o, (S (.chat p (plainReq fields)) o ↔
        S (.chat p (plainReq [("reasoning_content", str r)])) o) ∧
      (p = asR pRC → S (.chat p (plainReq fields)) o → ∀ req, o = .request req →
        pairIn "reasoning_content" (str r) req.body = true) ∧
      (p = asR pRS → S (.chat p (plainReq fields)) o → ∀ req, o = .request req →
        pairIn "reasoning" (str r) req.body = true)

/-! ## Law: both amounts of a charge -/

/-- The price of the server-side tool calls: for each tool, its calls times its listed price; a tool
without a price costs nothing. -/
def toolsAt (ps : List ToolPrice) : List ToolCount → Ratio
  | [] => ⟨0, 1⟩
  | t :: ts =>
    radd (rscale t.calls (((ps.find? (fun p => p.tool == t.tool)).map (·.price)).getD ⟨0, 1⟩)) (toolsAt ps ts)

/-- What a price sheet asks for what was metered: Σ tokens × price / 1e6 at the tier that applies,
plus the images, the audio seconds, the tool calls and the fee per request. Not reduced. -/
def amountAt (p : Price) (e : ExtraPrice) (x : Metered) : Ratio :=
  radd (costOf p x.tokens (tierOf p.tiers (x.tokens.input + x.tokens.cacheRead + x.tokens.cacheWrite)))
    (radd (rscale x.images e.perImage)
      (radd ⟨x.audioSeconds.num * e.perAudioSecond.num, x.audioSeconds.den * e.perAudioSecond.den⟩
        (radd (toolsAt e.perToolCall x.toolCalls) e.perRequest)))

/-- The provider's prices beyond tokens for a model: its entry of `billing.costs`, else none. -/
def extrasOf (b : Billing) (model : String) : ExtraPrice :=
  match b.costs.find? (fun e => e.model == model) with
  | some e => e.extras
  | none => ⟨⟨0, 1⟩, ⟨0, 1⟩, [], ⟨0, 1⟩⟩

/-- `cost` with `pct` percent added: cost × (100 + pct) / 100. -/
def withMarkup (cost pct : Ratio) : Ratio := ⟨cost.num * (100 * pct.den + pct.num), cost.den * (100 * pct.den)⟩

/-- What the client pays for a record. The most specific price wins: the route's price, else the
model's price, else the cost with the markup, in USD or in credits (`charge` × the USD a credit is
worth). In the units `tokens` and `requests`, without a price: the tokens counted, or 1. -/
def ClientPays (b : Billing) (r : ChargeRecord) : Prop :=
  r.unit = b.unit ∧
  match b.prices.routes.find? (fun e => e.name == r.route), b.prices.models.find? (fun e => e.name == r.model) with
  | some e, _ => r.source = .route r.route ∧ req r.charge (amountAt e.price.tokens e.price.extras r.metered)
  | none, some e => r.source = .model r.model ∧ req r.charge (amountAt e.price.tokens e.price.extras r.metered)
  | none, none =>
    match b.unit with
    | .usd => r.source = .markup b.prices.markupPercent ∧ req r.charge (withMarkup r.cost b.prices.markupPercent)
    | .credits usd => r.source = .markup b.prices.markupPercent ∧
        req ⟨r.charge.num * usd.num, r.charge.den * usd.den⟩ (withMarkup r.cost b.prices.markupPercent)
    | .requests => r.source = .count ∧ r.charge = ⟨1, 1⟩
    | .tokens => r.source = .count ∧ r.charge = ⟨r.metered.tokens.input + r.metered.tokens.cacheRead +
        r.metered.tokens.cacheWrite + r.metered.tokens.output + r.metered.tokens.reasoning, 1⟩

/-- A body shaped as an OpenAI embeddings answer: `"object": "list"` and a `data` array. A whole
stream is let through as well: what its events add up to is not looked at here. -/
def EmbeddingsAnswer (r : NativeResponse) : Prop :=
  match r with
  | .body b => field b "object" = some (str "list") ∧ ∃ is, field b "data" = some (.arr is)
  | .stream _ => True
  | _ => False

/-- The two amounts of a record: real fractions, the cost by the served model's own prices (an
embeddings answer, `emb`, may be priced by its tokens alone), the charge by `ClientPays`. -/
def AmountsExact (c : Config) (b : Billing) (d route : String) (emb : Prop) (r : ChargeRecord) : Prop :=
  r.deployment = d ∧ r.route = route ∧ 0 < r.cost.den ∧ 0 < r.charge.den ∧
  (∃ m, modelOfDep c d = some m ∧ r.model = m.name ∧
    (req r.cost (amountAt m.price (extrasOf b m.name) r.metered) ∨
      (emb ∧ req r.cost (costOf m.price r.metered.tokens
        (tierOf m.price.tiers (r.metered.tokens.input + r.metered.tokens.cacheRead + r.metered.tokens.cacheWrite)))))) ∧
  ClientPays b r

/-- Both amounts of every charge are exact, for `charge` and for `chargeAnswer`, on every config,
billing section and answer: whole or streamed, reported or estimated. -/
def ChargeAmount (S : Forma.System Input Obs) : Prop :=
  (∀ c b q r, S (.charge c b q) (.charged r) →
    AmountsExact c b q.deployment q.route (EmbeddingsAnswer q.response) r) ∧
  (∀ c b q r, S (.chargeAnswer c b q) (.charged r) →
    AmountsExact c b q.deployment q.route (∃ x, q.answer = .whole x ∧ EmbeddingsAnswer x) r)

/-- The 145 laws: what must hold of any acceptable specification `S`. -/
def Laws (S : Forma.System Input Obs) : Prop :=
  CommandsDeterministic S ∧ CommandsTotal S ∧ EmbeddingsRoutedPreserves S ∧ EmbeddingsNeedCapability S ∧
  EmbeddingsRefused S ∧ EmbeddingsAccepted S ∧ UnknownDeployment S ∧ EmbeddingsTargetAllowed S ∧
  EmbeddingsChargeInputOnly S ∧ HandleForms S ∧ DialectOfModule S ∧ ResponsesReadSound S ∧
  ResponsesReadRefuses S ∧ ResponsesReplyText S ∧ ResponsesReplyError S ∧
  ResponsesStreamOrder S ∧ StreamWire S ∧ MeterValueExact S ∧ MeterValueErrors S ∧
  MeterValueNoDrift S ∧
  Determined S ∧ ConvertZeroDenominator S ∧ ConvertExact S ∧ ConvertNoValue S ∧
  UsageInvalidChat S ∧ UsageBoundedChat S ∧ UsageInvalidAnthropic S ∧ ChargeExact S ∧
  UsageEveryModule S ∧ UsageStreams S ∧ InvalidBeforeInconsistent S ∧ UsageHandleForms S ∧
  NumLitRead S ∧ NumLitCarried S ∧ NumLitNoValue S ∧ LargeAccepted S ∧
  AccountingCases S ∧ AccountingDeterministic S ∧ AccountingTotal S ∧ AccountingKinds S ∧ StreamReportsRead S ∧
  ReportedWins S ∧ EstimateFormula S ∧ EstimateBounded S ∧ EstimateMonotone S ∧ SamePriceFormula S ∧
  CompleteUnchanged S ∧ ChargeNotEstimated S ∧ ChecksAsCharge S ∧ NoAnswerNotCharged S ∧
  IncompleteCharged S ∧ WholeEstimated S ∧ AnswerHandleForms S ∧ BytesPerTokenChecked S ∧
  ParamsNeverDropped S ∧ ParamsPassedThrough S ∧ ParamsTranslated S ∧ ParamsRefusedForm S ∧
  NothingNeverRefused S ∧ ParamsMalformed S ∧ OutputLimitSmaller S ∧ EndUserConflict S ∧
  ResponsesParams S ∧ LogprobsPassedBack S ∧ UsageOpenAI S ∧ ReplyStamp S ∧
  UsageCost S ∧ StepLocal S ∧ CountersAreSums S ∧ ReportSums S ∧ ReportAdditive S ∧
  ReportCounter S ∧ ReportDeterministic S ∧ ReportMalformed S ∧ MergeIsConcat S ∧ MergeAssoc S ∧
  MergeComm S ∧ MergeUnit S ∧ MergeUnits S ∧ LoadShape S ∧ LoadErrors S ∧ HandleAgrees S ∧
  BadCount S ∧ RouteDetermined S ∧ WeightedFair S ∧ WeightedFairAfterFailures S ∧
  NoFailedChoice S ∧ ExhaustedNode S ∧ RetriesFirst S ∧ WeightedExamples S ∧
  WeightedFailExamples S ∧ AdmitFollows S ∧ HandleFollows S ∧ Deterministic S ∧ Total S ∧
  ReportShape S ∧ MergeShape S ∧ ReportNothing S ∧ MergeNothing S ∧ ReportOrdered S ∧
  MergeOrdered S ∧ ReportZeroCost S ∧ MergeZeroCost S ∧ ReportCounts S ∧ ReportOrderFree S ∧
  MergeDeterministic S ∧ ReportAnswers S ∧ MergeAnswers S ∧ ReportZeroDen S ∧ MergeZeroDen S ∧
  MergeCounts S ∧ ReportReplicate S ∧ MergeOrderFree S ∧ MergeSums S ∧ MergeTotal S ∧ UnitExact S ∧
  Windows S ∧ DowngradeAllowed S ∧ ExplainComplete S ∧ Stateless S ∧ StreamChunking S ∧
  ArgsReadback S ∧ ArgsReadbackStream S ∧ ArgsExamples S ∧ StreamLongEvents S ∧ WrongAnswersRefused S ∧
  TargetAllowed S ∧ ChatRoutedIsChat S ∧ ReplyRoutedIsReply S ∧
  SessionReadsBack S ∧ SessionContradicts S ∧ SessionAgrees S ∧ SessionRefusals S ∧
  ReasoningItemOut S ∧ ReasoningItemRoundTrip S ∧ ReasoningItemForeign S ∧ LeadingSystemMerged S ∧
  AgentRequestRead S ∧ AsReasoning S ∧ MidSystemProjection S ∧ DirectCache S ∧ StickRule S ∧
  HistoryAccounted S ∧ PlainReasoning S ∧ ChargeAmount S

end Critic
