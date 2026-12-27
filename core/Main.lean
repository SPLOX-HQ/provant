import Spec
import Impl
import Impl.PriceBooks
import Impl.EndpointPolicy
import Impl.Settle
import Impl.Limits
import EdgeGlue
/-
The binary `app`: the command line of the core. A command reads JSON on stdin, `Impl.run`,
`Impl.priceBooks` or a function of Impl/Settle or Impl/Limits answers it, and the answer is
printed. The JSON readers and printers here are trusted glue, outside the proof. The library built
from corelib/ has a copy of them (corelib/Glue.lean).

  app <command>  one command; its input is one JSON value, all of stdin
  app stream     one streamed request, the provider's bytes fed as they arrive
  app session    many commands in one process, one a line

A missing field or an unknown value is a usage error (a message on stderr, exit 2), never an input of
the program. `?` marks a member that may be absent. Capital letters are described at the end.

Requests and replies. A request for the provider is printed as its path and, on the next line, its
JSON body; a reply for the client as its status and body; a whole client stream as its SSE text.
  chat:    {"profile": P, "request": client chat.completions request}
  reply:   {"profile": P, "request": ..., A, STAMP}
  chat_routed:       {"config": C, "deployment": id, "request": ...}
  reply_routed:      {"config": C, "deployment": id, "request": ..., A, STAMP, "state": s?}
                     (state: the route state the decision gave)
  embeddings_routed: {"config": C, "deployment": id, "request": OpenAI embeddings request}
  responses_read:    {"request": Responses request} -> {"chat": the chat request it is read into}
                     | {"error": {"status": n, "body": error body}}
  responses_reply:   {"status": n, "headers": [[k, v]]?, "body": chat reply} -> the Responses answer
  dialect_of:        {"config": C, "deployment": id} -> {"dialect": s} | {"unknown_deployment": id}
A: "response": native body | "stream": [SSE text chunks, as they arrived]
STAMP: "request_id": s?, "time": n?, "client": "responses"? The reply's id is chatcmpl-<request_id>
   (resp_<request_id> for a Responses client) and it is created at `time`; "1" and 0 when absent.

Routing, usage and explain; these print text.
  route:   {"config": C, "secret": s, "key": k, "request": client request, "now": n, "random": n,
            "classifier": s?, "attempts": [{"deployment": id, "class": error class name,
            "message": s?}]?, "health": [{"deployment": id, "paused_until": n?, "failures": [n]?,
            "latency_ms": n?, "requests": n?, "tokens": n?}]?,
            "meter": {"spent": r?, "requests": n?, "tokens": n?}?}
           An attempt's error is the neutral error of its class with that class's status.
  route_embeddings: as route, for an embeddings request
  usage:   {"config": C, "deployment": id, A}
  explain: {"config": C, "route": name, "properties": [Q]?}

Billing and ledger; each prints one JSON line. Any of these with a config may also print
{"invalid_config": ...}, with a billing section {"invalid_billing": ...}.
  admit:   {"route_query": as route, "billing": B, "user": {"id": s} | {"key": s},
            "counters": [{"scope": "user"|"account", "limit": s, "start": n, "spent": r}]?,
            "balance": signed r | null?, "requests": n?, "tokens": n?} (requests, tokens: last 60 s)
           -> {"admitted": ...} | {"refused": ...}
  admit_embeddings: as admit, for an embeddings request
  charge:  {"config": C, "billing": B, "user": {"id": s} | {"key": s}, "route": s, "deployment": id,
            A, "request_id": s, "time": n, "labels": [[k, v]]?}
           -> {"charged": charge record} | {"charge_error": ...}
           With the client's "request" as well, a token count the provider did not report is
           estimated, and "report": SR (from `app stream`) may stand in place of A.
  price_books: {"usage": V, "books": [{"rates": V, "round": "bucket" | "output_bucket" | "total"}]}
           -> {"amounts": [n, ...]} in book order. V = [input, cache_read, cache_write, output,
           reasoning], all nonnegative integers. Rates are book units per million tokens.
  settle:  {"policy": "postpaid" | "reserved", "dispatched": b, "status": n?, "left": b, "answer": E?}
           -> {"verdict": "commit" | "cancel"} | {"verdict": "review" | "cancel", "reason": s}
           `status` is the provider's HTTP status, absent when no answer came back. `left`: the client
           left before the answer was over. A `cancel` with a reason is of a call that was sent. E is the evidence
           of an answer that was priced, only with status 200: {"stream_end": "" | "clean" | "cut" |
           "too_large", "projection_rejected": b, "estimated": b, "tokens": V, "ceiling": V?,
           "hold": {"held": n, "amount": n}?}, "" when it was not streamed.
  receipt: {"operation": "reserve" | "commit" | "release", "id": s, "books": [s]?, "status": n,
            "answer": any?} -> {"receipt": "confirmed", "book": s} | {"receipt": "denied", "status": n} |
           {"receipt": "unconfirmed"}. What a wallet's answer confirms of an operation on the call `id`:
           its HTTP status, 0 when none came, and its body.
  fields:  {"headers": [[name, value | null]], "metadata": {name: s}?, "user"?,
            "garbled": ["metadata" | "user"]?, "tools": [{"type"?, "strict"?}]?}
           -> {}, all is accepted, or {"code": s, "message": s, "param": s?}, the first refusal.
           null, garbled: a value that is not UTF-8. A label that is no string is its JSON text.
           {"as": "value" | "label" | "key_name", "values": [...]} -> {"ok": b}
  bounds:  {"capabilities": {"context": n, "max_output": n}, "overhead": n?, "body": s?, "held": V?}
           -> {"verdict": "hold", "tokens": V} | {"verdict": "missing"}, no ceiling, or, when an
           earlier attempt holds V already, {"verdict": "reuse" | "conflict"}
  convert: {"unit": U, "amount": r, "direction": "to_unit" | "to_usd"}
           -> {"converted": r} | {"not_convertible": U}
  window_of: {"kind": W, "anchor": n?, "now": n}
           -> {"window": {"start", "resets_at"}} | {"no_window": null}
  ledger_step: {"config": C, "billing": B, "settings": {"balance_low": r?, "usage_recorded": b?}?,
            "slice": {"records": [ROW]?, "counters": [{"window": WR, "spent": r}]?,
                      "balances": [{"owner": O, "amount": signed r}]?, "ops": [OP]?,
                      "marks": [{"kind": "warning"|"reached", "scope", "owner", "limit",
                                 "start"}]?}?,
            "event": {"charged": ROW} | {"balance_op": OP}
                     | {"refused": {"request_id": s, "user": s, "route": s, "refusal": the reason
                                    `admit` gave}}}
           -> {"ledger_stepped": {"slice", "writes", "webhooks", "headers"}} | {"ledger_error": ...}
  usage_view: {"config": C, "billing": B, "user": {"id": s} | {"key": s},
            "counters": [{"window": WR, "spent": r}]?, "balance": signed r | null?, "now": n}
           -> {"usage_viewed": {"user", "windows", "tightest", "balance"}}
              | {"unknown_billing_user": ...}
  report:  {"rows": [ROW]?, "from": n, "to": n,
            "group": "user"|"account"|"plan"|"model"|"route"|"deployment"|"day" | {"label": k}}
           -> {"reported": {"groups": [{"key": s | null, "sums": SU}], "total": SU}}
              | {"ledger_error": ...}
  report_merge: {"parts": [report answer ({"reported": {...}} or its {"groups", "total"})]?}
           -> as report
  meter_value: {"amount": {"num": n, "den": n}, "unit": U, "carry": {"num": n, "den": n}?,
            "rounding": "floor"?} -> {"value": s, "carry": {"num": s, "den": s}} (whole numbers as
           strings; the input may give them so too)
  load:    {"config": C, "billing": B | null?} -> {"loaded": true}
ROW: {"record": charge record, "time": n}
WR: {"scope": "user"|"account", "owner": id, "limit": s, "start": n, "resets_at": n}
O: {"scope": "user"|"account", "id": id}
OP: {"op_id": s, "owner": O, "amount": signed r}
SU: {"requests": n, "tokens": {...}, "cost": r, "charges": [{"unit": U, "charge": r}]}

`app stream` is a long-lived process for one streamed request. Its first line is
{"config": C, "deployment": id, "request": ..., "state": s?, STAMP} (routed) or
{"profile": P, "request": ..., STAMP}; for "client": "responses" the stream is written as Responses
events. Every later line is {"bytes": base64 of what arrived}, {"end": "clean" | "cut"},
{"error": {"status": n, "body": native error body}} or {"report": true}. After each line it writes
each client SSE piece to send now as one JSON string line, a line {"fallback": error JSON} when the
stream failed before anything was sent (the router may fall back), then "." (flush). {"report": true}
is answered {"stream_report": SR}, then ".". A request that cannot be streamed is answered with its
status and error body as `chat` prints them, then ".", and the process ends.
SR: {"usage": {"input": {"input": n, "cache_read": n, "cache_write": n} | null,
               "output": {"output": n, "reasoning": n} | null},
     "images": n, "tool_calls": [{"tool": s, "calls": n}]?, "forwarded": n,
     "phase": "streaming" | "completed" | "interrupted" | "failed"}

`app session` reads a line {"cmd": name, "input": {...}} each and writes a JSON string line back
(what `app name` prints), or {"usage_error": why}. `load` keeps the config and the billing section
and answers {"loaded": {"handle": id}}; the commands route_h, admit_h, charge_h, ledger_step_h,
usage_view_h, chat_routed_h, reply_routed_h, usage_h, explain_h, embeddings_routed_h,
route_embeddings_h, admit_embeddings_h and dialect_of_h take the plain command's input with
"handle": id instead of "config" and "billing" (admit_h: "route_query" without "config"). The three
embeddings commands and dialect_of_h check the config again, the others do not. retry_after_h
{"handle": id, "status": n, "now": n, F} answers {"seconds": n}, the wait after a failure, or {}. F:
"header": s, the Retry-After of an attempt that failed with `status` | "refusal": the reason of a
refused admission | "attempts": [[status, seconds]] of a route no target answered (0: no wait) and
"health", as in the route query. {"no_billing": null}
answers a billing command through a handle without billing, {"unknown_handle": true} a handle that is
not kept; unload {"handle": id} forgets one ({"unloaded": true}).

B: {"unit": U, "plans": {name: {"limits": [L]?, "rpm"?, "tpm"?, "routes": [s]?, "overdraft": r?,
                                "prepaid": b?}},
    "accounts": {id: {"limits": [L]?, "overdraft": r?, "frozen": b?, "anchor": n?}}?,
    "users": {id: {"plan": s, "account": s?, "limits": [L]?, "rpm"?, "tpm"?, "frozen": b?,
                   "anchor": n?}}?,
    "keys": {key: {"user": id, "routes": [s]?}}?, "default_plan": s?,
    "prices": {"markup_percent": r?, "models": {name: CP}?, "routes": {name: CP}?}?,
    "costs": {model: X}?}
U: "usd" | "tokens" | "requests" | {"credits": usd per credit}
W: "calendar_day" | "calendar_month" | {"rolling_hours": n} | {"rolling_days": n}
L: {"name": s, "window": W, "amount": r}
X: {"per_image": r?, "per_audio_second": r?, "per_tool_call": {tool: r}?, "per_request": r?}
CP: {"tokens": price as models.<name>.price, and the members of X}

P, the profile a deployment gives its requests:
  {"module": "anthropic/anthropic" | "gemini/ai_studio" | "responses/openai" |
             "chat/reasoning_content/in_tool_loops" | ... (Spec.Module.name),
   "issuer": s, "account": s, "model": s, "model_family": s, "account_bound": b,
   "model_rule": "any" | "exact" | "same_family" | ["model", ...] (among),
   "efforts": {"low": "low", "high": "high", ...} (neutral effort name: native name, in order),
   "foreign_reasoning": "drop" | "as_text" | "as_reasoning", "hide_provider": b, "context_limit": n,
   "max_output": n?}
C (absent optional members: false, 0, none, []; an absent "data_collection" of a provider: true):
  {"version": 1,
   "providers": {name: {"module": M, "url": s | "project": s, "region": s, "key": s,
                        "data_collection": b?}},
   "models": {name: {"capabilities": {"tools": b, "vision": b, "reasoning": b, "context": n,
                                      "max_output": n, "embeddings": b?},
                     "efforts": {effort: native}?, "bytes_per_token": r?,
                     "price": {"in": r, "out": r, "cache_read": r, "cache_write": r,
                               "reasoning": r?, "tiers": [{"above_input_tokens": n, "in": r,
                               "out": r, "cache_read": r?, "cache_write": r?, "reasoning": r?}]?}}},
   "deployments": [{"model", "provider", "name", "issuer", "account_bound": b?, "rpm"?, "tpm"?,
                    "timeout": r?, "ttft_timeout": r?, "account_scope": s?, "model_rule"?,
                    "foreign_reasoning"?, "request_tail": b?,
                    "provider_policy": {"only": [s], "order": [s]?, "allow_fallbacks": b}?}],
   "routes": {name: {"strategy": S, "stick": "chat" | "turn" | "request"?, "on": [s]?,
                     "retries": n?}} ("stick" absent: "turn"),
   "health": {"allowed_fails": n, "cooldown_seconds": n},
   "keys": {name: {"routes": [s]?, "budget": {"usd": r, "period": "day"|"week"|"month"|"total"}?,
                   "rpm"?, "tpm"?, "expires"?, "tags": [s]?}},
   "request_overrides": {"order": b?, "allow_fallbacks": b?, "sort": b?, "max_price": b?,
                         "require_parameters": b?, "data_collection": b?}?}
S: {"deployment": id} | {"model": name} | {"ref": route} | {"guard": K, "then": S}
   | {"first": [S]} | {"weighted": [{"weight": r, "then": S}]} | {"single": S of a leaf}
   | {"fallback": [S]} | {"loadbalance": [{"weight": r, "then": S}]}
   | {"conditional": [{"if": K, "then": S}], "otherwise": [S]?}
   | {"decision_model": classifier, "choices": {name: S}, "otherwise": [S]?}
K: "always" | "turn_boundary" | "tool_loop"
   | {"needs": "tools"|"vision"|"reasoning"|"embeddings"}
   | {"input_at_least": n} | {"price_in_at_most": r} | {"price_out_at_most": r}
   | {"latency_at_most": n} | {"key": s} | {"key_tag": s} | {"classifier": s} | {"not": K}
   | {"and": [K, K]} | {"or": [K, K]}
   | {"budget": {"scope": "user"|"account", "limit": s, "remaining_below": r | "used_at_least": r
                 | "reached": true}}
Q: {"price_in_at_most": r} | {"price_out_at_most": r} | {"needs_uses": [cap, cap]}
   | {"only_deployments": [id]} | {"attempts_at_most": n}
r is a non-negative JSON number, read exactly, or {"num": n, "den": n}; a signed r may be negative.
-/

def strs (js : List Spec.Json) : Option (List String) := js.mapM (·.str?)

/-- The items of an array, by a loop (no stack depth that grows with the items: rows, parts). -/
def itemsA (acc : Array Spec.Json) : Spec.Json.Items → Array Spec.Json
  | .nil => acc
  | .cons h t => itemsA (acc.push h) t

/-- `Spec.Json.items?` and `getArr` by that loop. -/
def itemsR : Spec.Json → Option (List Spec.Json)
  | .arr is => some (itemsA #[] is).toList
  | _ => none

def getArrR (j : Spec.Json) (k : String) : Option (List Spec.Json) := (j.field? k).bind itemsR

/-- `Spec.Json.arrOf` and `objOf` by `List.foldr` (a loop at run time). -/
def arrR (l : List Spec.Json) : Spec.Json := .arr (l.foldr .cons .nil)

def objR (l : List (String × Spec.Json)) : Spec.Json := .obj (l.foldr (fun p t => .cons p.1 p.2 t) .nil)

/-- The members of an object as a list, by a loop (no stack depth that grows with the members). -/
def pairsA (acc : Array (String × Spec.Json)) : Spec.Json.Members → Array (String × Spec.Json)
  | .nil => acc
  | .cons k v t => pairsA (acc.push (k, v)) t

def pairs (ms : Spec.Json.Members) : List (String × Spec.Json) := (pairsA #[] ms).toList

def effortsOf (ms : Spec.Json.Members) : Option (List (Spec.Effort × String)) :=
  (pairs ms).mapM fun (k, v) => do pure (← Spec.Client.effortOf k, ← v.str?)

def ruleOf : Spec.Json → Option Spec.ModelRule
  | .str "any" => some .any
  | .str "exact" => some .exact
  | .str "same_family" => some .sameFamily
  | j => do pure (.among (← strs (← itemsR j)))

def reasoningOf : Option String → Option Spec.ForeignReasoning
  | some "drop" => some .drop
  | some "as_text" => some .asText
  | some "as_reasoning" => some .asReasoning
  | _ => none

def optOf {α : Type} (f : Spec.Json → Option α) (j : Spec.Json) (k : String) : Option (Option α) :=
  match j.field? k with
  | none | some .null => some none
  | some v => (f v).map some

def profileOf (j : Spec.Json) : Option Spec.Profile := do
  let name ← j.getStr "module"
  let module ← Spec.Client.modules.find? (·.name == name)
  let issuer ← j.getStr "issuer"
  let account ← j.getStr "account"
  let model ← j.getStr "model"
  let modelFamily ← j.getStr "model_family"
  let accountBound ← j.getBool "account_bound"
  let modelRule ← (j.field? "model_rule").bind ruleOf
  let efforts ← ((j.field? "efforts").bind (·.members?)).bind effortsOf
  let foreignReasoning ← reasoningOf (j.getStr "foreign_reasoning")
  let hideProvider ← j.getBool "hide_provider"
  let contextLimit ← j.getNat "context_limit"
  let maxOutput ← optOf Spec.Json.nat? j "max_output"
  pure { module, issuer, account, model, modelFamily, accountBound, modelRule, efforts,
         foreignReasoning, hideProvider, contextLimit, maxOutput }

def responseOf (j : Spec.Json) : Option Spec.NativeResponse :=
  match j.field? "response", (j.field? "stream").bind itemsR with
  | some b, _ => some (.body b)
  | none, some cs => (strs cs).map (.stream ∘ .text)
  | none, none => none

def membersOf (j : Spec.Json) : Option (List (String × Spec.Json)) := j.members?.map pairs

def ratioOf : Spec.Json → Option Spec.Ratio
  | .num m e => if m < 0 then none else some ⟨m.toNat, 10 ^ e⟩
  | j => do pure ⟨← j.getNat "num", ← j.getNat "den"⟩

def optNat := optOf Spec.Json.nat?
def optRatio := optOf ratioOf

def natOr (j : Spec.Json) (k : String) : Option Nat := (optNat j k).map (·.getD 0)

def boolOr (j : Spec.Json) (k : String) (d : Bool) : Option Bool :=
  match j.field? k with
  | none => some d
  | some v => v.bool?

def strsOr (j : Spec.Json) (k : String) : Option (List String) :=
  match j.field? k with
  | none => some []
  | some v => (itemsR v).bind strs

def capOf : Option String → Option Spec.Capability
  | some "tools" => some .tools
  | some "vision" => some .vision
  | some "reasoning" => some .reasoning
  | some "embeddings" => some .embeddings
  | _ => none

def moduleOf (name : String) : Option Spec.Module := Spec.Client.modules.find? (·.name == name)

def providerOf : String × Spec.Json → Option Spec.ProviderCfg
  | (name, j) => do
    let module ← (j.getStr "module").bind moduleOf
    let endpoint ← match j.getStr "url" with
      | some u => some (.url u)
      | none => do pure (.cloud (← j.getStr "project") (← j.getStr "region"))
    pure { name, module, endpoint, key := ← j.getStr "key",
           dataCollection := ← boolOr j "data_collection" true }

def tierOf (j : Spec.Json) : Option Spec.PriceTier := do
  pure { aboveInputTokens := ← j.getNat "above_input_tokens", input := ← (j.field? "in").bind ratioOf,
         output := ← (j.field? "out").bind ratioOf, cacheRead := ← optRatio j "cache_read",
         cacheWrite := ← optRatio j "cache_write", reasoning := ← optRatio j "reasoning" }

def priceOf (j : Spec.Json) : Option Spec.Price := do
  pure { input := ← (j.field? "in").bind ratioOf, output := ← (j.field? "out").bind ratioOf,
         cacheRead := ← (j.field? "cache_read").bind ratioOf,
         cacheWrite := ← (j.field? "cache_write").bind ratioOf,
         reasoning := ← optRatio j "reasoning",
         tiers := ← match j.field? "tiers" with
           | none => some []
           | some v => (itemsR v).bind (·.mapM tierOf) }

def modelOf : String × Spec.Json → Option Spec.ModelCfg
  | (name, j) => do
    let c ← j.field? "capabilities"
    let capabilities : Spec.Capabilities :=
      { tools := ← c.getBool "tools", vision := ← c.getBool "vision",
        reasoning := ← c.getBool "reasoning", context := ← c.getNat "context",
        maxOutput := ← c.getNat "max_output", embeddings := (c.getBool "embeddings").getD false }
    let efforts ← match j.field? "efforts" with
      | none => some []
      | some v => v.members?.bind effortsOf
    pure { name, capabilities, efforts, price := ← (j.field? "price").bind priceOf,
           bytesPerToken := ← optRatio j "bytes_per_token" }

def deploymentOf (j : Spec.Json) : Option Spec.DeploymentCfg := do
  let accountScope ← optOf (fun v => v.str?.filter (!·.isEmpty)) j "account_scope"
  let modelRule ← optOf ruleOf j "model_rule"
  let fr ← optOf (fun v => reasoningOf v.str?) j "foreign_reasoning"
  pure { accountScope, modelRule, foreignReasoning := fr.getD .drop,
         requestTail := ← boolOr j "request_tail" false,
         model := ← j.getStr "model", provider := ← j.getStr "provider", name := ← j.getStr "name",
         issuer := ← j.getStr "issuer", accountBound := ← boolOr j "account_bound" false,
         rpm := ← optNat j "rpm", tpm := ← optNat j "tpm", timeout := ← optRatio j "timeout",
         ttftTimeout := ← optRatio j "ttft_timeout" }

/-- `o`, or the error `msg`. -/
def need {α : Type} (o : Option α) (msg : String) : Except String α :=
  match o with
  | some a => .ok a
  | none => .error msg

/-- The first member of the object `j` whose name is not one of `ks`, refused by name; and a member
named twice. -/
def onlyMembers (j : Spec.Json) (ks : List String) (what : String) : Except String Unit :=
  let ms := (membersOf j).getD []
  match ms.find? (fun m => !ks.contains m.1) with
  | some (k, _) => .error ("unknown member \"" ++ k ++ "\" in " ++ what)
  | none =>
    match ks.find? (fun k => (ms.filter (·.1 == k)).length > 1) with
    | some k => .error ("duplicate member \"" ++ k ++ "\" in " ++ what)
    | none => .ok ()

/-- The name of the first member of `j` that is one of `forms`. -/
def formOf (j : Spec.Json) (forms : List String) : Option String :=
  (((membersOf j).getD []).find? (fun m => forms.contains m.1)).map (·.1)

def condForms : List String :=
  ["needs", "input_at_least", "price_in_at_most", "price_out_at_most", "latency_at_most", "key", "key_tag",
   "classifier", "budget", "not", "and", "or"]

def condOf : Nat → Spec.Json → Except String Spec.Cond
  | _, .str "always" => .ok .always
  | _, .str "turn_boundary" => .ok .turnBoundary
  | _, .str "tool_loop" => .ok .toolLoop
  | 0, _ => .error "a condition nested too deep"
  | n + 1, j => do
    let some f := formOf j condForms | match membersOf j with
      | some ((k, _) :: _) => .error ("unknown member \"" ++ k ++ "\" in a condition")
      | _ => .error "a condition that is not one of its forms"
    onlyMembers j [f] "a condition"
    let v ← need (j.field? f) "a condition without its value"
    let bad := "a condition " ++ f ++ " of the wrong type"
    match f with
    | "needs" => need ((capOf v.str?).map .needs) bad
    | "input_at_least" => need (v.nat?.map .inputAtLeast) bad
    | "price_in_at_most" => need ((ratioOf v).map .priceInAtMost) bad
    | "price_out_at_most" => need ((ratioOf v).map .priceOutAtMost) bad
    | "latency_at_most" => need (v.nat?.map .latencyAtMost) bad
    | "key" => need (v.str?.map .key) bad
    | "key_tag" => need (v.str?.map .keyTag) bad
    | "classifier" => need (v.str?.map .classifier) bad
    | "budget" =>
      onlyMembers v ["scope", "limit", "remaining_below", "used_at_least", "reached"] "a budget condition"
      need (do
        let sc ← match v.getStr "scope" with
          | some "user" => some Spec.Scope.user
          | some "account" => some .account
          | _ => none
        let t ← match v.field? "remaining_below", v.field? "used_at_least", v.getBool "reached" with
          | some x, _, _ => (ratioOf x).map .remainingBelow
          | _, some x, _ => (ratioOf x).map .usedAtLeast
          | _, _, some true => some .reached
          | _, _, _ => none
        pure (.budget sc (← v.getStr "limit") t)) bad
    | "not" => return .not (← condOf n v)
    | "and" =>
      match v with
      | .arr (.cons a (.cons b .nil)) => return .and (← condOf n a) (← condOf n b)
      | _ => .error bad
    | "or" =>
      match v with
      | .arr (.cons a (.cons b .nil)) => return .or (← condOf n a) (← condOf n b)
      | _ => .error bad
    | _ => .error bad

def leafOf (j : Spec.Json) : Option Spec.Leaf :=
  match j.getStr "deployment", j.getStr "model" with
  | some d, _ => some (.deployment d)
  | none, some m => some (.model m)
  | none, none => none

def strategyForms : List String :=
  ["deployment", "model", "ref", "guard", "first", "weighted", "single", "fallback", "loadbalance",
   "conditional", "decision_model"]

/- A strategy, read by member name in any order; a member its form does not have is refused by
name. -/
mutual
def strategyOf : Nat → Spec.Json → Except String Spec.Strategy
  | 0, _ => .error "a strategy nested too deep"
  | n + 1, j => do
    let some f := formOf j strategyForms | match membersOf j with
      | some ((k, _) :: _) => .error ("unknown member \"" ++ k ++ "\" in a strategy")
      | some [] => .error "a strategy without a form"
      | none => .error "a strategy that is not an object"
    let bad := "a strategy " ++ f ++ " of the wrong type"
    let v ← need (j.field? f) bad
    match f with
    | "deployment" | "model" =>
      onlyMembers j ["deployment", "model"] "a strategy"
      need ((leafOf j).map .leaf) bad
    | "ref" => onlyMembers j ["ref"] "a strategy"; need (v.str?.map .ref) bad
    | "guard" =>
      onlyMembers j ["guard", "then"] "a strategy"
      return .guard (← condOf n v) (← strategyOf n (← need (j.field? "then") "a guard without then"))
    | "first" => onlyMembers j ["first"] "a strategy"; return .first (← optionsOf n v)
    | "weighted" => onlyMembers j ["weighted"] "a strategy"; return .weighted (← weightsOf n v)
    | "single" => onlyMembers j ["single"] "a strategy"; need ((leafOf v).map .single) bad
    | "fallback" => onlyMembers j ["fallback"] "a strategy"; return .fallback (← optionsOf n v)
    | "loadbalance" => onlyMembers j ["loadbalance"] "a strategy"; return .loadbalance (← weightsOf n v)
    | "conditional" =>
      onlyMembers j ["conditional", "otherwise"] "a strategy"
      return .conditional (← branchesOf n v) (← optionsOf n ((j.field? "otherwise").getD (.arr .nil)))
    | "decision_model" =>
      onlyMembers j ["decision_model", "choices", "otherwise"] "a strategy"
      let c ← need v.str? bad
      let ch ← need (j.field? "choices") "a decision_model without choices"
      return .decisionModel c (← choicesOf n ((ch.members?).getD .nil))
        (← optionsOf n ((j.field? "otherwise").getD (.arr .nil)))
    | _ => .error bad

def optionsOf : Nat → Spec.Json → Except String Spec.Strategy.Options
  | 0, _ => .error "a strategy nested too deep"
  | _ + 1, .arr .nil => .ok .nil
  | n + 1, .arr (.cons s t) => return .cons (← strategyOf n s) (← optionsOf n (.arr t))
  | _, _ => .error "strategy options that are not an array"

def weightsOf : Nat → Spec.Json → Except String Spec.Strategy.Weights
  | 0, _ => .error "a strategy nested too deep"
  | _ + 1, .arr .nil => .ok .nil
  | n + 1, .arr (.cons w t) => do
    onlyMembers w ["weight", "then"] "a weight"
    return .cons (← need ((w.field? "weight").bind ratioOf) "a weight without its weight")
      (← strategyOf n (← need (w.field? "then") "a weight without then")) (← weightsOf n (.arr t))
  | _, _ => .error "weights that are not an array"

def branchesOf : Nat → Spec.Json → Except String Spec.Strategy.Branches
  | 0, _ => .error "a strategy nested too deep"
  | _ + 1, .arr .nil => .ok .nil
  | n + 1, .arr (.cons b t) => do
    onlyMembers b ["if", "then"] "a branch"
    return .cons (← condOf n (← need (b.field? "if") "a branch without if"))
      (← strategyOf n (← need (b.field? "then") "a branch without then")) (← branchesOf n (.arr t))
  | _, _ => .error "branches that are not an array"

def choicesOf : Nat → Spec.Json.Members → Except String Spec.Strategy.Choices
  | 0, _ => .error "a strategy nested too deep"
  | _ + 1, .nil => .ok .nil
  | n + 1, .cons k v t => return .cons k (← strategyOf n v) (← choicesOf n t)
end

def stickOf : Option String → Option Spec.Stick
  | none | some "turn" => some .turn
  | some "chat" => some .chat
  | some "request" => some .request
  | _ => none

def routeOf : String × Spec.Json → Option Spec.RouteCfg
  | (name, j) => do
    pure { name, strategy := ← (j.field? "strategy").bind fun v => (strategyOf 1000 v).toOption,
           stick := ← stickOf (j.getStr "stick"), on := ← strsOr j "on", retries := ← natOr j "retries" }

def periodOf : Option String → Option Spec.Period
  | some "day" => some .day
  | some "week" => some .week
  | some "month" => some .month
  | some "total" => some .total
  | _ => none

def keyOf : String × Spec.Json → Option Spec.KeyCfg
  | (name, j) => do
    let budget ← match j.field? "budget" with
      | none | some .null => some none
      | some b => do pure (some ⟨← (b.field? "usd").bind ratioOf, ← periodOf (b.getStr "period")⟩)
    pure { name, routes := ← strsOr j "routes", budget, rpm := ← optNat j "rpm", tpm := ← optNat j "tpm",
           expires := ← optNat j "expires", tags := ← strsOr j "tags" }

def named {α : Type} (f : String × Spec.Json → Option α) (j : Spec.Json) (k : String) : Option (List α) :=
  (j.field? k).bind membersOf |>.bind (·.mapM f)

def configOf (j : Spec.Json) : Option Spec.Config := do
  let h ← j.field? "health"
  let o := (j.field? "request_overrides").getD (.obj .nil)
  pure { version := ← j.getNat "version", providers := ← named providerOf j "providers",
         models := ← named modelOf j "models",
         deployments := ← (getArrR j "deployments").bind (·.mapM deploymentOf),
         routes := ← named routeOf j "routes",
         health := ⟨← h.getNat "allowed_fails", ← h.getNat "cooldown_seconds"⟩,
         keys := ← named keyOf j "keys",
         overrides := { order := ← boolOr o "order" false, allowFallbacks := ← boolOr o "allow_fallbacks" false,
                        sort := ← boolOr o "sort" false, maxPrice := ← boolOr o "max_price" false,
                        requireParameters := ← boolOr o "require_parameters" false,
                        dataCollection := ← boolOr o "data_collection" false } }

def attemptOf (j : Spec.Json) : Option Spec.Attempt := do
  let name ← j.getStr "class"
  let cls ← Spec.errorClasses.find? (·.name == name)
  let message := (j.getStr "message").getD ""
  let e : Spec.NeutralError :=
    ⟨cls, cls.status, message, .gateway "attempt", cls.retryable, none, none, none⟩
  pure ⟨← j.getStr "deployment", e⟩

def healthOf (j : Spec.Json) : Option Spec.HealthEntry := do
  pure { deployment := ← j.getStr "deployment", pausedUntil := ← optNat j "paused_until",
         failures := ← match getArrR j "failures" with
           | none => some []
           | some l => l.mapM (·.nat?),
         latencyMs := ← optNat j "latency_ms", requests := ← natOr j "requests", tokens := ← natOr j "tokens" }

def listOr {α : Type} (f : Spec.Json → Option α) (j : Spec.Json) (k : String) : Option (List α) :=
  match j.field? k with
  | some (.arr is) => ((itemsA #[] is).mapM f).map Array.toList
  | _ => some []

def askOf (j : Spec.Json) : Option Spec.RouteAsk := do
  let m := (j.field? "meter").getD (.obj .nil)
  pure { secret := ← j.getStr "secret",
         key := ← j.getStr "key", request := ← j.field? "request",
         attempts := ← listOr attemptOf j "attempts", health := ← listOr healthOf j "health",
         meter := ⟨← ((m.field? "spent").map ratioOf).getD (some ⟨0, 1⟩), ← natOr m "requests",
                   ← natOr m "tokens"⟩,
         now := ← j.getNat "now", random := ← j.getNat "random", classifier := j.getStr "classifier" }

def queryOf (j : Spec.Json) : Option Spec.RouteQuery := do
  let c ← (j.field? "config").bind configOf
  pure ((← askOf j).query c)

def windowKindOf : Spec.Json → Option Spec.WindowKind
  | .str "calendar_day" => some .calendarDay
  | .str "calendar_month" => some .calendarMonth
  | j => match j.getNat "rolling_hours", j.getNat "rolling_days" with
    | some n, _ => some (.rollingHours n)
    | _, some n => some (.rollingDays n)
    | _, _ => none

def unitOf : Spec.Json → Option Spec.BillingUnit
  | .str "usd" => some .usd
  | .str "tokens" => some .tokens
  | .str "requests" => some .requests
  | j => (j.field? "credits").bind ratioOf |>.map .credits

def ratioOr (j : Spec.Json) (k : String) : Option Spec.Ratio := (optRatio j k).map (·.getD ⟨0, 1⟩)

def limitOf (j : Spec.Json) : Option Spec.LimitCfg := do
  pure { name := ← j.getStr "name", window := ← (j.field? "window").bind windowKindOf,
         amount := ← (j.field? "amount").bind ratioOf }

def optStrs (j : Spec.Json) (k : String) : Option (Option (List String)) :=
  match j.field? k with
  | none | some .null => some none
  | some v => ((itemsR v).bind strs).map some

def planOf : String × Spec.Json → Option Spec.PlanCfg
  | (name, j) => do
    pure { name, limits := ← listOr limitOf j "limits", rpm := ← optNat j "rpm", tpm := ← optNat j "tpm",
           routes := ← optStrs j "routes", overdraft := ← ratioOr j "overdraft",
           prepaid := ← boolOr j "prepaid" false }

def accountOf : String × Spec.Json → Option Spec.AccountCfg
  | (id, j) => do
    pure { id, limits := ← listOr limitOf j "limits", overdraft := ← ratioOr j "overdraft",
           frozen := ← boolOr j "frozen" false, anchor := ← natOr j "anchor" }

def userOf : String × Spec.Json → Option Spec.UserCfg
  | (id, j) => do
    pure { id, plan := ← j.getStr "plan", account := j.getStr "account", limits := ← listOr limitOf j "limits",
           rpm := ← optNat j "rpm", tpm := ← optNat j "tpm", frozen := ← boolOr j "frozen" false,
           anchor := ← natOr j "anchor" }

def userKeyOf : String × Spec.Json → Option Spec.UserKeyCfg
  | (key, j) => do pure { key, user := ← j.getStr "user", routes := ← optStrs j "routes" }

def extrasOf (j : Spec.Json) : Option Spec.ExtraPrice := do
  pure { perImage := ← ratioOr j "per_image", perAudioSecond := ← ratioOr j "per_audio_second",
         perToolCall := ← ((j.field? "per_tool_call").bind membersOf).getD [] |>.mapM
           fun (t, v) => (ratioOf v).map (⟨t, ·⟩),
         perRequest := ← ratioOr j "per_request" }

def namedPriceOf : String × Spec.Json → Option Spec.NamedPrice
  | (name, j) => do pure ⟨name, ⟨← (j.field? "tokens").bind priceOf, ← extrasOf j⟩⟩

def namedOr {α : Type} (f : String × Spec.Json → Option α) (j : Spec.Json) (k : String) : Option (List α) :=
  if (j.field? k).isNone then some [] else named f j k

def billingOf (j : Spec.Json) : Option Spec.Billing := do
  let p := (j.field? "prices").getD (.obj .nil)
  pure { unit := ← (j.field? "unit").bind unitOf, plans := ← named planOf j "plans",
         accounts := ← namedOr accountOf j "accounts", users := ← namedOr userOf j "users",
         keys := ← namedOr userKeyOf j "keys", defaultPlan := j.getStr "default_plan",
         prices := ⟨← ratioOr p "markup_percent", ← namedOr namedPriceOf p "models",
                    ← namedOr namedPriceOf p "routes"⟩,
         costs := ← namedOr (fun (m, v) => (extrasOf v).map (⟨m, ·⟩)) j "costs" }

def userRefOf (j : Spec.Json) : Option Spec.UserRef :=
  match (j.field? "user").map fun u => (u.getStr "id", u.getStr "key") with
  | some (some u, _) => some (.id u)
  | some (none, some k) => some (.key k)
  | _ => none

def spendOf (j : Spec.Json) : Option Spec.WindowSpend := do
  let sc ← match j.getStr "scope" with
    | some "user" => some Spec.Scope.user
    | some "account" => some .account
    | _ => none
  pure ⟨sc, ← j.getStr "limit", ← j.getNat "start", ← (j.field? "spent").bind ratioOf⟩

def amountOf : Spec.Json → Option Spec.Amount
  | .num m e => some ⟨m, 10 ^ e⟩
  | j => do
    let n ← match j.field? "num" with
      | some (.num m 0) => some m
      | _ => none
    pure ⟨n, ← j.getNat "den"⟩

def billingAskOf (j : Spec.Json) : Option Spec.BillingAsk := do
  let balance ← match j.field? "balance" with
    | none | some .null => some none
    | some v => (amountOf v).map some
  pure ⟨← userRefOf j, ← listOr spendOf j "counters", balance, ← natOr j "requests", ← natOr j "tokens"⟩

def admitOf (j : Spec.Json) : Option Spec.Input := do
  let q ← (j.field? "route_query").bind queryOf
  let b ← (j.field? "billing").bind billingOf
  pure (.admit q ((← billingAskOf j).query b))

def admitEmbeddingsOf (j : Spec.Json) : Option Spec.Input := do
  let q ← (j.field? "route_query").bind queryOf
  let b ← (j.field? "billing").bind billingOf
  pure (.admitEmbeddings q ((← billingAskOf j).query b))

def labelsOf (j : Spec.Json) : Option (List (String × String)) :=
  ((getArrR j "labels").getD []).mapM fun v => match itemsR v with
    | some [k, x] => do pure (← k.str?, ← x.str?)
    | _ => none

def chargeQueryOf (j : Spec.Json) : Option Spec.ChargeQuery := do
  pure ⟨← userRefOf j, ← j.getStr "route", ← j.getStr "deployment", ← responseOf j,
     ← j.getStr "request_id", ← j.getNat "time", ← labelsOf j⟩

def scopeOf : Option String → Option Spec.Scope
  | some "user" => some .user
  | some "account" => some .account
  | _ => none

def phaseOf : Option String → Option Spec.StreamPhase
  | some "streaming" => some .streaming
  | some "completed" => some .completed
  | some "interrupted" => some .interrupted
  | some "failed" => some .failed
  | _ => none

/-- A stream report as `app stream` prints it under `"stream_report"`. -/
def streamReportOf (j : Spec.Json) : Option Spec.StreamReport := do
  let u ← j.field? "usage"
  let input ← optOf (fun x => do pure (⟨← x.getNat "input", ← x.getNat "cache_read", ← x.getNat "cache_write"⟩ :
    Spec.InputTokens)) u "input"
  let output ← optOf (fun x => do pure (⟨← x.getNat "output", ← x.getNat "reasoning"⟩ : Spec.OutputTokens)) u "output"
  pure ⟨⟨input, output⟩, ← j.getNat "images", ← listOr (fun t => do pure ⟨← t.getStr "tool", ← t.getNat "calls"⟩) j
    "tool_calls", ← j.getNat "forwarded", ← phaseOf (j.getStr "phase")⟩

/-- `chargeAnswer`'s query: `charge`'s members, the client's `request`, and the answer: a stream
session's `report`, else the provider's answer whole (`response` | `stream`). -/
def answerQueryOf (j : Spec.Json) : Option Spec.AnswerQuery := do
  let a ← match j.field? "report" with
    | some r => (streamReportOf r).map .stream
    | none => (responseOf j).map .whole
  pure ⟨← userRefOf j, ← j.getStr "route", ← j.getStr "deployment", ← j.field? "request", a,
    ← j.getStr "request_id", ← j.getNat "time", ← labelsOf j⟩

/-- `charge`: with the client's `request`, `chargeAnswer`; without it, `charge` of the raw answer. -/
def chargeOf (j : Spec.Json) : Option Spec.Input := do
  let c ← (j.field? "config").bind configOf
  let b ← (j.field? "billing").bind billingOf
  match j.field? "request" with
  | some _ => pure (.chargeAnswer c b (← answerQueryOf j))
  | none => pure (.charge c b (← chargeQueryOf j))

def windowRefOf (j : Spec.Json) : Option Spec.WindowRef := do
  pure ⟨← scopeOf (j.getStr "scope"), ← j.getStr "owner", ← j.getStr "limit", ← j.getNat "start",
    ← j.getNat "resets_at"⟩

/-- Whose balance: `{"scope", "id"}` (a record's `balance` is printed as `{"scope", "owner"}`). -/
def ownerOf (j : Spec.Json) : Option (Spec.Scope × String) := do
  let o ← match j.getStr "id" with
    | some i => some i
    | none => j.getStr "owner"
  pure (← scopeOf (j.getStr "scope"), o)

def usageOf (j : Spec.Json) : Option Spec.UsageRecord := do
  pure ⟨← natOr j "input", ← natOr j "cache_read", ← natOr j "cache_write", ← natOr j "output",
    ← natOr j "reasoning"⟩

def sourceOf : Spec.Json → Option Spec.PriceSource
  | .str "count" => some .count
  | j => match j.getStr "route", j.getStr "model", (j.field? "markup").bind ratioOf with
    | some n, _, _ => some (.route n)
    | _, some n, _ => some (.model n)
    | _, _, some p => some (.markup p)
    | _, _, _ => none

def recordOf (j : Spec.Json) : Option Spec.ChargeRecord := do
  let m := (j.field? "metered").getD (.obj .nil)
  let parts ← match j.field? "estimated_parts" with
    | none => some []
    | some v => (itemsR v).bind strs
  pure ⟨← j.getStr "request_id", ← j.getStr "user", ← j.getStr "plan", j.getStr "account", ← j.getStr "route",
    ← j.getStr "deployment", ← j.getStr "model",
    ⟨← usageOf ((m.field? "tokens").getD (.obj .nil)), ← natOr m "images", ← ratioOr m "audio_seconds",
      ← listOr (fun t => do pure ⟨← t.getStr "tool", ← t.getNat "calls"⟩) m "tool_calls"⟩,
    ← (j.field? "cost").bind ratioOf, ← optNat j "cost_tier", ← (j.field? "charge").bind ratioOf,
    ← (j.field? "unit").bind unitOf, ← (j.field? "source").bind sourceOf, ← optNat j "charge_tier",
    ← listOr windowRefOf j "windows", ← optOf ownerOf j "balance", ← labelsOf j,
    ⟨parts.contains "input", parts.contains "output"⟩⟩

def counterOf (j : Spec.Json) : Option Spec.Counter := do
  pure ⟨← (j.field? "window").bind windowRefOf, ← (j.field? "spent").bind ratioOf⟩

def opOf (j : Spec.Json) : Option Spec.BalanceOp := do
  pure ⟨← j.getStr "op_id", ← (j.field? "owner").bind ownerOf, ← (j.field? "amount").bind amountOf⟩

def markOf (j : Spec.Json) : Option Spec.Mark := do
  let k ← match j.getStr "kind" with
    | some "warning" => some Spec.MarkKind.warning
    | some "reached" => some .reached
    | _ => none
  pure ⟨k, ← scopeOf (j.getStr "scope"), ← j.getStr "owner", ← j.getStr "limit", ← j.getNat "start"⟩

def ledgerOf (j : Spec.Json) : Option Spec.Ledger := do
  pure ⟨← listOr (fun r => do pure ⟨← (r.field? "record").bind recordOf, ← r.getNat "time"⟩) j "records",
    ← listOr counterOf j "counters",
    ← listOr (fun b => do pure ⟨← (b.field? "owner").bind ownerOf, ← (b.field? "amount").bind amountOf⟩) j "balances",
    ← listOr opOf j "ops", ← listOr markOf j "marks"⟩

def statusOf (j : Spec.Json) : Option Spec.WindowStatus := do
  pure ⟨← scopeOf (j.getStr "scope"), ← j.getStr "owner", ← j.getStr "limit",
    ← (j.field? "window").bind windowKindOf, ← j.getNat "start", ← j.getNat "resets_at",
    ← (j.field? "spent").bind ratioOf, ← (j.field? "amount").bind ratioOf, ← ratioOr j "overdraft"⟩

/-- A refusal as one tagged member. -/
def refusalOf (j : Spec.Json) : Option Spec.BillingRefusal :=
  match membersOf j with
  | some [("unknown_key", v)] => v.str?.map .unknownKey
  | some [("unknown_user", v)] => v.str?.map .unknownUser
  | some [("frozen", v)] => do pure (.frozen (← scopeOf (v.getStr "scope")) (← v.getStr "owner"))
  | some [("route_not_in_plan", v)] => do pure (.routeNotInPlan (← v.getStr "route") (← v.getStr "plan"))
  | some [("route_not_in_key", v)] => v.str?.map .routeNotInKey
  | some [("rpm_reached", v)] => do pure (.rpmReached (← v.getNat "limit") (← v.getNat "resets_at"))
  | some [("tpm_reached", v)] => do pure (.tpmReached (← v.getNat "limit") (← v.getNat "resets_at"))
  | some [("limit_reached", v)] => (statusOf v).map .limitReached
  | some [("balance_exhausted", v)] => do
    pure (.balanceExhausted (← scopeOf (v.getStr "scope")) (← v.getStr "owner")
      (← (v.field? "balance").bind amountOf) (← ratioOr v "overdraft"))
  | _ => none

def eventOf (j : Spec.Json) : Option Spec.LedgerEvent :=
  match membersOf j with
  | some [("charged", v)] => do pure (.charged (← (v.field? "record").bind recordOf) (← v.getNat "time"))
  | some [("balance_op", v)] => (opOf v).map .balanceOp
  | some [("refused", v)] => do
    pure (.refused (← v.getStr "request_id") (← v.getStr "user") (← v.getStr "route")
      (← (v.field? "refusal").bind refusalOf))
  | _ => none

def ledgerStepOf (j : Spec.Json) : Option Spec.Input := do
  let s := (j.field? "settings").getD (.obj .nil)
  pure (.ledgerStep (← (j.field? "config").bind configOf) (← (j.field? "billing").bind billingOf)
    ⟨← optOf ratioOf s "balance_low", ← boolOr s "usage_recorded" false⟩
    (← ledgerOf ((j.field? "slice").getD (.obj .nil))) (← (j.field? "event").bind eventOf))

def usageViewOf (j : Spec.Json) : Option Spec.Input := do
  pure (.usageView (← (j.field? "config").bind configOf) (← (j.field? "billing").bind billingOf)
    (← userRefOf j) (← listOr counterOf j "counters") (← optOf amountOf j "balance") (← j.getNat "now"))

def groupingOf : Spec.Json → Option Spec.Grouping
  | .str "user" => some .user
  | .str "account" => some .account
  | .str "plan" => some .plan
  | .str "model" => some .model
  | .str "route" => some .route
  | .str "deployment" => some .deployment
  | .str "day" => some .day
  | j => (j.getStr "label").map .label

def reportOf (j : Spec.Json) : Option Spec.Input := do
  pure (.report (← listOr (fun r => do pure ⟨← (r.field? "record").bind recordOf, ← r.getNat "time"⟩) j "rows")
    (← j.getNat "from") (← j.getNat "to") (← (j.field? "group").bind groupingOf))

def sumsOf (j : Spec.Json) : Option Spec.ReportSums := do
  pure ⟨← natOr j "requests", ← usageOf ((j.field? "tokens").getD (.obj .nil)), ← (j.field? "cost").bind ratioOf,
    ← listOr (fun c => do pure ⟨← (c.field? "unit").bind unitOf, ← (c.field? "charge").bind ratioOf⟩) j "charges"⟩

def partOf (j : Spec.Json) : Option Spec.ReportPart := do
  let p := (j.field? "reported").getD j
  pure ⟨← listOr (fun g => do pure ⟨g.getStr "key", ← (g.field? "sums").bind sumsOf⟩) p "groups",
    ← (p.field? "total").bind sumsOf⟩


def propertyOf (j : Spec.Json) : Option Spec.Property :=
  match membersOf j with
  | some [("price_in_at_most", v)] => (ratioOf v).map .priceInAtMost
  | some [("price_out_at_most", v)] => (ratioOf v).map .priceOutAtMost
  | some [("needs_uses", .arr (.cons a (.cons b .nil)))] => do
    pure (.needsUses (← capOf a.str?) (← capOf b.str?))
  | some [("only_deployments", v)] => ((itemsR v).bind strs).map .onlyDeployments
  | some [("attempts_at_most", v)] => v.nat?.map .attemptsAtMost
  | _ => none

deriving instance Repr for Spec.Ratio, Spec.Capability, Spec.ErrorClass, Spec.ConfigProblem,
  Spec.ConfigError, Spec.UsageRecord, Spec.UsageError, Spec.SkipReason, Spec.Skip, Spec.SizeBand,
  Spec.PathStart, Spec.Step, Spec.PathEnd, Spec.Path, Spec.Property, Spec.Check, Spec.Scope,
  Spec.BillingProblem, Spec.BillingError, Spec.WindowKind, Spec.WindowStatus, Spec.BillingUnit,
  Spec.ToolCount, Spec.Metered, Spec.PriceSource, Spec.WindowRef, Spec.Estimated, Spec.ChargeRecord,
  Spec.ChargeError

def txt {α : Type} [Repr α] (a : α) : String := Std.Format.pretty (repr a) 100000

def targetText (t : Spec.Target) (state : String) : String :=
  t.deployment ++ " " ++ t.provider ++ " " ++ t.model ++ " " ++ t.keyRef ++ "\n" ++ state

def decisionText : Spec.Decision → String
  | .send t st => "send " ++ targetText t st
  | .retry t st => "retry " ++ targetText t st
  | .next l t st => "next " ++ l ++ " " ++ targetText t st
  | .fail _ r => "fail " ++ toString r.status ++ "\n" ++ Impl.showJson r.body

def ratioJ (r : Spec.Ratio) : Spec.Json := objR [("num", Spec.Json.nat r.num), ("den", Spec.Json.nat r.den)]

def scopeJ : Spec.Scope → Spec.Json
  | .user => .str "user"
  | .account => .str "account"

def kindJ : Spec.WindowKind → Spec.Json
  | .calendarDay => .str "calendar_day"
  | .calendarMonth => .str "calendar_month"
  | .rollingHours n => objR [("rolling_hours", Spec.Json.nat n)]
  | .rollingDays n => objR [("rolling_days", Spec.Json.nat n)]

def unitJ : Spec.BillingUnit → Spec.Json
  | .usd => .str "usd"
  | .credits r => objR [("credits", ratioJ r)]
  | .tokens => .str "tokens"
  | .requests => .str "requests"

def optJ {α : Type} (f : α → Spec.Json) : Option α → Spec.Json
  | some a => f a
  | none => .null

def statusJ (w : Spec.WindowStatus) : Spec.Json :=
  objR [("scope", scopeJ w.scope), ("owner", .str w.owner), ("limit", .str w.limit),
    ("window", kindJ w.window), ("start", Spec.Json.nat w.start), ("resets_at", Spec.Json.nat w.resetsAt),
    ("spent", ratioJ w.spent), ("amount", ratioJ w.amount), ("overdraft", ratioJ w.overdraft)]

def decisionJ : Spec.Decision → Spec.Json
  | .send t st => objR [("send", targetJ t st)]
  | .retry t st => objR [("retry", targetJ t st)]
  | .next l t st => objR [("next", objR [("from", .str l), ("target", targetJ t st)])]
  | .fail _ r => objR [("fail", objR [("status", Spec.Json.nat r.status), ("body", r.body)])]
where
  targetJ (t : Spec.Target) (st : String) : Spec.Json :=
    objR [("deployment", .str t.deployment), ("provider", .str t.provider), ("model", .str t.model),
      ("key", .str t.keyRef), ("state", .str st)]

def usageJ (u : Spec.UsageRecord) : Spec.Json :=
  objR [("input", Spec.Json.nat u.input), ("cache_read", Spec.Json.nat u.cacheRead),
    ("cache_write", Spec.Json.nat u.cacheWrite), ("output", Spec.Json.nat u.output),
    ("reasoning", Spec.Json.nat u.reasoning)]

def sourceJ : Spec.PriceSource → Spec.Json
  | .route n => objR [("route", .str n)]
  | .model n => objR [("model", .str n)]
  | .markup p => objR [("markup", ratioJ p)]
  | .count => .str "count"

def windowRefJ (w : Spec.WindowRef) : Spec.Json :=
  objR [("scope", scopeJ w.scope), ("owner", .str w.owner), ("limit", .str w.limit),
    ("start", Spec.Json.nat w.start), ("resets_at", Spec.Json.nat w.resetsAt)]

def recordJ (r : Spec.ChargeRecord) : Spec.Json :=
  objR ([("request_id", .str r.requestId), ("user", .str r.user), ("plan", .str r.plan),
    ("account", optJ .str r.account), ("route", .str r.route), ("deployment", .str r.deployment),
    ("model", .str r.model),
    ("metered", objR [("tokens", usageJ r.metered.tokens), ("images", Spec.Json.nat r.metered.images),
      ("audio_seconds", ratioJ r.metered.audioSeconds),
      ("tool_calls", arrR (r.metered.toolCalls.map fun t =>
        objR [("tool", .str t.tool), ("calls", Spec.Json.nat t.calls)]))]),
    ("cost", ratioJ r.cost), ("cost_tier", optJ Spec.Json.nat r.costTier), ("charge", ratioJ r.charge),
    ("unit", unitJ r.unit), ("source", sourceJ r.source), ("charge_tier", optJ Spec.Json.nat r.chargeTier),
    ("windows", arrR (r.windows.map windowRefJ)),
    ("balance", optJ (fun (sc, o) => objR [("scope", scopeJ sc), ("owner", .str o)]) r.balance),
    ("labels", arrR (r.labels.map fun (k, v) => arrR [.str k, .str v]))]
    ++ (let parts := (if r.estimated.input then ["input"] else []) ++ (if r.estimated.output then ["output"] else [])
        if parts.isEmpty then [] else [("estimated", .bool true), ("estimated_parts", arrR (parts.map .str))]))

def reasonJ (r : Spec.BillingRefusal) : Spec.Json :=
  let (status, type, code, rule, lim, reset) := r.shown
  objR [("status", Spec.Json.nat status), ("type", .str type), ("code", .str code),
    ("rule", .str rule), ("limit", lim), ("resets_at", reset),
    ("window", match r with | .limitReached w => statusJ w | _ => .null)]

def amountJ (a : Spec.Amount) : Spec.Json := objR [("num", .num a.num 0), ("den", Spec.Json.nat a.den)]

def ownerJ (o : Spec.Scope × String) : Spec.Json := objR [("scope", scopeJ o.1), ("id", .str o.2)]

def rowJ (r : Spec.LedgerRecord) : Spec.Json := objR [("record", recordJ r.record), ("time", Spec.Json.nat r.time)]

def counterJ (c : Spec.Counter) : Spec.Json :=
  objR [("window", windowRefJ c.window), ("spent", ratioJ c.spent)]

def balanceJ (b : Spec.BalanceRow) : Spec.Json :=
  objR [("owner", ownerJ b.owner), ("amount", amountJ b.amount)]

def opJ (op : Spec.BalanceOp) : Spec.Json :=
  objR [("op_id", .str op.opId), ("owner", ownerJ op.owner), ("amount", amountJ op.amount)]

def markJ (m : Spec.Mark) : Spec.Json :=
  objR [("kind", .str (match m.kind with | .warning => "warning" | .reached => "reached")),
    ("scope", scopeJ m.scope), ("owner", .str m.owner), ("limit", .str m.limit), ("start", Spec.Json.nat m.start)]

def ledgerJ (L : Spec.Ledger) : Spec.Json :=
  objR [("records", arrR (L.records.map rowJ)), ("counters", arrR (L.counters.map counterJ)),
    ("balances", arrR (L.balances.map balanceJ)), ("ops", arrR (L.ops.map opJ)),
    ("marks", arrR (L.marks.map markJ))]

def writeJ : Spec.LedgerWrite → Spec.Json
  | .insertRecord r => objR [("insert_record", rowJ r)]
  | .upsertCounter c => objR [("upsert_counter", counterJ c)]
  | .upsertBalance b => objR [("upsert_balance", balanceJ b)]
  | .insertOp op => objR [("insert_op", opJ op)]
  | .insertMark m => objR [("insert_mark", markJ m)]

def hookJ (type : String) (data : List (String × Spec.Json)) : Spec.Json :=
  objR [("type", .str type), ("data", objR data)]

def webhookJ : Spec.Webhook → Spec.Json
  | .limitWarning rid u w sp am un => hookJ "limit.warning" [("request_id", .str rid), ("user", .str u),
      ("window", windowRefJ w), ("spent", ratioJ sp), ("limit", ratioJ am), ("unit", unitJ un)]
  | .limitReached rid u w sp am un => hookJ "limit.reached" [("request_id", .str rid), ("user", .str u),
      ("window", windowRefJ w), ("spent", ratioJ sp), ("limit", ratioJ am), ("unit", unitJ un)]
  | .balanceLow id o bal th un => hookJ "balance.low" [("id", .str id), ("owner", ownerJ o),
      ("balance", amountJ bal), ("threshold", ratioJ th), ("unit", unitJ un)]
  | .requestRefused rid u route st r => hookJ "request.refused" [("request_id", .str rid), ("user", .str u),
      ("route", .str route), ("status", Spec.Json.nat st), ("refusal", reasonJ r)]
  | .usageRecorded r => objR [("type", .str "usage.recorded"), ("data", rowJ r)]

def useJ (u : Spec.WindowUse) : Spec.Json :=
  objR [("status", statusJ u.status), ("remaining", amountJ u.remaining)]

def headersJ (h : Spec.ChargeHeaders) : Spec.Json :=
  objR [("cost", ratioJ h.cost), ("charge", ratioJ h.charge), ("unit", unitJ h.unit),
    ("charged", .bool h.charged), ("tightest", optJ useJ h.tightest), ("balance", optJ amountJ h.balance),
    ("deployment", .str h.deployment), ("user", .str h.user)]

def sumsJ (s : Spec.ReportSums) : Spec.Json :=
  objR [("requests", Spec.Json.nat s.requests), ("tokens", usageJ s.tokens), ("cost", ratioJ s.cost),
    ("charges", arrR (s.charges.map fun c => objR [("unit", unitJ c.unit), ("charge", ratioJ c.charge)]))]

/-- A charge error; an invalid usage count is `usage_invalid` with the count's path. -/
def chargeErrorJ (e : Spec.ChargeError) : Spec.Json :=
  let plain := objR [("charge_error", .str (txt e))]
  match e with
  | .usage u =>
    match u with
    | .invalid f => objR [("charge_error", .str "usage_invalid"), ("field", .str f)]
    | .unknownDeployment _ => plain
    | .notReported => plain
    | .inconsistent _ => plain
    | .noAnswer => plain
  | .unknownUser _ => plain
  | .unknownKey _ => plain

/-- The billing and ledger commands' answers as one JSON value. -/
def billingJ : Spec.Obs → Option Spec.Json
  | .invalidConfig e => some (objR [("invalid_config", objR [("path", .str e.path),
      ("problem", .str (txt e.problem))])])
  | .invalidBilling e => some (objR [("invalid_billing", objR [("path", .str e.path),
      ("problem", .str (txt e.problem))])])
  | .admitted u d ws => some (objR [("admitted", objR [("user", .str u),
      ("decision", decisionJ d), ("windows", arrR (ws.map statusJ))])])
  | .billingRefused r reply =>
    some (objR [("refused", objR [("reason", reasonJ r),
      ("reply", objR [("status", Spec.Json.nat reply.status),
        ("headers", objR (reply.headers.map fun (k, v) => (k, .str v))), ("body", reply.body)])])])
  | .charged r => some (objR [("charged", recordJ r)])
  | .chargeError e => some (chargeErrorJ e)
  | .converted x => some (objR [("converted", ratioJ x)])
  | .notConvertible u => some (objR [("not_convertible", unitJ u)])
  | .window st e => some (objR [("window", objR [("start", Spec.Json.nat st),
      ("resets_at", Spec.Json.nat e)])])
  | .noWindow => some (objR [("no_window", .null)])
  | .ledgerStepped L ws hs h => some (objR [("ledger_stepped", objR [("slice", ledgerJ L),
      ("writes", arrR (ws.map writeJ)), ("webhooks", arrR (hs.map webhookJ)),
      ("headers", optJ headersJ h)])])
  | .ledgerError (.emptyId f) => some (objR [("ledger_error", objR [("empty_id", .str f)])])
  | .ledgerError (.zeroDenominator p) =>
    some (objR [("ledger_error", objR [("zero_denominator", .str p)])])
  | .usageViewed u ws t bal => some (objR [("usage_viewed", objR [("user", .str u),
      ("windows", arrR (ws.map useJ)), ("tightest", optJ useJ t), ("balance", optJ amountJ bal)])])
  | .unknownBillingUser (.id i) => some (objR [("unknown_billing_user", objR [("id", .str i)])])
  | .unknownBillingUser (.key k) => some (objR [("unknown_billing_user", objR [("key", .str k)])])
  | .loaded _ => some (objR [("loaded", .bool true)])
  | .noBilling => some (objR [("no_billing", .null)])
  | .reported gs t => some (objR [("reported", objR [("groups", .arr (gs.reverse.foldl
      (fun is g => .cons (objR [("key", optJ .str g.key), ("sums", sumsJ g.sums)]) is) .nil)),
      ("total", sumsJ t)])])
  | _ => none

def dialectName : Spec.Dialect → String
  | .chat => "chat"
  | .responses => "responses"
  | .anthropic => "anthropic"
  | .gemini => "gemini"
  | .interactions => "interactions"
  | .converse => "converse"
  | .cohere => "cohere"
  | .ollama => "ollama"

/-- A whole number as a JSON string (big values stay exact in Go). -/
def natS (n : Nat) : Spec.Json := .str (toString n)

def phaseName : Spec.StreamPhase → String
  | .streaming => "streaming"
  | .completed => "completed"
  | .interrupted => "interrupted"
  | .failed => "failed"

/-- A stream report (read back by `streamReportOf`). -/
def reportJ (r : Spec.StreamReport) : Spec.Json :=
  objR [("usage", objR [
      ("input", optJ (fun (x : Spec.InputTokens) => objR [("input", Spec.Json.nat x.input),
        ("cache_read", Spec.Json.nat x.cacheRead), ("cache_write", Spec.Json.nat x.cacheWrite)]) r.usage.input),
      ("output", optJ (fun (x : Spec.OutputTokens) => objR [("output", Spec.Json.nat x.output),
        ("reasoning", Spec.Json.nat x.reasoning)]) r.usage.output)]),
    ("images", Spec.Json.nat r.images),
    ("tool_calls", arrR (r.toolCalls.map fun t => objR [("tool", .str t.tool), ("calls", Spec.Json.nat t.calls)])),
    ("forwarded", Spec.Json.nat r.forwarded), ("phase", .str (phaseName r.phase))]

def render : Spec.Obs → String
  | .request r => r.path ++ "\n" ++ Impl.showJson r.body
  | .client r => toString r.status ++ "\n" ++ Impl.showJson r.body
  | .clientStream ps => String.join ps
  | .streamed _ ps _ => String.join ps
  | .error e => toString e.status ++ " " ++ e.message
  | .turn _ _ _ => "turn"
  | .refused _ _ => "refused"
  | .invalidConfig e => "invalid_config " ++ txt e
  | .routed d => decisionText d
  | .usage u c t => "usage " ++ txt u ++ "\ncost " ++ txt c ++ "\ntier " ++ txt t
  | .usageError e => "usage_error " ++ txt e
  | .noSuchRoute r => "no_such_route " ++ r
  | o@(.invalidBilling _) | o@(.admitted ..) | o@(.billingRefused ..) | o@(.charged _) | o@(.chargeError _)
  | o@(.converted _) | o@(.notConvertible _) | o@(.window ..) | o@.noWindow | o@(.ledgerStepped ..)
  | o@(.ledgerError _) | o@(.usageViewed ..) | o@(.unknownBillingUser _) | o@(.loaded _) | o@.noBilling
  | o@(.reported ..) => ((billingJ o).map Impl.showJson).getD ""
  | .chatRequest j => Impl.showJson (objR [("chat", j)])
  | .dialect d => Impl.showJson (objR [("dialect", .str (dialectName d))])
  | .unknownDeployment d => Impl.showJson (objR [("unknown_deployment", .str d)])
  | .meterValue v c => Impl.showJson (objR [("value", natS v),
      ("carry", objR [("num", natS c.num), ("den", natS c.den)])])
  | .streamReported r => Impl.showJson (objR [("stream_report", reportJ r)])
  | .explained ps cs =>
    "paths " ++ toString ps.length ++ "\n" ++ String.intercalate "\n" (ps.map txt)
      ++ "\n" ++ String.intercalate "\n" (cs.map txt)

/-- The value of a base64 byte: 254 for '=', 255 for a byte outside the alphabet. -/
def b64v (b : UInt8) : UInt8 :=
  if 65 ≤ b ∧ b ≤ 90 then b - 65 else if 97 ≤ b ∧ b ≤ 122 then b - 71
  else if 48 ≤ b ∧ b ≤ 57 then b + 4 else if b = 43 then 62 else if b = 47 then 63
  else if b = 61 then 254 else 255

/-- Base64 from the byte `i` on ('=' dropped wherever it is, as `Spec.base64Text`; 4 values give 3
bytes, a last 3 give 2, a last 2 give 1). `acc`: the `k` values read of the 4. -/
def bytesFrom (s : ByteArray) (i : Nat) (acc : UInt32) (k : UInt8) (out : ByteArray) : Option ByteArray :=
  if h : i < s.size then
    let v := b64v s[i]
    if v = 255 then none
    else if v = 254 then bytesFrom s (i + 1) acc k out
    else
      let acc := (acc <<< 6) ||| v.toUInt32
      if k = 3 then
        bytesFrom s (i + 1) 0 0 (((out.push (acc >>> 16).toUInt8).push (acc >>> 8).toUInt8).push acc.toUInt8)
      else bytesFrom s (i + 1) acc (k + 1) out
  else if k = 3 then some ((out.push (acc >>> 10).toUInt8).push (acc >>> 2).toUInt8)
  else if k = 2 then some (out.push (acc >>> 4).toUInt8)
  else some out
termination_by s.size - i

/-- Base64 in one pass over the bytes of `s`. -/
def bytesOf (s : String) : Option ByteArray :=
  bytesFrom s.toUTF8 0 0 0 (ByteArray.emptyWithCapacity (s.utf8ByteSize * 3 / 4 + 3))

/-- The reply stamp: `chatcmpl-<request_id>`, or `resp_<request_id>` for `"client": "responses"`,
created at `time`; request id "1" and time 0 when not given. -/
def stampOf (j : Spec.Json) : Spec.ReplyMeta :=
  ⟨(if j.getStr "client" = some "responses" then "resp_" else "chatcmpl-") ++ (j.getStr "request_id").getD "1",
   (j.getNat "time").getD 0⟩

def startOf (j : Spec.Json) : Option Spec.Input :=
  let mk := fun (p : Spec.Profile) (r : Spec.Json) (route : Option String) =>
    if j.getStr "client" = some "responses" then Spec.Input.streamStartAs .responses p r (stampOf j) route
    else Spec.Input.streamStart p r (stampOf j) route
  match j.field? "profile" with
  | some p => do pure (mk (← profileOf p) (← j.field? "request") none)
  | none => do
    let p ← ((j.field? "config").bind configOf).bind (EdgeGlue.profileAt · j)
    pure (mk p (← j.field? "request") (some ((j.getStr "state").getD "")))

def stepOf (j : Spec.Json) (st : Spec.StreamState) : Option Spec.Input :=
  match j.getStr "bytes", j.getStr "end", j.field? "error" with
  | some b, _, _ => (bytesOf b).map (.streamFeed st)
  | _, some "clean", _ => some (.streamFinish st .clean)
  | _, some "cut", _ => some (.streamFinish st .cut)
  | _, _, some e => do pure (.streamFinish st (.providerError ⟨← e.getNat "status", [], ← e.field? "body"⟩))
  | _, _, _ => none

def emit (o : Spec.Obs) : IO (Option Spec.StreamState) := do
  let out ← IO.getStdout
  let st ← match o with
    | .streamed st ps fb =>
      for p in ps do out.putStrLn (Impl.showJson (.str p))
      if let some e := fb then
        out.putStrLn (Impl.showJson (.obj (.cons "fallback" (Spec.Client.errorJson e) .nil)))
      pure (some st)
    | o => do out.putStrLn (render o); pure none
  out.putStrLn "."
  out.flush
  pure st

def stream : IO UInt32 := do
  let stdin ← IO.getStdin
  let first := Impl.readJson (← stdin.getLine)
  let some i := first.bind startOf
    | IO.eprintln "usage: app stream: a first line {profile, request} or {config, deployment, request, state}"; return 2
  let some st ← emit (Impl.run i) | return 0
  let j := first.getD .null
  let edge ← match EdgeGlue.loadOf (.obj (.cons "config" ((j.field? "config").getD .null)
      (.cons "edge" ((j.field? "edge_config").getD (.obj .nil)) .nil))) with
    | .ok e => pure e
    | .error e => IO.eprintln e; return 2
  let some opened := EdgeGlue.openOf edge j st | IO.eprintln "usage: app stream: the member edge"; return 2
  -- The state is taken out of `r` for each feed: the program then holds its only reference and
  -- updates it in place (a loop variable stays referenced until the iteration ends).
  let r ← IO.mkRef (some opened)
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some opened ← r.modifyGet (fun s => (s, none)) | return 0
    let j := Impl.readJson line
    if (j.bind (·.field? "report")).isSome then
      IO.println (render (Impl.run (.streamReport opened.report)))
      IO.println "."
      (← IO.getStdout).flush
      r.set (some opened)
      continue
    match opened with
    | .core st =>
      let some i := j.bind (stepOf · st)
        | IO.eprintln "usage: app stream: a line {bytes}, {end} or {error}"; return 2
      let some s ← emit (Impl.run i) | return 0
      r.set (some (.core s))
    | .edge v =>
      let some l := j.bind (EdgeGlue.lineOf bytesOf)
        | IO.eprintln "usage: app stream: a line {bytes}, {end} or {settled}"; return 2
      let (v, answer) := EdgeGlue.step Impl.readJson v l
      IO.println (Impl.showJson answer)
      IO.println "."
      (← IO.getStdout).flush
      r.set (some (.edge v))
  return 0

/-- A command through the handle `h` (looked up by the caller): its input as the plain command's,
without `config` and `billing`. -/
def handleInputOf (h : Spec.Handle) (cmd : String) (j : Spec.Json) : Option Spec.Input :=
  match cmd with
  | "route_h" => (askOf j).map (.routeH h)
  | "admit_h" => do pure (.admitH h (← (j.field? "route_query").bind askOf) (← billingAskOf j))
  | "charge_h" => match j.field? "request" with
    | some _ => (answerQueryOf j).map (.chargeAnswerH h)
    | none => (chargeQueryOf j).map (.chargeH h)
  | "ledger_step_h" => do
    let s := (j.field? "settings").getD (.obj .nil)
    pure (.ledgerStepH h ⟨← optOf ratioOf s "balance_low", ← boolOr s "usage_recorded" false⟩
      (← ledgerOf ((j.field? "slice").getD (.obj .nil))) (← (j.field? "event").bind eventOf))
  | "usage_view_h" => do
    pure (.usageViewH h (← userRefOf j) (← listOr counterOf j "counters") (← optOf amountOf j "balance")
      (← j.getNat "now"))
  | "chat_routed_h" => do
    let t ← h.config.target? (← j.getStr "deployment")
    pure (.chatRoutedH h t.profile (← j.field? "request"))
  | "reply_routed_h" => do
    let t ← h.config.target? (← j.getStr "deployment")
    pure (.replyRoutedH h t.profile (← j.field? "request") (stampOf j) (← responseOf j)
      ((j.getStr "state").getD ""))
  | "usage_h" => do pure (.usageH h (← j.getStr "deployment") (← responseOf j))
  | "explain_h" => do pure (.explainH h (← j.getStr "route") (← listOr propertyOf j "properties"))
  | "embeddings_routed_h" => do pure (.embeddingsRoutedH h (← j.getStr "deployment") (← j.field? "request"))
  | "route_embeddings_h" => (askOf j).map (.routeEmbeddingsH h)
  | "admit_embeddings_h" => do
    pure (.admitEmbeddingsH h (← (j.field? "route_query").bind askOf) (← billingAskOf j))
  | "dialect_of_h" => do pure (.dialectOfH h (← j.getStr "deployment"))
  | _ => none

/-- A digit string `[0-9]+` read as a natural number. -/
def digitsOf (s : String) : Option Nat :=
  if !s.isEmpty && s.all Char.isDigit then some (s.foldl (fun n c => 10 * n + (c.toNat - 48)) 0) else none

/-- The first object member of `j` named twice in its object, with its path, found by a loop (an
explicit stack: no stack depth that grows with the nesting). -/
def dupWhy (j : Spec.Json) : Option String := Id.run do
  let mut todo : Array (Spec.Json × String) := #[(j, "")]
  repeat
    match todo.back? with
    | none => return none
    | some (v, path) =>
      todo := todo.pop
      match v with
      | .obj ms =>
        let ps := pairs ms
        let mut seen : Std.HashSet String := {}
        for (k, _) in ps do
          if seen.contains k then
            return some ("duplicate member \"" ++ k ++ "\" at " ++ (if path.isEmpty then "the top" else path))
          seen := seen.insert k
        for (k, c) in ps.reverse do
          todo := todo.push (c, if path.isEmpty then k else path ++ "." ++ k)
      | .arr is =>
        let xs := itemsA #[] is
        let mut i := xs.size
        for c in xs.reverse do
          i := i - 1
          todo := todo.push (c, path ++ "[" ++ toString i ++ "]")
      | _ => pure ()
  return none

/-- Why a config's routes cannot be read: the first strategy refused, with its route. -/
def configWhy (j : Spec.Json) : Option String := do
  let rs ← ((j.field? "config").bind (·.field? "routes")).bind membersOf
  rs.findSome? fun (name, r) =>
    match (r.field? "strategy").map (strategyOf 1000) with
    | some (.error e) => some ("route " ++ name ++ ": " ++ e)
    | _ => none

/-- A plain command's input. -/
def inputOf (cmd : String) (j : Spec.Json) : Option Spec.Input :=
  match cmd with
    | "chat" => do pure (.chat (← (j.field? "profile").bind profileOf) (← j.field? "request"))
    | "reply" => do
      pure (.reply (← (j.field? "profile").bind profileOf) (← j.field? "request") (stampOf j)
        (← responseOf j))
    | "chat_routed" => do
      let t ← ((j.field? "config").bind configOf).bind (·.target? (← j.getStr "deployment"))
      pure (.chatRouted t.profile (← j.field? "request"))
    | "reply_routed" => do
      let t ← ((j.field? "config").bind configOf).bind (·.target? (← j.getStr "deployment"))
      pure (.replyRouted t.profile (← j.field? "request") (stampOf j) (← responseOf j)
        ((j.getStr "state").getD ""))
    | "route" => (queryOf j).map .route
    | "usage" => do
      pure (.usage (← (j.field? "config").bind configOf) (← j.getStr "deployment") (← responseOf j))
    | "explain" => do
      pure (.explain (← (j.field? "config").bind configOf) (← j.getStr "route")
        (← listOr propertyOf j "properties"))
    | "admit" => admitOf j
    | "charge" => chargeOf j
    | "convert" => do
      let d ← match j.getStr "direction" with
        | some "to_unit" => some Spec.Direction.toUnit
        | some "to_usd" => some .toUsd
        | _ => none
      pure (.convert (← (j.field? "unit").bind unitOf) (← (j.field? "amount").bind ratioOf) d)
    | "ledger_step" => ledgerStepOf j
    | "usage_view" => usageViewOf j
    | "window_of" =>
      do pure (.windowOf (← (j.field? "kind").bind windowKindOf) (← natOr j "anchor") (← j.getNat "now"))
    | "load" => do
      pure (.load (← (j.field? "config").bind configOf) (← optOf billingOf j "billing"))
    | "report" => reportOf j
    | "report_merge" => (listOr partOf j "parts").map .reportMerge
    | "embeddings_routed" => do
      pure (.embeddingsRouted (← (j.field? "config").bind configOf) (← j.getStr "deployment") (← j.field? "request"))
    | "route_embeddings" => (queryOf j).map .routeEmbeddings
    | "admit_embeddings" => admitEmbeddingsOf j
    | "responses_read" => (j.field? "request").map .responsesRead
    | "responses_reply" => do
      let hs ← ((getArrR j "headers").getD []).mapM fun v => match itemsR v with
        | some [k, x] => do pure (← k.str?, ← x.str?)
        | _ => none
      pure (.responsesReply ⟨← j.getNat "status", hs, ← j.field? "body"⟩)
    | "dialect_of" => do pure (.dialectOf (← (j.field? "config").bind configOf) (← j.getStr "deployment"))
    | "meter_value" => do
      let r := fun (x : Spec.Json) => do
        let n := fun (k : String) => (x.getNat k).orElse fun _ => (x.getStr k).bind digitsOf
        pure (⟨← n "num", ← n "den"⟩ : Spec.Ratio)
      let rounding ← match j.getStr "rounding" with
        | none | some "floor" => some Spec.Rounding.floor
        | _ => none
      pure (.meterValue (← (j.field? "amount").bind r) (← (j.field? "unit").bind unitOf)
        (← match j.field? "carry" with
          | none | some .null => some ⟨0, 1⟩
          | some c => r c) rounding)
    | _ => none

/-- A plain command's input, or why there is none: a duplicate member in the input of `load`, a
strategy member refused by name, else a member missing or of the wrong type. -/
def inputWhy (cmd : String) (j : Spec.Json) : Except String Spec.Input :=
  match (if cmd = "load" then dupWhy j else none) with
  | some e => .error e
  | none =>
    match inputOf cmd j with
    | some i => .ok i
    | none => .error ((configWhy j).getD "a member missing or of the wrong type")

/-- Usage and per-million rates have the same fixed wire order. -/
def bucketsOf (j : Spec.Json) (key : String) : Option Spec.PriceBooks.Buckets := do
  let [i, c, w, o, t] ← getArrR j key | none
  pure ⟨← i.nat?, ← c.nat?, ← w.nat?, ← o.nat?, ← t.nat?⟩

def bookOf (j : Spec.Json) : Option Spec.PriceBooks.Book := do
  let rates ← bucketsOf j "rates"
  match ← j.getStr "round" with
  | "bucket" => pure ⟨rates, .bucket⟩
  | "output_bucket" => pure ⟨rates, .outputBucket⟩
  | "total" => pure ⟨rates, .total⟩
  | _ => none

def priceBooksText (j : Spec.Json) : Option String := do
  let usage ← bucketsOf j "usage"
  let books ← (← getArrR j "books").mapM bookOf
  let amounts := Impl.priceBooks usage books
  pure (Impl.showJson (objR [("amounts", arrR (amounts.map Spec.Json.nat))]))

/-- The evidence of a priced answer, with an empty `stream_end` when it was not streamed. -/
def evidenceOf (left : Bool) (j : Spec.Json) : Option Spec.Settle.Answer := do
  let stream ← match ← j.getStr "stream_end" with
    | "" => some none
    | "clean" => some (some .clean)
    | "cut" => some (some .cut)
    | "too_large" => some (some .tooLarge)
    | _ => none
  let ceiling ← optOf (fun _ => bucketsOf j "ceiling") j "ceiling"
  let hold ← optOf (fun h => do pure ⟨← h.getNat "held", ← h.getNat "amount"⟩) j "hold"
  pure ⟨stream, left, ← j.getBool "projection_rejected", ← j.getBool "estimated", ← bucketsOf j "tokens", ceiling, hold⟩

/-- Contradictory facts are not read: an answer without the status 200, a status without dispatch. -/
def settleText (j : Spec.Json) : Option String := do
  let policy : Spec.Settle.Policy ← match ← j.getStr "policy" with
    | "postpaid" => some .postpaid
    | "reserved" => some .reserved
    | _ => none
  let left ← j.getBool "left"
  let attempt : Spec.Settle.Attempt ←
    match ← j.getBool "dispatched", ← optOf (·.nat?) j "status", ← optOf (evidenceOf left) j "answer" with
    | false, none, none => some .unsent
    | true, status, none => some (.failed status left)
    | true, some 200, some a => some (.answered a)
    | _, _, _ => none
  pure (Impl.showJson (objR (match Impl.Settle.verdict policy attempt with
    | .commit => [("verdict", .str "commit")]
    | .review why => [("verdict", .str "review"), ("reason", .str why.name)]
    | .cancel none => [("verdict", .str "cancel")]
    | .cancel (some why) => [("verdict", .str "cancel"), ("reason", .str why.name)])))

def receiptText (j : Spec.Json) : Option String := do
  let op : Spec.Settle.Operation ← match ← j.getStr "operation" with
    | "reserve" => some .reserve
    | "commit" => some .commit
    | "release" => some .release
    | _ => none
  let body := (((j.field? "answer").bind Spec.Json.members?).map pairs).bind fun ms =>
    ms.mapM fun (k, v) => v.str?.map (k, ·)
  pure (Impl.showJson (objR (match Impl.Settle.receipt op (← j.getStr "id") (← strsOr j "books")
      ⟨← j.getNat "status", body⟩ with
    | .confirmed book => [("receipt", .str "confirmed"), ("book", .str book)]
    | .denied status => [("receipt", .str "denied"), ("status", Spec.Json.nat status)]
    | .unconfirmed => [("receipt", .str "unconfirmed")])))

/-- `retry_after_h`, on the config the router reads. -/
def retryAfterText (c : Spec.Config) (j : Spec.Json) : Option String := do
  let status ← j.getNat "status"
  let now ← j.getNat "now"
  let failure : Spec.Limits.Failure ←
    match j.getStr "header", j.field? "refusal", j.field? "attempts" with
    | some header, none, none => some (.attempt status header now)
    | none, some reason, none => some (.refusal status (reason.getNat "resets_at") now)
    | none, none, some _ => do
      let attempts ← listOr (fun a => do
        let [s, n] ← itemsR a | none
        pure (← s.nat?, ← n.nat?)) j "attempts"
      pure (.route status attempts c (← listOr healthOf j "health") now)
    | _, _, _ => none
  pure (Impl.showJson (objR ((Impl.Limits.wait failure).toList.map fun n => ("seconds", Spec.Json.nat n))))

def suppliedOf {α : Type} (f : Spec.Json → Option α) (garbled : List String) (j : Spec.Json) (k : String) :
    Spec.Limits.Member α :=
  if garbled.contains k then .garbled
  else match j.field? k with
    | none | some .null => .absent
    | some v => ((f v).map .given).getD .mistyped

def fieldsText (j : Spec.Json) : Option String := do
  if let some use := j.getStr "as" then
    let use : Spec.Limits.Use ← match use with
      | "value" => some .value
      | "label" => some .label
      | "key_name" => some .keyName
      | _ => none
    let ok := (← getArrR j "values").all fun v => v.str?.any (Impl.Limits.fits use)
    return Impl.showJson (objR [("ok", .bool ok)])
  let garbled ← strsOr j "garbled"
  let labels := fun v => (Spec.Json.members? v).bind fun ms => (pairs ms).mapM fun (k, v) => v.str?.map (k, ·)
  let headers ← (← getArrR j "headers").mapM fun h => do
    let [name, value] ← itemsR h | none
    pure (← name.str?, value.str?)
  let tools ← listOr (fun t => some ⟨t.field? "type", t.field? "strict"⟩) j "tools"
  let refusal := Impl.Limits.check
    ⟨suppliedOf labels garbled j "metadata", suppliedOf (·.str?) garbled j "user", tools, headers⟩
  pure (Impl.showJson (objR (match refusal with
    | none => []
    | some ⟨code, message, param⟩ => [("code", .str code), ("message", .str message)] ++
        (param.map fun p => ("param", .str p)).toList)))

def boundsText (read : String → Option Spec.Json) (j : Spec.Json) : Option String := do
  let model := (j.field? "capabilities").getD .null
  let held ← optOf (fun _ => bucketsOf j "held") j "held"
  let verdict := Impl.Limits.reserve read
    ⟨model.getNat "context", model.getNat "max_output", ← optNat j "overhead", (j.getStr "body").getD "", held⟩
  pure (Impl.showJson (objR (match verdict with
    | .missing => [("verdict", .str "missing")]
    | .hold b => [("verdict", .str "hold"),
        ("tokens", arrR ([b.input, b.cacheRead, b.cacheWrite, b.output, b.reasoning].map Spec.Json.nat))]
    | .reuse => [("verdict", .str "reuse")]
    | .conflict => [("verdict", .str "conflict")])))

/-- The policy is part of the loaded configuration, not the client request. -/
abbrev Pins := List (String × Spec.EndpointPolicy.Pin)

def pinsOf (j : Spec.Json) : Option Pins := do
  let config ← j.field? "config"
  let mut pins := []
  for dep in ← getArrR config "deployments" do
    if let some v := dep.field? "provider_policy" then
      guard (onlyMembers v ["only", "order", "allow_fallbacks"] "provider_policy").toOption.isSome
      let who ← dep.getStr "provider"
      let provider ← (← config.field? "providers").field? who
      let .chat .. ← (provider.getStr "module").bind moduleOf | none
      let model ← (← config.field? "models").field? (← dep.getStr "model")
      guard ((← model.field? "capabilities").getBool "embeddings" != some true)
      let order ← match v.field? "order" with
        | none => some none
        | some a => do pure (some (← strs (← itemsR a)))
      let p : Spec.EndpointPolicy.Pin := ⟨← strs (← getArrR v "only"), order, ← v.getBool "allow_fallbacks"⟩
      guard (Impl.EndpointPolicy.valid p)
      pins := (who ++ "/" ++ (← dep.getStr "name"), p) :: pins
  return pins

structure Loaded where
  handle : Spec.Handle
  pins : Pins
  edge : EdgeGlue.Loaded

def handleAnswer (h : Loaded) (cmd : String) (j : Spec.Json) : Option Spec.Obs := do
  let required := cmd == "chat_pinned_h"
  let i ← handleInputOf h.handle (if required then "chat_routed_h" else cmd) j
  if required || cmd == "chat_routed_h" then
    let pin := h.pins.lookup (← j.getStr "deployment")
    guard (!required || pin.isSome)
    return Impl.EndpointPolicy.attach pin (Impl.run i)
  return Impl.run i

/-- The commands of a loaded config that answer a text. -/
def loadedText (read : String → Option Spec.Json) (print : Spec.Json → String) (h : Loaded) (cmd : String)
    (j : Spec.Json) : Option String :=
  if cmd = "retry_after_h" then retryAfterText h.handle.basis j
  else EdgeGlue.answer h.edge h.handle (h.pins.lookup ·) read print cmd j

/-- The CLI and the handle registry apply the same restriction to a translated request. -/
def commandOf (read : String → Option Spec.Json) (cmd : String) (j : Spec.Json) :
    Except String (String ⊕ (Spec.Input × Pins × EdgeGlue.Loaded)) := do
  if let some x := EdgeGlue.plain read cmd j then return .inl (Impl.showJson x)
  if cmd = "load" || cmd = "chat_routed" then
    let i ← inputWhy cmd j
    let some pins := pinsOf j | throw "invalid deployment provider_policy"
    if cmd = "chat_routed" then
      let id ← need (j.getStr "deployment") "missing deployment"
      return .inl (render (Impl.EndpointPolicy.attach (pins.lookup id) (Impl.run i)))
    return .inr (i, pins, ← EdgeGlue.loadOf j)
  if cmd = "price_books" then
    let some text := priceBooksText j | throw "invalid price_books usage, rates or rounding"
    return .inl text
  if cmd = "settle" then
    let some text := settleText j | throw "invalid settle policy, attempt or answer"
    return .inl text
  if cmd = "receipt" then
    let some text := receiptText j | throw "invalid receipt operation, id, books or status"
    return .inl text
  if cmd = "fields" then
    let some text := fieldsText j | throw "invalid fields headers, tools or values"
    return .inl text
  if cmd = "bounds" then
    let some text := boundsText read j | throw "invalid bounds overhead or held"
    return .inl text
  return .inr (← inputWhy cmd j, [], {})

/-- A `usage_error` line. -/
def usageError (e : String) : String := Impl.showJson (objR [("usage_error", .str e)])

/-- What a command prints of its answer. -/
def shown (cmd : String) (o : Spec.Obs) : String :=
  match cmd, o with
  | "responses_read", .error e => Impl.showJson (objR [("error", objR
      [("status", Spec.Json.nat e.status), ("body", Spec.Client.errorJson e)])])
  | _, _ =>
  if ["admit_embeddings", "admit_embeddings_h", "admit", "charge", "ledger_step", "usage_view", "load", "report", "report_merge", "admit_h", "charge_h", "ledger_step_h",
      "usage_view_h"].contains cmd then ((billingJ o).map Impl.showJson).getD (render o)
  else render o

/-- `app session`: one command a line, {"cmd": name, "input": {...}}; one JSON line back, the string
`app <name>` prints. `load` keeps the handle in the registry and answers {"loaded": {"handle": id}};
`unload` {"handle": id} forgets it; a `*_h` command names it with "handle". -/
def session : IO UInt32 := do
  let stdin ← IO.getStdin
  let out ← IO.getStdout
  let reg ← IO.mkRef (Std.HashMap.emptyWithCapacity : Std.HashMap Nat Loaded)
  let next ← IO.mkRef 0
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some j := Impl.readJson line | out.putStrLn "{\"usage_error\":\"not JSON\"}"; out.flush; continue
    let cmd := (j.getStr "cmd").getD ""
    let x := (j.field? "input").getD (.obj .nil)
    let hid := x.getNat "handle"
    if cmd = "unload" || cmd.endsWith "_h" then
      match hid with
      | none => out.putStrLn (usageError "a handle missing or not a whole number")
      | some hid =>
        if cmd = "unload" then
          reg.modify (·.erase hid)
          out.putStrLn "{\"unloaded\":true}"
        else
          match (← reg.get).get? hid with
          | none => out.putStrLn "{\"unknown_handle\":true}"
          | some h =>
            match loadedText Impl.readJson Impl.showJson h cmd x with
            | some text => out.putStrLn (Impl.showJson (.str text))
            | none =>
              match handleAnswer h cmd x with
              | some o => out.putStrLn (Impl.showJson (.str (shown cmd o)))
              | none => out.putStrLn (usageError "a member missing or of the wrong type")
    else
      match commandOf Impl.readJson cmd x with
      | .ok (.inl text) => out.putStrLn (Impl.showJson (.str text))
      | .ok (.inr (i, pins, edge)) =>
        match Impl.run i with
        | .loaded h =>
          let id ← next.get
          next.set (id + 1)
          reg.modify (·.insert id ⟨h, pins, edge⟩)
          out.putStrLn (Impl.showJson (.str (Impl.showJson (objR [("loaded", objR [("handle", Spec.Json.nat id)])]))))
        | o => out.putStrLn (Impl.showJson (.str (shown cmd o)))
      | .error e => out.putStrLn (usageError e)
    out.flush
  return 0

def main (args : List String) : IO UInt32 := do
  if args = ["stream"] then return (← stream)
  if args = ["session"] then return (← session)
  let text ← (← IO.getStdin).readToEnd
  let cmd := args.headD ""
  let r := match (if args.length = 1 then Impl.readJson text else none) with
    | some j => commandOf Impl.readJson cmd j
    | none => .error "a member missing or of the wrong type"
  match r with
  | .ok result =>
    IO.println (result.elim id fun pair => shown cmd (Impl.run pair.1))
    return 0
  | .error e =>
    IO.eprintln ("usage: app chat|reply|route|usage|explain|admit|charge|convert|window_of|ledger_step|usage_view|load|report|report_merge|embeddings_routed|route_embeddings|admit_embeddings|responses_read|responses_reply|dialect_of|meter_value|stream|session < {...} (" ++ e ++ ")")
    return 2
