import Spec
import Impl
/-
The binary `bench`: times the core on made-up workloads and prints the times and a checksum of what
was shown. It proves nothing and is not used by the gateway. It takes the path of the binary `app`,
JSON text in to JSON text out (Impl.readJson, Impl.run, Impl.showJson), for the `chat` and `reply`
commands on Anthropic, Gemini, OpenAI Responses and the DeepSeek chat-completions dialect.

Each request is a long agent history as a client sends it: a system prompt, two tools, and `n`
rounds of a user message, an assistant message with visible text, a tool call and its reasoning
sealed in `"provant"` (issued by the model used before a switch, so foreign to the target), the tool's
JSON result, and an assistant text. Then the target's own last turn, its reasoning sealed with the
right prefix hash (made by a `reply` of the program itself), the result of its tool call and a user
message. `reply` reads the request and a native body of the target. Prints a checksum of the text
shown.

Then the router: a config of 5 providers, 10 models and 50 deployments with one depth-4 route tree
per model group (fallback of guards over weighted choices over fallbacks of leaves), and route
decisions over requests with and without images and tools, random numbers, failed attempts and a
health table; time per decision in microseconds.

Then per-user billing: admissions of end users of free, pro and team plans (with a budget-guard
downgrade route, accounts, keys, counters per window, prepaid balances) and charge records of native
answers; time per command in microseconds.

Then the ledger state rules: a stream of ledger events as the glue sees them (charges of those
records under fresh request ids, repeated request ids, top-ups and adjustments of the team accounts'
prepaid balances with repeated op ids, refusals), each stepped on the slice the glue would load from
the whole state kept here, the rows written back; then usage views of end users over the counters
reached. Time per command in microseconds, counting `Impl.run` alone.

Then the checked handle and the report: the config and billing section loaded once, route, admit,
charge, usage, ledger_step and usage_view asked plain and through the handle on the same inputs
(time per command each way); and `report` of 2000 ledger rows over 30 days by every grouping.

Then the merge of partial reports: 12000 ledger rows over 30 days, ordered by the grouped field as
the glue reads them, cut into chunks of 1000 rows; each chunk's report (outside the timing) given
back as a part, and the parts merged by `reportMerge` -- by user, by day and by the label "team";
time per merge.

Then a report of 10000 rows and a merge of 2000 parts; and real streaming: a stream of 50 KB and one
of 100 KB of deltas per target, fed in 1-KB cuts, with the time per feed and the throughput.
-/
open Spec

def para (k : Nat) : String :=
  String.join (List.replicate 6 ("step " ++ toString k ++ " of the plan: read the file, run the tests. "))

def msg (role text : String) : Json := Json.objOf [("role", .str role), ("content", .str text)]

def tag (m : Module) : Tag :=
  { module := m, issuer := "earlier", account := "ws-1", model := "m0", modelFamily := "m0",
    endUser := none, prefixHash := String.ofList (List.replicate 64 'a') }

/-- The model used before the switch: another module and issuer than the target's. -/
def earlier : Module → Module
  | .anthropic _ => .chat .reasoningContent .inToolLoops
  | _ => .anthropic .anthropic

def oldTurn (m : Module) (k : Nat) : Turn :=
  ⟨.assistant, [⟨.reasoning (para k), some ⟨tag (earlier m), "sig-" ++ toString k⟩, false⟩,
    ⟨.text (para (k + 1)), none, false⟩,
    ⟨.toolCall ("call_" ++ toString k) "run" (.cons "cmd" (.str ("make test " ++ toString k)) .nil),
      none, false⟩]⟩

def result (k : Nat) : String :=
  Impl.showJson (Json.objOf [("exit", Json.nat 0), ("stdout", .str (para k)),
    ("files", Json.arrOf ((List.range 8).map fun i => .str ("src/mod" ++ toString (k + i) ++ ".lean")))])

def tool (id content : String) : Json :=
  Json.objOf [("role", .str "tool"), ("tool_call_id", .str id), ("content", .str content)]

def round (m : Module) (k : Nat) : List Json :=
  [msg "user" (para k), Client.message (oldTurn m k), tool ("call_" ++ toString k) (result k),
   msg "assistant" (para (k + 2))]

def schema : Json :=
  Json.objOf [("type", .str "object"),
    ("properties", Json.objOf [("cmd", Json.objOf [("type", .str "string")])])]

def fn (name : String) : Json :=
  Json.objOf [("type", .str "function"), ("function", Json.objOf [("name", .str name),
    ("description", .str ("the " ++ name ++ " tool")), ("parameters", schema)])]

def request (msgs : List Json) : Json :=
  Json.objOf [("model", .str "x"), ("max_tokens", Json.nat 4096), ("reasoning_effort", .str "high"),
    ("tools", Json.arrOf [fn "run", fn "read"]), ("messages", Json.arrOf msgs)]

def profile (m : Module) (issuer : String) : Profile :=
  { module := m, issuer, account := "ws-1", model := "m1", modelFamily := "m",
    accountBound := true, modelRule := .any,
    efforts := [(.low, "low"), (.medium, "medium"), (.high, "high")],
    foreignReasoning := .drop, hideProvider := false, contextLimit := 1000000000 }

def call : Json := Json.objOf [("cmd", .str "make test")]

/-- A native answer of each target: reasoning with its seal, text, a tool call. -/
def native : Module → Json
  | .anthropic _ => Json.objOf [("id", .str "msg_1"), ("type", .str "message"),
      ("role", .str "assistant"), ("model", .str "m1"),
      ("content", Json.arrOf [
        Json.objOf [("type", .str "thinking"), ("thinking", .str (para 1)), ("signature", .str "SIG")],
        Json.objOf [("type", .str "text"), ("text", .str (para 2))],
        Json.objOf [("type", .str "tool_use"), ("id", .str "toolu_1"), ("name", .str "run"),
          ("input", call)]]),
      ("stop_reason", .str "tool_use"),
      ("usage", Json.objOf [("input_tokens", Json.nat 9000), ("output_tokens", Json.nat 300)])]
  | .gemini _ => Json.objOf [("candidates", Json.arrOf [Json.objOf [
      ("content", Json.objOf [("role", .str "model"), ("parts", Json.arrOf [
        Json.objOf [("text", .str (para 1)), ("thought", .bool true)],
        Json.objOf [("text", .str (para 2))],
        Json.objOf [("functionCall", Json.objOf [("name", .str "run"), ("args", call)]),
          ("thoughtSignature", .str "SIG")]])]),
      ("finishReason", .str "STOP")]]),
      ("usageMetadata", Json.objOf [("promptTokenCount", Json.nat 9000),
        ("candidatesTokenCount", Json.nat 300), ("totalTokenCount", Json.nat 9300)])]
  | .responses _ => Json.objOf [("id", .str "resp_1"), ("object", .str "response"),
      ("status", .str "completed"), ("model", .str "m1"),
      ("output", Json.arrOf [
        Json.objOf [("type", .str "reasoning"), ("id", .str "rs_1"), ("encrypted_content", .str "ENC"),
          ("summary", Json.arrOf [Json.objOf [("type", .str "summary_text"), ("text", .str (para 1))]])],
        Json.objOf [("type", .str "message"), ("id", .str "msg_1"), ("role", .str "assistant"),
          ("status", .str "completed"), ("content", Json.arrOf [Json.objOf [
            ("type", .str "output_text"), ("text", .str (para 2)), ("annotations", Json.arrOf [])]])],
        Json.objOf [("type", .str "function_call"), ("id", .str "fc_1"), ("call_id", .str "call_1"),
          ("name", .str "run"), ("arguments", .str (Impl.showJson call)), ("status", .str "completed")]]),
      ("usage", Json.objOf [("input_tokens", Json.nat 9000), ("output_tokens", Json.nat 300),
        ("total_tokens", Json.nat 9300)])]
  | _ => Json.objOf [("id", .str "c1"), ("object", .str "chat.completion"), ("model", .str "m1"),
      ("choices", Json.arrOf [Json.objOf [("index", Json.nat 0),
        ("message", Json.objOf [("role", .str "assistant"), ("content", .str (para 2)),
          ("reasoning_content", .str (para 1)),
          ("tool_calls", Json.arrOf [Json.objOf [("id", .str "call_1"), ("type", .str "function"),
            ("function", Json.objOf [("name", .str "run"), ("arguments", .str (Impl.showJson call))])]])]),
        ("finish_reason", .str "tool_calls")]]),
      ("usage", Json.objOf [("prompt_tokens", Json.nat 9000), ("completion_tokens", Json.nat 300),
        ("total_tokens", Json.nat 9300)])]

def first : Option (List Json) → Option Json
  | some (j :: _) => some j
  | _ => none

/-- The target's own last turn, as the program gives it to the client: its seal is bound to the
history before it. -/
def ownTurn (p : Profile) (history : List Json) : List Json :=
  match Impl.run (.reply p (request history) ⟨"chatcmpl-1", 0⟩ (.body (native p.module))) with
  | .client r =>
    match first ((r.body.field? "choices").bind (·.items?)) |>.bind (·.field? "message") with
    | some m =>
      let id := ((first ((m.field? "tool_calls").bind (·.items?))).bind (·.getStr "id")).getD ""
      [m, tool id (result 0), msg "user" "go on"]
    | none => []
  | _ => []

/-- The text of a `reply` command for target `p` after `n` rounds. -/
def command (p : Profile) (n : Nat) : String :=
  let history := msg "system" "You are a careful coding agent." :: (List.range n).flatMap (round p.module)
  Impl.showJson (Json.objOf [("request", request (history ++ ownTurn p history)),
    ("response", native p.module)])

def render : Obs → String
  | .request r => r.path ++ Impl.showJson r.body
  | .client r => toString r.status ++ Impl.showJson r.body
  | .clientStream ps => String.join ps
  | .error e => e.message
  | _ => ""

/-- The real path of `app chat` and `app reply` on one command text. -/
def run (p : Profile) (text : String) : Nat :=
  match Impl.readJson text with
  | some j =>
    let req := (j.field? "request").getD .null
    let resp := (j.field? "response").getD .null
    (render (Impl.run (.chat p req))).length
      + (render (Impl.run (.reply p req ⟨"chatcmpl-1", 0⟩ (.body resp)))).length
  | none => 0

def targets : List Profile :=
  [profile (.anthropic .anthropic) "anthropic", profile (.gemini .aiStudio) "google",
   profile (.responses .openai) "openai", profile (.chat .reasoningContent .inToolLoops) "deepseek"]

/-- One target, one size: `chat` and `reply` timed apart on the same command text. -/
def time (p : Profile) (label : String) (bytes : Nat) : IO Nat := do
  let small := (command p 1).length
  let per := ((command p 17).length - small) / 16
  let text ← IO.lazyPure fun _ => command p ((bytes - small) / per + 1)
  let size ← IO.lazyPure fun _ => text.length
  let mb := Float.ofNat size / 1048576.0
  let t0 ← IO.monoNanosNow
  let c ← IO.lazyPure fun _ => match Impl.readJson text with
    | some j => (render (Impl.run (.chat p ((j.field? "request").getD .null)))).length
    | none => 0
  let t1 ← IO.monoNanosNow
  let r ← IO.lazyPure fun _ => match Impl.readJson text with
    | some j => (render (Impl.run (.reply p ((j.field? "request").getD .null) ⟨"chatcmpl-1", 0⟩
        (.body ((j.field? "response").getD .null))))).length
    | none => 0
  let t2 ← IO.monoNanosNow
  let ms (a b : Nat) : Float := Float.ofNat (b - a) / 1000000.0
  IO.println s!"{p.module.name} {label} ({size} B): chat {ms t0 t1} ms ({ms t0 t1 / mb} ms/MB), reply {ms t1 t2} ms ({ms t1 t2 / mb} ms/MB)"
  pure (c + r)

def rtProviders : List ProviderCfg :=
  [(.anthropic .anthropic), (.gemini .aiStudio), (.responses .openai),
   (.chat .reasoningContent .inToolLoops), .mistral].zipIdx.map fun (m, i) =>
    { name := "p" ++ toString i, module := m, endpoint := .url ("https://p" ++ toString i ++ ".example"),
      key := "env:P" ++ toString i, dataCollection := i % 2 == 0 }

def rtModels : List ModelCfg :=
  (List.range 10).map fun i =>
    { name := "m" ++ toString i,
      capabilities := { tools := true, vision := i % 2 == 0, reasoning := true,
                        context := 100000 * (i + 1), maxOutput := 32000, embeddings := false },
      efforts := [(.low, "low"), (.medium, "medium"), (.high, "high")],
      price := { input := ⟨i + 1, 1⟩, output := ⟨5 * (i + 1), 1⟩, cacheRead := ⟨i + 1, 10⟩,
                 cacheWrite := ⟨i + 1, 1⟩, reasoning := none,
                 tiers := [{ aboveInputTokens := 200000, input := ⟨2 * (i + 1), 1⟩,
                             output := ⟨10 * (i + 1), 1⟩, cacheRead := none, cacheWrite := none,
                             reasoning := none }] },
      bytesPerToken := none }

/-- 50 deployments: model `k % 10` served by provider `k % 5`. -/
def rtDeployments : List DeploymentCfg :=
  (List.range 50).map fun k =>
    { model := "m" ++ toString (k % 10), provider := "p" ++ toString (k % 5),
      name := "d" ++ toString k, issuer := "i" ++ toString (k % 5), accountBound := false,
      rpm := some 1000, tpm := none, timeout := some ⟨30, 1⟩, ttftTimeout := none }

def rtId (k : Nat) : String := "p" ++ toString (k % 5) ++ "/d" ++ toString k

def rtOptions : List Strategy → Strategy.Options
  | [] => .nil
  | s :: t => .cons s (rtOptions t)

def rtWeights : List (Nat × Strategy) → Strategy.Weights
  | [] => .nil
  | (w, s) :: t => .cons ⟨w, 1⟩ s (rtWeights t)

/-- Depth 4: a fallback of guards (vision, a size threshold, always), each over a weighted choice
of fallbacks of deployment leaves. -/
def rtTree (g : Nat) : Strategy :=
  let leaves := fun (a : Nat) => Strategy.first (rtOptions ((List.range 5).map fun j =>
    .leaf (.deployment (rtId ((g * 10 + a * 5 + j) % 50)))))
  let choice := Strategy.weighted (rtWeights [(1, leaves 0), (2, leaves 1), (3, leaves 2)])
  .fallback (rtOptions [.guard (.needs .vision) choice, .guard (.inputAtLeast 50000) choice,
    .guard .always choice, .leaf (.model ("m" ++ toString g))])

def rtConfig : Config :=
  { version := 1, providers := rtProviders, models := rtModels, deployments := rtDeployments,
    routes := (List.range 5).map fun g =>
      { name := "r" ++ toString g, strategy := rtTree g, stick := .turn,
        on := ["rate_limited", "overloaded", "server_error"], retries := 1 },
    health := { allowedFails := 2, cooldownSeconds := 60 },
    keys := [{ name := "k", routes := (List.range 5).map (fun g => "r" ++ toString g),
               budget := some ⟨⟨100, 1⟩, .month⟩, rpm := none, tpm := none, expires := none,
               tags := ["team"] }],
    overrides := { order := true, allowFallbacks := true, sort := true, maxPrice := true,
                   requireParameters := true, dataCollection := true } }

def rtRequest (i : Nat) : Json :=
  let user := if i % 3 == 0 then
      Json.objOf [("role", .str "user"), ("content", Json.arrOf [Json.objOf [("type", .str "image_url"),
        ("image_url", Json.objOf [("url", .str "https://img.example/a.png")])]])]
    else msg "user" (para i)
  Json.objOf [("model", .str ("r" ++ toString (i % 5))),
    ("messages", Json.arrOf [msg "system" "be brief", user])]

def rtError (c : ErrorClass) : NeutralError :=
  ⟨c, c.status, "failed", .gateway "bench", c.retryable, none, none, none⟩

def rtQuery (i : Nat) : RouteQuery :=
  { config := rtConfig, secret := "secret", key := "k", request := rtRequest i,
    attempts := (List.range (i % 4)).map fun j =>
      ⟨rtId ((i + 7 * j) % 50), rtError (if j % 2 == 0 then .rateLimited else .serverError)⟩,
    health := (List.range 10).map fun k =>
      { deployment := rtId (5 * k + i % 5), pausedUntil := if k % 3 == 0 then some 2000 else none,
        failures := [990, 995, 999], latencyMs := some (100 * k), requests := k, tokens := 0 },
    meter := ⟨⟨i, 100⟩, 0, 0⟩, now := 1000, random := 2654435761 * i, classifier := none }

def routeCode : Obs → Nat
  | .routed (.send t s) => 1 + t.deployment.length + s.length
  | .routed (.retry t s) => 2 + t.deployment.length + s.length
  | .routed (.next l t s) => 3 + l.length + t.deployment.length + s.length
  | .routed (.fail _ r) => 4 + r.status
  | _ => 0

/-- `n` route decisions; the time per decision in microseconds. -/
def timeRoute (n : Nat) : IO Nat := do
  let qs ← IO.lazyPure fun _ => (List.range n).map rtQuery
  let k ← IO.lazyPure fun _ => qs.length
  let t0 ← IO.monoNanosNow
  let c ← IO.lazyPure fun _ => qs.foldl (fun a q => a + routeCode (Impl.run (.route q))) 0
  let t1 ← IO.monoNanosNow
  IO.println s!"route: {k} decisions, 50 deployments, depth-4 trees: {Float.ofNat (t1 - t0) / 1000.0 / Float.ofNat k} us per decision"
  pure c

/-! ## Per-user billing: admission and the charge record -/

def bPrice (i : Nat) : Price :=
  { input := ⟨i + 1, 1⟩, output := ⟨5 * (i + 1), 1⟩, cacheRead := ⟨i + 1, 10⟩, cacheWrite := ⟨i + 1, 1⟩,
    reasoning := none, tiers := [] }

def bModule (k : Nat) : Module :=
  match k % 5 with
  | 0 => .anthropic .anthropic
  | 1 => .gemini .aiStudio
  | 2 => .responses .openai
  | 3 => .chat .reasoningContent .inToolLoops
  | _ => .mistral

def bLimit (name : String) (w : WindowKind) (a : Nat) : LimitCfg := ⟨name, w, ⟨a, 1⟩⟩

/-- Free, pro and team plans (credits of 0.001 USD), 20 accounts with a shared monthly budget,
600 users (every 7th with its own limits, every 50th frozen), 200 per-user keys, a price book with
a markup, model prices and a route price, and provider extras per image, tool call and request. -/
def bBilling : Billing :=
  { unit := .credits ⟨1, 1000⟩,
    plans := [
      { name := "free", limits := [bLimit "month" .calendarMonth 1000, bLimit "day" .calendarDay 100],
        rpm := some 10, tpm := some 100000, routes := some ["r0", "r1", "rb"], overdraft := ⟨0, 1⟩,
        prepaid := false },
      { name := "pro", limits := [bLimit "5h" (.rollingHours 5) 5000, bLimit "7d" (.rollingDays 7) 50000,
          bLimit "month" .calendarMonth 150000], rpm := some 60, tpm := none, routes := none,
        overdraft := ⟨10, 1⟩, prepaid := false },
      { name := "team", limits := [bLimit "month" .calendarMonth 1000000], rpm := none, tpm := none,
        routes := none, overdraft := ⟨100, 1⟩, prepaid := true }],
    accounts := (List.range 20).map fun a =>
      { id := "a" ++ toString a, limits := [bLimit "shared" .calendarMonth 200000],
        overdraft := ⟨0, 1⟩, frozen := a == 19, anchor := 0 },
    users := (List.range 600).map fun u =>
      { id := "u" ++ toString u, plan := ["free", "pro", "team"][u % 3]!,
        account := if u % 3 == 2 then some ("a" ++ toString (u % 20)) else none,
        limits := if u % 7 == 0 then [bLimit "day" .calendarDay 300] else [],
        rpm := none, tpm := none, frozen := u % 50 == 49, anchor := u },
    keys := (List.range 200).map fun k => ⟨"vk" ++ toString k, "u" ++ toString (3 * k), none⟩,
    defaultPlan := some "free",
    prices := ⟨⟨20, 1⟩, [⟨"m0", ⟨bPrice 0, ⟨⟨1, 100⟩, ⟨0, 1⟩, [], ⟨1, 10⟩⟩⟩⟩],
      [⟨"r2", ⟨bPrice 2, ⟨⟨2, 100⟩, ⟨0, 1⟩, [⟨"web_search", ⟨1, 100⟩⟩], ⟨1, 5⟩⟩⟩⟩]⟩,
    costs := [⟨"m1", ⟨⟨4, 100⟩, ⟨0, 1⟩, [⟨"web_search", ⟨1, 100⟩⟩], ⟨1, 1000⟩⟩⟩] }

/-- The router's config with one more route: the pro 5-hour limit used up goes to the cheap model. -/
def bRoute : RouteCfg :=
  { name := "rb",
    strategy := .fallback (rtOptions [.guard (.budget .user "5h" .reached) (.leaf (.model "m0")),
      .guard (.budget .user "month" (.usedAtLeast ⟨9, 10⟩)) (.leaf (.model "m1")), rtTree 3]),
    stick := .request,
    on := ["rate_limited"], retries := 1 }

def bConfig : Config :=
  { rtConfig with
    routes := rtConfig.routes ++ [bRoute],
    keys := rtConfig.keys.map fun k => { k with routes := k.routes ++ ["rb"] } }

def bNow : Nat := 1000

/-- The current window's start of a limit, as the glue knows it (`window` of the program). -/
def bStart (w : WindowKind) (anchor : Nat) : Nat :=
  match Impl.run (.windowOf w anchor bNow) with
  | .window s _ => s
  | _ => 0

def bQuery (i : Nat) : Input :=
  let u := (7 * i) % 600
  let anchor := u
  let q := rtQuery i
  let route := if i % 4 == 0 then "rb" else "r" ++ toString (i % 5)
  let counters : List WindowSpend :=
    [⟨.user, "month", bStart .calendarMonth anchor, ⟨(i * 37) % 2000, 1⟩⟩,
     ⟨.user, "day", bStart .calendarDay anchor, ⟨(i * 13) % 150, 1⟩⟩,
     ⟨.user, "5h", bStart (.rollingHours 5) anchor, ⟨(i * 101) % 6000, 1⟩⟩,
     ⟨.user, "7d", bStart (.rollingDays 7) anchor, ⟨(i * 211) % 40000, 1⟩⟩,
     ⟨.account, "shared", bStart .calendarMonth 0, ⟨(i * 997) % 210000, 1⟩⟩]
  .admit { q with config := bConfig, request := Json.objOf [("model", .str route),
      ("messages", Json.arrOf [msg "system" "be brief", msg "user" (para i)])], now := bNow }
    ⟨bBilling, if i % 5 == 0 then .key ("vk" ++ toString (i % 200)) else .id ("u" ++ toString u),
     counters, some ⟨(i % 7 : Int) - 2, 1⟩, i % 12, (i * 1000) % 120000⟩

def bCharge (i : Nat) : Input :=
  let d := (3 * i) % 50
  let m := bModule d
  .charge bConfig bBilling ⟨if i % 5 == 0 then .key ("vk" ++ toString (i % 200)) else .id ("u" ++ toString ((7 * i) % 600)),
    if i % 4 == 0 then "rb" else "r" ++ toString (i % 5), rtId d, .body (native m),
    "req-" ++ toString i, bNow + i % 50, [("team", "t" ++ toString (i % 4)), ("feature", "chat")]⟩

def billCode : Obs → Nat
  | .admitted u d _ => 1 + u.length + routeCode (.routed d)
  | .billingRefused _ r => 2 + r.status
  | .charged r => 3 + r.charge.num % 1000003 + r.cost.num % 1000003 + r.windows.length
  | .chargeError _ => 4
  | .invalidBilling _ => 5
  | .invalidConfig _ => 6
  | _ => 0

/-- `n` admissions and `n` charge records; the time per command in microseconds. -/
def timeBilling (n : Nat) : IO Nat := do
  let qs ← IO.lazyPure fun _ => (List.range n).map bQuery
  let cs ← IO.lazyPure fun _ => (List.range n).map bCharge
  let k ← IO.lazyPure fun _ => qs.length + cs.length
  let t0 ← IO.monoNanosNow
  let a ← IO.lazyPure fun _ => qs.foldl (fun a q => a + billCode (Impl.run q)) 0
  let t1 ← IO.monoNanosNow
  let c ← IO.lazyPure fun _ => cs.foldl (fun a q => a + billCode (Impl.run q)) 0
  let t2 ← IO.monoNanosNow
  let us (a b : Nat) : Float := Float.ofNat (b - a) / 1000.0 / Float.ofNat (k / 2)
  IO.println s!"billing: {k / 2} admissions {us t0 t1} us each (check {a}), {k / 2} charges {us t1 t2} us each (check {c})"
  pure (a + c)

/-! ## Ledger state rules -/

/-- The slice of the whole state an event touches, as the glue loads it. -/
def lSlice (L : Ledger) : LedgerEvent → Ledger
  | .charged r _ =>
    ⟨L.records.filter (fun x => x.record.requestId == r.requestId),
     L.counters.filter (fun c => r.windows.any (Spec.Ledger.sameKey c.window ·)),
     L.balances.filter (fun b => r.balance == some b.owner), [],
     L.marks.filter (fun m => r.windows.any fun w =>
       m.scope == w.scope && m.owner == w.owner && m.limit == w.limit && m.start == w.start)⟩
  | .balanceOp op => ⟨[], [], L.balances.filter (fun b => b.owner == op.owner),
      L.ops.filter (fun x => x.opId == op.opId), []⟩
  | .refused .. => ⟨[], [], [], [], []⟩

/-- The charge records the ledger events charge again under new request ids. -/
def lRecords : List ChargeRecord :=
  (List.range 300).filterMap fun i => match Impl.run (bCharge i) with
    | .charged r => some r
    | _ => none

def lEvent (rs : Array ChargeRecord) (r0 : ChargeRecord) (i : Nat) : LedgerEvent :=
  let r := rs.getD ((7 * i) % rs.size) r0
  match i % 10 with
  | 3 => .charged { rs.getD ((7 * (i - 1)) % rs.size) r0 with requestId := "lr-" ++ toString (i - 1) } (bNow + 3)
  | 7 => .balanceOp ⟨"op-" ++ toString ((i / 20) % 60), (.account, "a" ++ toString (i % 20)),
      ⟨if i % 3 == 0 then -50000 else 200000, 1⟩⟩
  | 9 => .refused ("lx-" ++ toString i) r.user r.route
      (if i % 20 == 9 then .rpmReached 60 (bNow + 60) else .unknownKey ("vk" ++ toString i))
  | _ => .charged { r with requestId := "lr-" ++ toString i } (bNow + i % 50)

def lSettings : LedgerCfg := ⟨some ⟨100000, 1⟩, true⟩

def ledgerCode : Obs → Nat
  | .ledgerStepped L ws hs h =>
    1 + L.counters.length + 3 * ws.length + 7 * hs.length + match h with
      | some h => h.charge.num % 1000003 + (if h.charged then 1 else 0)
          + (h.tightest.map fun u => u.remaining.num.toNat % 1000003).getD 0
      | none => 0
  | .ledgerError _ => 2
  | .usageViewed u ws t _ => 3 + u.length + ws.length + (t.map fun x => x.status.spent.num % 1000003).getD 0
  | .unknownBillingUser _ => 4
  | .invalidBilling _ => 5
  | .invalidConfig _ => 6
  | _ => 0

/-- `n` ledger events stepped in order on their slices, then `m` usage views; the time per
command in microseconds (`Impl.run` alone). -/
def timeLedger (n m : Nat) : IO Nat := do
  let rs ← IO.lazyPure fun _ => lRecords.toArray
  let some r0 := rs[0]? | return 0
  let mut L : Ledger := ⟨[], [], [], [], []⟩
  let mut tStep := 0
  let mut sum := 0
  for i in [0:n] do
    let e := lEvent rs r0 i
    let sl := lSlice L e
    let t0 ← IO.monoNanosNow
    let (c, ws) ← IO.lazyPure fun _ => match Impl.run (.ledgerStep bConfig bBilling lSettings sl e) with
      | o@(.ledgerStepped _ ws _ _) => (ledgerCode o, ws)
      | o => (ledgerCode o, [])
    let t1 ← IO.monoNanosNow
    tStep := tStep + (t1 - t0)
    sum := sum + c
    L := Spec.Ledger.applyWs L ws
  let mut tView := 0
  let mut vsum := 0
  for i in [0:m] do
    let u := (7 * i) % 600
    let acct := "a" ++ toString (u % 20)
    let cs := L.counters.filter fun c => c.window.owner == "u" ++ toString u || c.window.owner == acct
    let bal := (L.balances.find? fun b => b.owner.2 == acct).map (·.amount)
    let t0 ← IO.monoNanosNow
    let c ← IO.lazyPure fun _ =>
      ledgerCode (Impl.run (.usageView bConfig bBilling (.id ("u" ++ toString u)) cs bal (bNow + 60)))
    let t1 ← IO.monoNanosNow
    tView := tView + (t1 - t0)
    vsum := vsum + c
  let us (t k : Nat) : Float := Float.ofNat t / 1000.0 / Float.ofNat k
  IO.println s!"ledger: {n} events {us tStep n} us each (check {sum}, {L.records.length} records, {L.counters.length} counters, {L.marks.length} marks), {m} usage views {us tView m} us each (check {vsum})"
  pure (sum + vsum)

/-! ## Checked handle and report -/

def hAsk (q : RouteQuery) : RouteAsk :=
  ⟨q.secret, q.key, q.request, q.attempts, q.health, q.meter, q.now, q.random, q.classifier⟩

def hBill (b : BillingQuery) : BillingAsk := ⟨b.user, b.counters, b.balance, b.requests, b.tokens⟩

def timeNs (f : Unit → Nat) : IO (Nat × Nat) := do
  let t0 ← IO.monoNanosNow
  let c ← IO.lazyPure f
  let t1 ← IO.monoNanosNow
  pure (c, t1 - t0)

/-- The bench's config and billing section loaded once; then each command of the billing, routing
and ledger workloads asked through the handle, timed against its plain command on the same inputs.
Time per command in microseconds (`Impl.run` alone). -/
def timeHandle (n : Nat) : IO Nat := do
  let (lc, tLoad) ← timeNs fun _ => match Impl.run (.load bConfig (some bBilling)) with
    | .loaded _ => 1
    | _ => 0
  let some h := (match Impl.run (.load bConfig (some bBilling)) with
    | .loaded h => some h
    | _ => none) | return 0
  let some hr := (match Impl.run (.load rtConfig none) with
    | .loaded h => some h
    | _ => none) | return 0
  let rq ← IO.lazyPure fun _ => (List.range n).map rtQuery
  let (r1, tRoute) ← timeNs fun _ => rq.foldl (fun a q => a + routeCode (Impl.run (.route q))) 0
  let (r2, tRouteH) ← timeNs fun _ => rq.foldl (fun a q => a + routeCode (Impl.run (.routeH hr (hAsk q)))) 0
  let qs ← IO.lazyPure fun _ => (List.range n).map bQuery
  let (a1, tAdmit) ← timeNs fun _ => qs.foldl (fun a q => a + billCode (Impl.run q)) 0
  let (a2, tAdmitH) ← timeNs fun _ => qs.foldl (fun a q => a + match q with
    | .admit q b => billCode (Impl.run (.admitH h (hAsk q) (hBill b)))
    | _ => 0) 0
  let cs ← IO.lazyPure fun _ => (List.range n).map bCharge
  let (c1, tCharge) ← timeNs fun _ => cs.foldl (fun a q => a + billCode (Impl.run q)) 0
  let (c2, tChargeH) ← timeNs fun _ => cs.foldl (fun a q => a + match q with
    | .charge _ _ q => billCode (Impl.run (.chargeH h q))
    | _ => 0) 0
  let (u1, tUsage) ← timeNs fun _ => (List.range n).foldl (fun a i =>
    a + match Impl.run (.usage bConfig (rtId ((3 * i) % 50)) (.body (native (bModule ((3 * i) % 50))))) with
      | .usage u c _ => 1 + u.input + c.num % 1000003
      | _ => 0) 0
  let (u2, tUsageH) ← timeNs fun _ => (List.range n).foldl (fun a i =>
    a + match Impl.run (.usageH h (rtId ((3 * i) % 50)) (.body (native (bModule ((3 * i) % 50))))) with
      | .usage u c _ => 1 + u.input + c.num % 1000003
      | _ => 0) 0
  let rs ← IO.lazyPure fun _ => lRecords.toArray
  let some r0 := rs[0]? | return 0
  let mut L : Ledger := ⟨[], [], [], [], []⟩
  let mut tStep := 0
  let mut tStepH := 0
  let mut sum := 0
  for i in [0:n] do
    let e := lEvent rs r0 i
    let sl := lSlice L e
    let (c, d1) ← timeNs fun _ => ledgerCode (Impl.run (.ledgerStep bConfig bBilling lSettings sl e))
    let t0 ← IO.monoNanosNow
    let (c', ws) ← IO.lazyPure fun _ => match Impl.run (.ledgerStepH h lSettings sl e) with
      | o@(.ledgerStepped _ ws _ _) => (ledgerCode o, ws)
      | o => (ledgerCode o, [])
    let t1 ← IO.monoNanosNow
    tStep := tStep + d1
    tStepH := tStepH + (t1 - t0)
    sum := sum + c + c'
    L := Spec.Ledger.applyWs L ws
  let mut tView := 0
  let mut tViewH := 0
  for i in [0:n] do
    let u := (7 * i) % 600
    let acct := "a" ++ toString (u % 20)
    let cs := L.counters.filter fun c => c.window.owner == "u" ++ toString u || c.window.owner == acct
    let bal := (L.balances.find? fun b => b.owner.2 == acct).map (·.amount)
    let (c, d1) ← timeNs fun _ =>
      ledgerCode (Impl.run (.usageView bConfig bBilling (.id ("u" ++ toString u)) cs bal (bNow + 60)))
    let (c', d2) ← timeNs fun _ => ledgerCode (Impl.run (.usageViewH h (.id ("u" ++ toString u)) cs bal (bNow + 60)))
    tView := tView + d1
    tViewH := tViewH + d2
    sum := sum + c + c'
  let us (t : Nat) : Float := Float.ofNat t / 1000.0 / Float.ofNat n
  IO.println s!"handle: load {Float.ofNat tLoad / 1000.0} us (check {lc}); per command plain / handle, us: route {us tRoute} / {us tRouteH}, admit {us tAdmit} / {us tAdmitH}, charge {us tCharge} / {us tChargeH}, usage {us tUsage} / {us tUsageH}, ledger_step {us tStep} / {us tStepH}, usage_view {us tView} / {us tViewH} (check {r1 + r2 + a1 + a2 + c1 + c2 + u1 + u2 + sum})"
  pure (lc + r1 + r2 + a1 + a2 + c1 + c2 + u1 + u2 + sum)

/-- `n` ledger rows over 30 days (a row every `30 * 86400 / n` seconds, the charge records of the
billing workload under fresh request ids), reported over a 20-day period by every grouping. -/
def reportRows (n : Nat) : List LedgerRecord :=
  let rs := lRecords.toArray
  (List.range n).filterMap fun i => (rs[(7 * i) % rs.size]?).map fun r =>
    ⟨{ r with requestId := "rp-" ++ toString i }, 1700000000 + i * (30 * 86400 / n)⟩

def reportCode : Obs → Nat
  | .reported gs t => gs.length + t.requests + t.cost.num % 1000003
      + gs.foldl (fun a g => a + g.sums.requests + (g.sums.charges.foldl (fun b c => b + c.charge.num % 1000003) 0)) 0
  | .ledgerError _ => 1
  | _ => 0

def timeReport (n : Nat) : IO Nat := do
  let rows ← IO.lazyPure fun _ => reportRows n
  let k ← IO.lazyPure fun _ => rows.length
  let gs : List Grouping := [.user, .account, .plan, .model, .route, .deployment, .day, .label "team"]
  let (c, t) ← timeNs fun _ => gs.foldl (fun a g =>
    a + reportCode (Impl.run (.report rows (1700000000 + 5 * 86400) (1700000000 + 25 * 86400) g))) 0
  IO.println s!"report: {k} rows, {gs.length} groupings: {Float.ofNat t / 1000.0 / Float.ofNat gs.length} us per report (check {c})"
  pure c

/-- The rows sorted by the grouped field (the glue's ledger read), cut into chunks of `size`, each
chunk's report a part; then `reportMerge` of the parts, timed. -/
def timeMerge (n size : Nat) : IO Nat := do
  let rows ← IO.lazyPure fun _ => reportRows n
  let gs : List Grouping := [.user, .day, .label "team"]
  let mut c := 0
  let mut t := 0
  for g in gs do
    let keyOf (r : LedgerRecord) : String := ((Report.keyOf g r).getD "")
    let sorted := (rows.toArray.qsort fun a b => keyOf a < keyOf b).toList
    let chunks := (List.range ((sorted.length + size - 1) / size)).map fun i => (sorted.drop (i * size)).take size
    let parts ← IO.lazyPure fun _ => chunks.filterMap fun ch =>
      match Impl.run (.report ch 1700000000 (1700000000 + 30 * 86400) g) with
      | .reported gs t => some (⟨gs, t⟩ : ReportPart)
      | _ => none
    let (c', d) ← timeNs fun _ => reportCode (Impl.run (.reportMerge parts)) + parts.length
    c := c + c'
    t := t + d
  IO.println s!"report_merge: {n} rows in chunks of {size}, {gs.length} groupings: {Float.ofNat t / 1000.0 / Float.ofNat gs.length} us per merge (check {c})"
  pure c

/-! ## Real streaming: provider SSE fed in 1-KB cuts -/

def sse (name : String) (j : Json) : String :=
  (if name = "" then "" else "event: " ++ name ++ "\n") ++ "data: " ++ Impl.showJson j ++ "\n\n"

def thinkPiece (k : Nat) : String := "think " ++ toString k ++ " about the plan. "
def textPiece (k : Nat) : String := "word " ++ toString k ++ " of the answer. "

def ob (ms : List (String × Json)) : Json := Json.objOf ms

/-- An Anthropic stream: `n / 2` thinking deltas and a signature, `n` text deltas, a tool call in
two input fragments, the stop and usage. -/
def anthropicSse (n : Nat) : String :=
  let delta (i : Nat) (d : Json) := sse "content_block_delta" (ob [("type", .str "content_block_delta"), ("index", Json.nat i), ("delta", d)])
  let startB (i : Nat) (b : Json) := sse "content_block_start" (ob [("type", .str "content_block_start"), ("index", Json.nat i), ("content_block", b)])
  let stopB (i : Nat) := sse "content_block_stop" (ob [("type", .str "content_block_stop"), ("index", Json.nat i)])
  String.join ([sse "message_start" (ob [("type", .str "message_start"), ("message", ob [("id", .str "msg_1"),
      ("type", .str "message"), ("role", .str "assistant"), ("model", .str "m1"), ("content", Json.arrOf []),
      ("usage", ob [("input_tokens", Json.nat 9000), ("output_tokens", Json.nat 1)])])]),
    startB 0 (ob [("type", .str "thinking"), ("thinking", .str ""), ("signature", .str "")])]
  ++ (List.range (n / 2)).map (fun k => delta 0 (ob [("type", .str "thinking_delta"), ("thinking", .str (thinkPiece k))]))
  ++ [delta 0 (ob [("type", .str "signature_delta"), ("signature", .str "SIG")]), stopB 0,
      startB 1 (ob [("type", .str "text"), ("text", .str "")])]
  ++ (List.range n).map (fun k => delta 1 (ob [("type", .str "text_delta"), ("text", .str (textPiece k))]))
  ++ [stopB 1, startB 2 (ob [("type", .str "tool_use"), ("id", .str "toolu_1"), ("name", .str "run"), ("input", ob [])]),
      delta 2 (ob [("type", .str "input_json_delta"), ("partial_json", .str "{\"cmd\": ")]),
      delta 2 (ob [("type", .str "input_json_delta"), ("partial_json", .str "\"make test\"}")]), stopB 2,
      sse "message_delta" (ob [("type", .str "message_delta"), ("delta", ob [("stop_reason", .str "tool_use")]),
        ("usage", ob [("output_tokens", Json.nat 300)])]),
      sse "message_stop" (ob [("type", .str "message_stop")])])

/-- `k` characters of base64 alphabet, as a signature or encrypted reasoning is. -/
def blob (k : Nat) : String :=
  String.ofList ((List.range k).map fun i =>
    let j := (i * 7 + i / 64) % 64
    if j < 26 then Char.ofNat (65 + j) else if j < 52 then Char.ofNat (71 + j)
    else if j < 62 then Char.ofNat (j - 4) else if j = 62 then '+' else '/')

def gemChunk (parts : List Json) (rest : List (String × Json)) : String :=
  sse "" (ob [("candidates", Json.arrOf [ob ([("content", ob [("role", .str "model"), ("parts", Json.arrOf parts)])] ++ rest)])])

/-- A Gemini stream: `n / 2` thought chunks, `n` text chunks, a function call signed with a 50-KB
thoughtSignature in one chunk with the finish reason and usage. -/
def geminiSse (n : Nat) : String :=
  String.join ((List.range (n / 2)).map (fun k => gemChunk [ob [("text", .str (thinkPiece k)), ("thought", .bool true)]] [])
  ++ (List.range n).map (fun k => gemChunk [ob [("text", .str (textPiece k))]] [])
  ++ [sse "" (ob [("candidates", Json.arrOf [ob [("content", ob [("role", .str "model"), ("parts", Json.arrOf [
        ob [("functionCall", ob [("name", .str "run"), ("args", call)]), ("thoughtSignature", .str (blob (50 * 1024)))]])]),
        ("finishReason", .str "STOP")]]),
      ("usageMetadata", ob [("promptTokenCount", Json.nat 9000), ("candidatesTokenCount", Json.nat 300),
        ("totalTokenCount", Json.nat 9300)])])])

/-- A Responses stream: `n / 2` reasoning summary deltas, `n` output text deltas, a function call's
arguments, then response.completed with the whole response they add up to (with 140 KB of
encrypted reasoning: one line of over 200 KB at 100 KB of deltas). -/
def responsesSse (n : Nat) : String :=
  let thinking := String.join ((List.range (n / 2)).map thinkPiece)
  let text := String.join ((List.range n).map textPiece)
  let added (i : Nat) (it : Json) := sse "response.output_item.added" (ob [("type", .str "response.output_item.added"), ("output_index", Json.nat i), ("item", it)])
  let delta (ty : String) (i : Nat) (d : String) := sse ty (ob [("type", .str ty), ("output_index", Json.nat i), ("delta", .str d)])
  let whole := ob [("id", .str "resp_1"), ("object", .str "response"), ("status", .str "completed"), ("model", .str "m1"),
      ("output", Json.arrOf [
        ob [("type", .str "reasoning"), ("id", .str "rs_1"), ("encrypted_content", .str (blob (140 * 1024))),
          ("summary", Json.arrOf [ob [("type", .str "summary_text"), ("text", .str thinking)]])],
        ob [("type", .str "message"), ("id", .str "msg_1"), ("role", .str "assistant"), ("status", .str "completed"),
          ("content", Json.arrOf [ob [("type", .str "output_text"), ("text", .str text), ("annotations", Json.arrOf [])]])],
        ob [("type", .str "function_call"), ("id", .str "fc_1"), ("call_id", .str "call_1"), ("name", .str "run"),
          ("arguments", .str (Impl.showJson call)), ("status", .str "completed")]]),
      ("usage", ob [("input_tokens", Json.nat 9000), ("output_tokens", Json.nat 300), ("total_tokens", Json.nat 9300)])]
  String.join ([added 0 (ob [("type", .str "reasoning"), ("id", .str "rs_1")])]
  ++ (List.range (n / 2)).map (fun k => delta "response.reasoning_summary_text.delta" 0 (thinkPiece k))
  ++ [added 1 (ob [("type", .str "message"), ("id", .str "msg_1"), ("role", .str "assistant")])]
  ++ (List.range n).map (fun k => delta "response.output_text.delta" 1 (textPiece k))
  ++ [added 2 (ob [("type", .str "function_call"), ("id", .str "fc_1"), ("call_id", .str "call_1"), ("name", .str "run"), ("arguments", .str "")]),
      delta "response.function_call_arguments.delta" 2 (Impl.showJson call),
      sse "response.completed" (ob [("type", .str "response.completed"), ("response", whole)])])

def chatChunk (delta : Json) (rest : List (String × Json)) : String :=
  sse "" (ob ([("id", .str "c1"), ("object", .str "chat.completion.chunk"), ("model", .str "m1"),
    ("choices", Json.arrOf [ob [("index", Json.nat 0), ("delta", delta), ("finish_reason", .null)]])] ++ rest))

/-- A chat stream (reasoning_content dialect): `n / 2` reasoning deltas, `n` content deltas, a tool
call in two fragments, the finish reason and usage, `[DONE]`. -/
def chatSse (n : Nat) : String :=
  String.join ((List.range (n / 2)).map (fun k => chatChunk (ob [("reasoning_content", .str (thinkPiece k))]) [])
  ++ (List.range n).map (fun k => chatChunk (ob [("content", .str (textPiece k))]) [])
  ++ [chatChunk (ob [("tool_calls", Json.arrOf [ob [("index", Json.nat 0), ("id", .str "call_1"), ("type", .str "function"),
        ("function", ob [("name", .str "run"), ("arguments", .str "")])]])]) [],
      chatChunk (ob [("tool_calls", Json.arrOf [ob [("index", Json.nat 0), ("function", ob [("arguments", .str (Impl.showJson call))])]])]) [],
      sse "" (ob [("id", .str "c1"), ("object", .str "chat.completion.chunk"), ("model", .str "m1"),
        ("choices", Json.arrOf [ob [("index", Json.nat 0), ("delta", ob []), ("finish_reason", .str "tool_calls")]]),
        ("usage", ob [("prompt_tokens", Json.nat 9000), ("completion_tokens", Json.nat 300), ("total_tokens", Json.nat 9300)])]),
      "data: [DONE]\n\n"])

def streamSse : Module → Nat → String
  | .anthropic _ => anthropicSse
  | .gemini _ => geminiSse
  | .responses _ => responsesSse
  | _ => chatSse

def streamRequest : Json :=
  ob [("model", .str "x"), ("max_tokens", Json.nat 4096), ("reasoning_effort", .str "high"), ("stream", .bool true),
    ("stream_options", ob [("include_usage", .bool true)]), ("tools", Json.arrOf [fn "run", fn "read"]),
    ("messages", Json.arrOf [msg "system" "You are a careful coding agent.", msg "user" (para 0)])]

/-- The cuts of `b`, `k` bytes each. -/
def cuts (b : ByteArray) (k : Nat) : List ByteArray :=
  (List.range ((b.size + k - 1) / k)).map fun i => b.extract (i * k) (i * k + k)

/-- Inputs of the size the gateway reports on: one `report` of `n` rows by user and by day; then
`reportMerge` of `parts` parts (the rows by user cut into chunks, each chunk's report a part,
outside the timing). Time per command. -/
def timeLarge (n parts : Nat) : IO Nat := do
  let rows ← IO.lazyPure fun _ => reportRows n
  let k ← IO.lazyPure fun _ => rows.length
  let (c1, t1) ← timeNs fun _ =>
    reportCode (Impl.run (.report rows 1700000000 (1700000000 + 30 * 86400) .user))
      + reportCode (Impl.run (.report rows 1700000000 (1700000000 + 30 * 86400) .day))
  let size := (k + parts - 1) / parts
  let ps ← IO.lazyPure fun _ => (List.range parts).filterMap fun i =>
    match Impl.run (.report ((rows.drop (i * size)).take size) 1700000000 (1700000000 + 30 * 86400) .user) with
    | .reported gs t => some (⟨gs, t⟩ : ReportPart)
    | _ => none
  let (c2, t2) ← timeNs fun _ => reportCode (Impl.run (.reportMerge ps)) + ps.length
  IO.println s!"report large: {k} rows: {Float.ofNat t1 / 2000000.0} ms per report (check {c1}); report_merge of {ps.length} parts: {Float.ofNat t2 / 1000000.0} ms (check {c2})"
  pure (c1 + c2)

/-- One stream of about `bytes` bytes for target `p`, fed in 1-KB cuts then finished clean: the
time per feed, the throughput, and a checksum of the pieces (their length, and whether the last
is `[DONE]`). -/
def timeStream (p : Profile) (bytes : Nat) : IO Nat := do
  let per := ((streamSse p.module 20).length - (streamSse p.module 0).length) / 30
  let text ← IO.lazyPure fun _ => streamSse p.module (bytes * 2 / (3 * per))
  let cs ← IO.lazyPure fun _ => cuts text.toUTF8 1024
  let size ← IO.lazyPure fun _ => text.utf8ByteSize
  let k ← IO.lazyPure fun _ => cs.length
  let t0 ← IO.monoNanosNow
  let r ← IO.lazyPure fun _ =>
    match Impl.run (.streamStart p streamRequest ⟨"chatcmpl-1", 0⟩ none) with
    | .streamed st _ _ =>
      let (st, n) := cs.foldl (fun (st, n) c => match Impl.run (.streamFeed st c) with
        | .streamed st ps _ => (st, n + (ps.map String.length).sum)
        | _ => (st, n)) (st, 0)
      match Impl.run (.streamFinish st .clean) with
      | .streamed _ ps fb => n + (ps.map String.length).sum + (if ps.getLast? = some "data: [DONE]\n\n" && fb.isNone then 1000000 else 0)
      | _ => n
    | _ => 0
  let t1 ← IO.monoNanosNow
  let us := Float.ofNat (t1 - t0) / 1000.0
  IO.println s!"stream {p.module.name} ({size} B, {k} feeds of 1 KB): {us / Float.ofNat k} us per feed, {Float.ofNat size / 1048576.0 / (us / 1000000.0)} MB/s, check {r}"
  pure r

/-- 300 KB and 1 MB of command text per target: chat and reply from text, timed apart; then
route decisions; then a stream per streaming target at 50 KB and 100 KB of deltas (with the large
Gemini and Responses events). -/
def main : IO Unit := do
  let mut sum := 0
  for (label, bytes) in [("300KB", 300 * 1024), ("1MB", 1048576)] do
    for p in targets do
      sum := sum + (← time p label bytes)
  sum := sum + (← timeRoute 2000)
  sum := sum + (← timeBilling 300)
  sum := sum + (← timeLedger 2000 1000)
  sum := sum + (← timeHandle 300)
  sum := sum + (← timeReport 2000)
  sum := sum + (← timeMerge 12000 1000)
  sum := sum + (← timeLarge 10000 2000)
  for bytes in [50 * 1024, 100 * 1024] do
    for p in targets do
      sum := sum + (← timeStream p bytes)
  IO.println s!"checksum {sum}"
