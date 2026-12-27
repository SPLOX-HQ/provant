import Spec.Client
import Spec.Router
/-
Embeddings: an OpenAI embeddings request read, routed with the one need `embeddings`, and translated
for a deployment; and the wire family of a deployment. In words: docs/SPEC.md, section "Embeddings".
-/
namespace Spec.Embeddings
open Json

/-- The members an embeddings request may have; any other is refused by name. -/
def known : List String := ["model", "input", "dimensions", "encoding_format", "user"]

/-- A token array: a non-empty array of natural numbers. -/
def tokens? (j : Json) : Option (List Nat) :=
  match j.items? with
  | some (x :: xs) => (x :: xs).mapM nat?
  | _ => none

/-- What an `input` holds, if it is one: the texts and the tokens. A string; a non-empty array of
strings; a token array; a non-empty array of token arrays. -/
def inputOf (j : Json) : Option (List String × List Nat) :=
  match j with
  | .str s => some ([s], [])
  | .arr is =>
    match is.toList with
    | [] => none
    | xs =>
      match xs.mapM str? with
      | some ss => some (ss, [])
      | none =>
        match tokens? j with
        | some ts => some ([], ts)
        | none => (xs.mapM tokens?).map fun tss => ([], tss.flatten)
  | _ => none

/-- An embeddings request read: its `input`, `dimensions` and `encoding_format` as written (a
member absent: none; a null member is kept as it is), or the rule it breaks and the member. -/
structure Request where
  input : Json
  dimensions : Option Json
  encodingFormat : Option Json

def bad {α : Type} (rule path : String) : Except (String × String) α := .error (rule, path)

/-- What is wrong with an embeddings request, the first in this order: an object of known members only, `model` a string, `input` one of the
`inputOf` forms, `dimensions` a positive whole number, `encoding_format` `"float"` or `"base64"`,
`user` a string; a null `dimensions`, `encoding_format` or `user` is as absent (and is sent on as
it is). -/
def problem (j : Json) : Option (String × String) :=
  match j with
  | .obj ms =>
    match ms.toList.find? (fun (k, _) => !known.contains k) with
    | some (k, _) => some ("an unknown member " ++ k, k)
    | none =>
      if modelBad (Client.get j "model") then some ("a request without model", "model") else
      match j.field? "input" with
      | none => some ("a request without input", "input")
      | some v =>
        if (inputOf v).isNone then some ("an invalid input", "input")
        else if dimensionsBad (Client.get j "dimensions") then some ("an invalid dimensions", "dimensions")
        else if encodingBad (Client.get j "encoding_format") then some ("an invalid encoding_format", "encoding_format")
        else if userBad (Client.get j "user") then some ("an invalid user", "user")
        else none
  | _ => some ("a request that is not a JSON object", "")
where
  modelBad : Option Json → Bool
    | some (.str _) => false
    | _ => true
  dimensionsBad : Option Json → Bool
    | some v => (v.nat?.filter (0 < ·)).isNone
    | none => false
  encodingBad : Option Json → Bool
    | some (.str "float") | some (.str "base64") | none => false
    | _ => true
  userBad : Option Json → Bool
    | some (.str _) | none => false
    | _ => true

/-- The request read (`problem` none), its members as written. -/
def read (j : Json) : Except (String × String) Request :=
  match problem j with
  | some e => .error e
  | none => .ok ⟨(j.field? "input").getD .null, j.field? "dimensions", j.field? "encoding_format"⟩

/-- What routing reads of an embeddings request: it needs `embeddings` and nothing else; its
estimate is ⌈UTF-8 bytes of its texts / 4⌉ plus its tokens; it is its own turn (no route state is
carried, no tool loop); no output limit, no effort. -/
def features (j : Json) : Features :=
  let (texts, toks) := ((j.field? "input").bind inputOf).getD ([], [])
  { needs := [.embeddings]
    estimate := ((texts.map String.utf8ByteSize).sum + 3) / 4 + toks.length
    turnBoundary := true
    toolLoop := false
    maxTokens := none
    effort := none }

/-- The path and body for a module, from the deployment's model name and the request, or the
member the target refuses. The OpenAI shape (chat completions dialects, OpenAI Responses hosts):
`/embeddings` with `model`, `input`, `dimensions`, `encoding_format`. Mistral: `/embeddings` with
`model`, `input` (texts only; no `dimensions`, no `encoding_format`). Ollama: `/api/embed` with
`model`, `input` (texts only), `dimensions` (no `encoding_format`). Every other module has no
embeddings endpoint (`model`). -/
def native (m : Module) (name : String) (r : Request) : Except (String × String) (String × Json) :=
  let opt := fun (k : String) (v : Option Json) => (v.map fun x => (k, x)).toList
  let texts := ((inputOf r.input).map (·.2.isEmpty)).getD false
  let openai : Except (String × String) (String × Json) :=
    .ok ("/embeddings", objOf ([("model", .str name), ("input", r.input)]
      ++ opt "dimensions" r.dimensions ++ opt "encoding_format" r.encodingFormat))
  match m with
  | .chat _ _ | .responses _ => openai
  | .mistral =>
    if !texts then bad "token input is not supported by the target" "input"
    else if r.dimensions.isSome then bad "dimensions is not supported by the target" "dimensions"
    else if r.encodingFormat.isSome then bad "encoding_format is not supported by the target" "encoding_format"
    else .ok ("/embeddings", objOf [("model", .str name), ("input", r.input)])
  | .ollama =>
    if !texts then bad "token input is not supported by the target" "input"
    else if r.encodingFormat.isSome then bad "encoding_format is not supported by the target" "encoding_format"
    else .ok ("/api/embed", objOf ([("model", .str name), ("input", r.input)] ++ opt "dimensions" r.dimensions))
  | _ => bad "a target without an embeddings endpoint" "model"

/-- The `embeddingsRouted` command: the config checked (in the basis); the deployment (unknown:
`unknownDeployment`); the request read (invalid_request); the deployment's model has `embeddings`
(else unsupported_feature at `model`); the target's request (a member it refuses:
unsupported_feature at it). Errors are the gateway's, status 400, for the deployment's profile. -/
def routedObs (c : Config) (d : String) (j : Json) : Obs :=
  let c := c.basis
  match c.check with
  | some e => .invalidConfig e
  | none =>
    match c.info d with
    | none => .unknownDeployment d
    | some (dep, pc, mc) =>
      let p := profileOf dep pc mc
      match read j with
      | .error (rule, param) => .error (gatewayError p .invalidRequest 400 rule (some param) none)
      | .ok r =>
        if !mc.capabilities.embeddings then
          .error (gatewayError p .unsupportedFeature 400 "a model without embeddings" (some "model") none)
        else
          match native pc.module dep.name r with
          | .error (rule, param) => .error (gatewayError p .unsupportedFeature 400 rule (some param) none)
          | .ok (path, body) => .request ⟨path, [], body⟩

/-- The `routeEmbeddings` command: `route` of the query with the embeddings features. -/
def routeObs (q : RouteQuery) : Obs :=
  let q := { q with config := q.config.basis, random := q.random % 4294967296 }
  match q.config.check with
  | some e => .invalidConfig e
  | none => .routed (decideB noBudget q Embeddings.features)

/-- The wire family of a module. -/
def dialect : Module → Dialect
  | .anthropic _ => .anthropic
  | .gemini _ => .gemini
  | .geminiInteractions => .interactions
  | .responses _ => .responses
  | .bedrockConverse => .converse
  | .chat _ _ | .mistral => .chat
  | .cohere => .cohere
  | .ollama => .ollama

/-- The `dialectOf` command: the config checked (in the basis), the deployment's module's wire. -/
def dialectObs (c : Config) (d : String) : Obs :=
  let c := c.basis
  match c.check with
  | some e => .invalidConfig e
  | none =>
    match c.info d with
    | none => .unknownDeployment d
    | some (_, p, _) => .dialect (dialect p.module)

end Spec.Embeddings
