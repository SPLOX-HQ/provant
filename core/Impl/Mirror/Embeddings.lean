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
import Impl.Mirror.Client
import Impl.Prim.Client
import Impl.Mirror.ClientB
import Impl.Mirror.Config
import Impl.Prim.Config
import Impl.Mirror.ConfigB
import Impl.Mirror.Router

/-
Impl.Mirror.Embeddings: the definitions of Spec.Embeddings that reach a recursion whose depth grows
with the input, written again on loops. Each `f` is here as `fR`, which calls the R versions (the
loops themselves are in Impl/Prim and Impl/PrimI), and `fR_eq : @fR = @f` proves the two equal.
Maintained by hand: a change of `f` needs the same change here, and the proof fails until it is
made.
-/

namespace Spec.Embeddings

open Json

def tokens?R (j : Json) : Option (List Nat) :=
  match j.items?R with
  | some (x :: xs) => (x :: xs).mapM nat?
  | _ => none

theorem tokens?R_eq : @_root_.Spec.Embeddings.tokens?R = @_root_.Spec.Embeddings.tokens? := by
  first
  | (delta _root_.Spec.Embeddings.tokens?R; (try simp only [Spec.Json.items?R_eq]); (try rfl); done)
  | (delta _root_.Spec.Embeddings.tokens?R _root_.Spec.Embeddings.tokens?; (try simp only [Spec.Json.items?R_eq]); (try rfl); done)
  | (delta _root_.Spec.Embeddings.tokens?R _root_.Spec.Embeddings.tokens?R._f _root_.Spec.Embeddings.tokens? _root_.Spec.Embeddings.tokens?._f; (try simp only [Spec.Json.items?R_eq]); (try rfl); done)
  | (delta _root_.Spec.Embeddings.tokens?R _root_.Spec.Embeddings.tokens?R._unary _root_.Spec.Embeddings.tokens? _root_.Spec.Embeddings.tokens?._unary; (try simp only [Spec.Json.items?R_eq]); (try rfl); done)

def inputOfR (j : Json) : Option (List String × List Nat) :=
  match j with
  | .str s => some ([s], [])
  | .arr is =>
    match is.toListR with
    | [] => none
    | xs =>
      match xs.mapM str? with
      | some ss => some (ss, [])
      | none =>
        match tokens?R j with
        | some ts => some ([], ts)
        | none => (xs.mapM tokens?R).map fun tss => ([], tss.flatten)
  | _ => none

theorem inputOfR_eq : @_root_.Spec.Embeddings.inputOfR = @_root_.Spec.Embeddings.inputOf := by
  first
  | (delta _root_.Spec.Embeddings.inputOfR; (try simp only [Spec.Embeddings.tokens?R_eq, Spec.Json.Items.toListR_eq]); (try rfl); done)
  | (delta _root_.Spec.Embeddings.inputOfR _root_.Spec.Embeddings.inputOf; (try simp only [Spec.Embeddings.tokens?R_eq, Spec.Json.Items.toListR_eq]); (try rfl); done)
  | (delta _root_.Spec.Embeddings.inputOfR _root_.Spec.Embeddings.inputOfR._f _root_.Spec.Embeddings.inputOf _root_.Spec.Embeddings.inputOf._f; (try simp only [Spec.Embeddings.tokens?R_eq, Spec.Json.Items.toListR_eq]); (try rfl); done)
  | (delta _root_.Spec.Embeddings.inputOfR _root_.Spec.Embeddings.inputOfR._unary _root_.Spec.Embeddings.inputOf _root_.Spec.Embeddings.inputOf._unary; (try simp only [Spec.Embeddings.tokens?R_eq, Spec.Json.Items.toListR_eq]); (try rfl); done)

def problemR (j : Json) : Option (String × String) :=
  match j with
  | .obj ms =>
    match ms.toListR.find? (fun (k, _) => !known.contains k) with
    | some (k, _) => some ("an unknown member " ++ k, k)
    | none =>
      if modelBad (Client.get j "model") then some ("a request without model", "model") else
      match j.field? "input" with
      | none => some ("a request without input", "input")
      | some v =>
        if (inputOfR v).isNone then some ("an invalid input", "input")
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

theorem problemR.userBad_eq : @_root_.Spec.Embeddings.problemR.userBad = @_root_.Spec.Embeddings.problem.userBad := by
  first
  | (delta _root_.Spec.Embeddings.problemR.userBad; (try simp only [Spec.Embeddings.inputOfR_eq, Spec.Json.Members.toListR_eq]); (try rfl); done)
  | (delta _root_.Spec.Embeddings.problemR.userBad _root_.Spec.Embeddings.problem.userBad; (try simp only [Spec.Embeddings.inputOfR_eq, Spec.Json.Members.toListR_eq]); (try rfl); done)
  | (delta _root_.Spec.Embeddings.problemR.userBad _root_.Spec.Embeddings.problemR.userBad._f _root_.Spec.Embeddings.problem.userBad _root_.Spec.Embeddings.problem.userBad._f; (try simp only [Spec.Embeddings.inputOfR_eq, Spec.Json.Members.toListR_eq]); (try rfl); done)
  | (delta _root_.Spec.Embeddings.problemR.userBad _root_.Spec.Embeddings.problemR.userBad._unary _root_.Spec.Embeddings.problem.userBad _root_.Spec.Embeddings.problem.userBad._unary; (try simp only [Spec.Embeddings.inputOfR_eq, Spec.Json.Members.toListR_eq]); (try rfl); done)

theorem problemR.encodingBad_eq : @_root_.Spec.Embeddings.problemR.encodingBad = @_root_.Spec.Embeddings.problem.encodingBad := by
  first
  | (delta _root_.Spec.Embeddings.problemR.encodingBad; (try simp only [Spec.Embeddings.inputOfR_eq, Spec.Embeddings.problemR.userBad_eq, Spec.Json.Members.toListR_eq]); (try rfl); done)
  | (delta _root_.Spec.Embeddings.problemR.encodingBad _root_.Spec.Embeddings.problem.encodingBad; (try simp only [Spec.Embeddings.inputOfR_eq, Spec.Embeddings.problemR.userBad_eq, Spec.Json.Members.toListR_eq]); (try rfl); done)
  | (delta _root_.Spec.Embeddings.problemR.encodingBad _root_.Spec.Embeddings.problemR.encodingBad._f _root_.Spec.Embeddings.problem.encodingBad _root_.Spec.Embeddings.problem.encodingBad._f; (try simp only [Spec.Embeddings.inputOfR_eq, Spec.Embeddings.problemR.userBad_eq, Spec.Json.Members.toListR_eq]); (try rfl); done)
  | (delta _root_.Spec.Embeddings.problemR.encodingBad _root_.Spec.Embeddings.problemR.encodingBad._unary _root_.Spec.Embeddings.problem.encodingBad _root_.Spec.Embeddings.problem.encodingBad._unary; (try simp only [Spec.Embeddings.inputOfR_eq, Spec.Embeddings.problemR.userBad_eq, Spec.Json.Members.toListR_eq]); (try rfl); done)

theorem problemR.dimensionsBad_eq : @_root_.Spec.Embeddings.problemR.dimensionsBad = @_root_.Spec.Embeddings.problem.dimensionsBad := by
  first
  | (delta _root_.Spec.Embeddings.problemR.dimensionsBad; (try simp only [Spec.Embeddings.inputOfR_eq, Spec.Embeddings.problemR.encodingBad_eq, Spec.Embeddings.problemR.userBad_eq, Spec.Json.Members.toListR_eq]); (try rfl); done)
  | (delta _root_.Spec.Embeddings.problemR.dimensionsBad _root_.Spec.Embeddings.problem.dimensionsBad; (try simp only [Spec.Embeddings.inputOfR_eq, Spec.Embeddings.problemR.encodingBad_eq, Spec.Embeddings.problemR.userBad_eq, Spec.Json.Members.toListR_eq]); (try rfl); done)
  | (delta _root_.Spec.Embeddings.problemR.dimensionsBad _root_.Spec.Embeddings.problemR.dimensionsBad._f _root_.Spec.Embeddings.problem.dimensionsBad _root_.Spec.Embeddings.problem.dimensionsBad._f; (try simp only [Spec.Embeddings.inputOfR_eq, Spec.Embeddings.problemR.encodingBad_eq, Spec.Embeddings.problemR.userBad_eq, Spec.Json.Members.toListR_eq]); (try rfl); done)
  | (delta _root_.Spec.Embeddings.problemR.dimensionsBad _root_.Spec.Embeddings.problemR.dimensionsBad._unary _root_.Spec.Embeddings.problem.dimensionsBad _root_.Spec.Embeddings.problem.dimensionsBad._unary; (try simp only [Spec.Embeddings.inputOfR_eq, Spec.Embeddings.problemR.encodingBad_eq, Spec.Embeddings.problemR.userBad_eq, Spec.Json.Members.toListR_eq]); (try rfl); done)

theorem problemR.modelBad_eq : @_root_.Spec.Embeddings.problemR.modelBad = @_root_.Spec.Embeddings.problem.modelBad := by
  first
  | (delta _root_.Spec.Embeddings.problemR.modelBad; (try simp only [Spec.Embeddings.inputOfR_eq, Spec.Embeddings.problemR.dimensionsBad_eq, Spec.Embeddings.problemR.encodingBad_eq, Spec.Embeddings.problemR.userBad_eq, Spec.Json.Members.toListR_eq]); (try rfl); done)
  | (delta _root_.Spec.Embeddings.problemR.modelBad _root_.Spec.Embeddings.problem.modelBad; (try simp only [Spec.Embeddings.inputOfR_eq, Spec.Embeddings.problemR.dimensionsBad_eq, Spec.Embeddings.problemR.encodingBad_eq, Spec.Embeddings.problemR.userBad_eq, Spec.Json.Members.toListR_eq]); (try rfl); done)
  | (delta _root_.Spec.Embeddings.problemR.modelBad _root_.Spec.Embeddings.problemR.modelBad._f _root_.Spec.Embeddings.problem.modelBad _root_.Spec.Embeddings.problem.modelBad._f; (try simp only [Spec.Embeddings.inputOfR_eq, Spec.Embeddings.problemR.dimensionsBad_eq, Spec.Embeddings.problemR.encodingBad_eq, Spec.Embeddings.problemR.userBad_eq, Spec.Json.Members.toListR_eq]); (try rfl); done)
  | (delta _root_.Spec.Embeddings.problemR.modelBad _root_.Spec.Embeddings.problemR.modelBad._unary _root_.Spec.Embeddings.problem.modelBad _root_.Spec.Embeddings.problem.modelBad._unary; (try simp only [Spec.Embeddings.inputOfR_eq, Spec.Embeddings.problemR.dimensionsBad_eq, Spec.Embeddings.problemR.encodingBad_eq, Spec.Embeddings.problemR.userBad_eq, Spec.Json.Members.toListR_eq]); (try rfl); done)

theorem problemR_eq : @_root_.Spec.Embeddings.problemR = @_root_.Spec.Embeddings.problem := by
  first
  | (delta _root_.Spec.Embeddings.problemR; (try simp only [Spec.Embeddings.inputOfR_eq, Spec.Embeddings.problemR.dimensionsBad_eq, Spec.Embeddings.problemR.encodingBad_eq, Spec.Embeddings.problemR.modelBad_eq, Spec.Embeddings.problemR.userBad_eq, Spec.Json.Members.toListR_eq]); (try rfl); done)
  | (delta _root_.Spec.Embeddings.problemR _root_.Spec.Embeddings.problem; (try simp only [Spec.Embeddings.inputOfR_eq, Spec.Embeddings.problemR.dimensionsBad_eq, Spec.Embeddings.problemR.encodingBad_eq, Spec.Embeddings.problemR.modelBad_eq, Spec.Embeddings.problemR.userBad_eq, Spec.Json.Members.toListR_eq]); (try rfl); done)
  | (delta _root_.Spec.Embeddings.problemR _root_.Spec.Embeddings.problemR._f _root_.Spec.Embeddings.problem _root_.Spec.Embeddings.problem._f; (try simp only [Spec.Embeddings.inputOfR_eq, Spec.Embeddings.problemR.dimensionsBad_eq, Spec.Embeddings.problemR.encodingBad_eq, Spec.Embeddings.problemR.modelBad_eq, Spec.Embeddings.problemR.userBad_eq, Spec.Json.Members.toListR_eq]); (try rfl); done)
  | (delta _root_.Spec.Embeddings.problemR _root_.Spec.Embeddings.problemR._unary _root_.Spec.Embeddings.problem _root_.Spec.Embeddings.problem._unary; (try simp only [Spec.Embeddings.inputOfR_eq, Spec.Embeddings.problemR.dimensionsBad_eq, Spec.Embeddings.problemR.encodingBad_eq, Spec.Embeddings.problemR.modelBad_eq, Spec.Embeddings.problemR.userBad_eq, Spec.Json.Members.toListR_eq]); (try rfl); done)

def readR (j : Json) : Except (String × String) Request :=
  match problemR j with
  | some e => .error e
  | none => .ok ⟨(j.field? "input").getD .null, j.field? "dimensions", j.field? "encoding_format"⟩

theorem readR_eq : @_root_.Spec.Embeddings.readR = @_root_.Spec.Embeddings.read := by
  first
  | (delta _root_.Spec.Embeddings.readR; (try simp only [Spec.Embeddings.problemR_eq]); (try rfl); done)
  | (delta _root_.Spec.Embeddings.readR _root_.Spec.Embeddings.read; (try simp only [Spec.Embeddings.problemR_eq]); (try rfl); done)
  | (delta _root_.Spec.Embeddings.readR _root_.Spec.Embeddings.readR._f _root_.Spec.Embeddings.read _root_.Spec.Embeddings.read._f; (try simp only [Spec.Embeddings.problemR_eq]); (try rfl); done)
  | (delta _root_.Spec.Embeddings.readR _root_.Spec.Embeddings.readR._unary _root_.Spec.Embeddings.read _root_.Spec.Embeddings.read._unary; (try simp only [Spec.Embeddings.problemR_eq]); (try rfl); done)

def featuresR (j : Json) : Features :=
  let (texts, toks) := ((j.field? "input").bind inputOfR).getD ([], [])
  { needs := [.embeddings]
    estimate := ((texts.map String.utf8ByteSize).sumR + 3) / 4 + toks.length
    turnBoundary := true
    toolLoop := false
    maxTokens := none
    effort := none }

theorem featuresR_eq : @_root_.Spec.Embeddings.featuresR = @_root_.Spec.Embeddings.features := by
  first
  | (delta _root_.Spec.Embeddings.featuresR; (try simp only [List.sumR_eq, Spec.Embeddings.inputOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Embeddings.featuresR _root_.Spec.Embeddings.features; (try simp only [List.sumR_eq, Spec.Embeddings.inputOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Embeddings.featuresR _root_.Spec.Embeddings.featuresR._f _root_.Spec.Embeddings.features _root_.Spec.Embeddings.features._f; (try simp only [List.sumR_eq, Spec.Embeddings.inputOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Embeddings.featuresR _root_.Spec.Embeddings.featuresR._unary _root_.Spec.Embeddings.features _root_.Spec.Embeddings.features._unary; (try simp only [List.sumR_eq, Spec.Embeddings.inputOfR_eq]); (try rfl); done)

def nativeR (m : Module) (name : String) (r : Request) : Except (String × String) (String × Json) :=
  let opt := fun (k : String) (v : Option Json) => (v.map fun x => (k, x)).toList
  let texts := ((inputOfR r.input).map (·.2.isEmpty)).getD false
  let openai : Except (String × String) (String × Json) :=
    .ok ("/embeddings", objOfR ([("model", .str name), ("input", r.input)]
      ++ opt "dimensions" r.dimensions ++ opt "encoding_format" r.encodingFormat))
  match m with
  | .chat _ _ | .responses _ => openai
  | .mistral =>
    if !texts then bad "token input is not supported by the target" "input"
    else if r.dimensions.isSome then bad "dimensions is not supported by the target" "dimensions"
    else if r.encodingFormat.isSome then bad "encoding_format is not supported by the target" "encoding_format"
    else .ok ("/embeddings", objOfR [("model", .str name), ("input", r.input)])
  | .ollama =>
    if !texts then bad "token input is not supported by the target" "input"
    else if r.encodingFormat.isSome then bad "encoding_format is not supported by the target" "encoding_format"
    else .ok ("/api/embed", objOfR ([("model", .str name), ("input", r.input)] ++ opt "dimensions" r.dimensions))
  | _ => bad "a target without an embeddings endpoint" "model"

theorem nativeR_eq : @_root_.Spec.Embeddings.nativeR = @_root_.Spec.Embeddings.native := by
  first
  | (delta _root_.Spec.Embeddings.nativeR; (try simp only [Spec.Embeddings.inputOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Embeddings.nativeR _root_.Spec.Embeddings.native; (try simp only [Spec.Embeddings.inputOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Embeddings.nativeR _root_.Spec.Embeddings.nativeR._f _root_.Spec.Embeddings.native _root_.Spec.Embeddings.native._f; (try simp only [Spec.Embeddings.inputOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)
  | (delta _root_.Spec.Embeddings.nativeR _root_.Spec.Embeddings.nativeR._unary _root_.Spec.Embeddings.native _root_.Spec.Embeddings.native._unary; (try simp only [Spec.Embeddings.inputOfR_eq, Spec.Json.objOfR_eq]); (try rfl); done)

def routedObsR (c : Config) (d : String) (j : Json) : Obs :=
  let c := c.basis
  match c.checkR with
  | some e => .invalidConfig e
  | none =>
    match c.info d with
    | none => .unknownDeployment d
    | some (dep, pc, mc) =>
      let p := profileOf dep pc mc
      match readR j with
      | .error (rule, param) => .error (gatewayError p .invalidRequest 400 rule (some param) none)
      | .ok r =>
        if !mc.capabilities.embeddings then
          .error (gatewayError p .unsupportedFeature 400 "a model without embeddings" (some "model") none)
        else
          match nativeR pc.module dep.name r with
          | .error (rule, param) => .error (gatewayError p .unsupportedFeature 400 rule (some param) none)
          | .ok (path, body) => .request ⟨path, [], body⟩

theorem routedObsR_eq : @_root_.Spec.Embeddings.routedObsR = @_root_.Spec.Embeddings.routedObs := by
  first
  | (delta _root_.Spec.Embeddings.routedObsR; (try simp only [Spec.Config.checkR_eq, Spec.Embeddings.nativeR_eq, Spec.Embeddings.readR_eq]); (try rfl); done)
  | (delta _root_.Spec.Embeddings.routedObsR _root_.Spec.Embeddings.routedObs; (try simp only [Spec.Config.checkR_eq, Spec.Embeddings.nativeR_eq, Spec.Embeddings.readR_eq]); (try rfl); done)
  | (delta _root_.Spec.Embeddings.routedObsR _root_.Spec.Embeddings.routedObsR._f _root_.Spec.Embeddings.routedObs _root_.Spec.Embeddings.routedObs._f; (try simp only [Spec.Config.checkR_eq, Spec.Embeddings.nativeR_eq, Spec.Embeddings.readR_eq]); (try rfl); done)
  | (delta _root_.Spec.Embeddings.routedObsR _root_.Spec.Embeddings.routedObsR._unary _root_.Spec.Embeddings.routedObs _root_.Spec.Embeddings.routedObs._unary; (try simp only [Spec.Config.checkR_eq, Spec.Embeddings.nativeR_eq, Spec.Embeddings.readR_eq]); (try rfl); done)

def routeObsR (q : RouteQuery) : Obs :=
  let q := { q with config := q.config.basis, random := q.random % 4294967296 }
  match q.config.checkR with
  | some e => .invalidConfig e
  | none => .routed (decideBR noBudget q Embeddings.featuresR)

theorem routeObsR_eq : @_root_.Spec.Embeddings.routeObsR = @_root_.Spec.Embeddings.routeObs := by
  first
  | (delta _root_.Spec.Embeddings.routeObsR; (try simp only [Spec.Config.checkR_eq, Spec.Embeddings.featuresR_eq, Spec.decideBR_eq, Spec.featuresR_eq]); (try rfl); done)
  | (delta _root_.Spec.Embeddings.routeObsR _root_.Spec.Embeddings.routeObs; (try simp only [Spec.Config.checkR_eq, Spec.Embeddings.featuresR_eq, Spec.decideBR_eq, Spec.featuresR_eq]); (try rfl); done)
  | (delta _root_.Spec.Embeddings.routeObsR _root_.Spec.Embeddings.routeObsR._f _root_.Spec.Embeddings.routeObs _root_.Spec.Embeddings.routeObs._f; (try simp only [Spec.Config.checkR_eq, Spec.Embeddings.featuresR_eq, Spec.decideBR_eq, Spec.featuresR_eq]); (try rfl); done)
  | (delta _root_.Spec.Embeddings.routeObsR _root_.Spec.Embeddings.routeObsR._unary _root_.Spec.Embeddings.routeObs _root_.Spec.Embeddings.routeObs._unary; (try simp only [Spec.Config.checkR_eq, Spec.Embeddings.featuresR_eq, Spec.decideBR_eq, Spec.featuresR_eq]); (try rfl); done)

def dialectObsR (c : Config) (d : String) : Obs :=
  let c := c.basis
  match c.checkR with
  | some e => .invalidConfig e
  | none =>
    match c.info d with
    | none => .unknownDeployment d
    | some (_, p, _) => .dialect (dialect p.module)

theorem dialectObsR_eq : @_root_.Spec.Embeddings.dialectObsR = @_root_.Spec.Embeddings.dialectObs := by
  first
  | (delta _root_.Spec.Embeddings.dialectObsR; (try simp only [Spec.Config.checkR_eq]); (try rfl); done)
  | (delta _root_.Spec.Embeddings.dialectObsR _root_.Spec.Embeddings.dialectObs; (try simp only [Spec.Config.checkR_eq]); (try rfl); done)
  | (delta _root_.Spec.Embeddings.dialectObsR _root_.Spec.Embeddings.dialectObsR._f _root_.Spec.Embeddings.dialectObs _root_.Spec.Embeddings.dialectObs._f; (try simp only [Spec.Config.checkR_eq]); (try rfl); done)
  | (delta _root_.Spec.Embeddings.dialectObsR _root_.Spec.Embeddings.dialectObsR._unary _root_.Spec.Embeddings.dialectObs _root_.Spec.Embeddings.dialectObs._unary; (try simp only [Spec.Config.checkR_eq]); (try rfl); done)

end Spec.Embeddings
