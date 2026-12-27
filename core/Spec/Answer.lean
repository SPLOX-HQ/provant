import Spec.Stream
import Spec.Billing
import Spec.Embeddings

/-!
What a stream session reports of the usage it read and the content it forwarded (`report`), and the
charge of an answer given as such a report or whole (`chargeAnswerObs`), a token count the provider
did not report validly being estimated.
-/
namespace Spec

namespace Answer
open Json _root_.Spec.Stream

/-! ## The stream report -/

/-- The body the stream adds up to, as metering reads it: its metering members (`reported`);
except that an Anthropic stream that stops for a refusal adds up to a body with no usage, and a
Gemini stream whose prompt was blocked to its promptFeedback alone (`Anthropic.assemble`,
`Gemini.assemble`). -/
def meterBody (st : StreamState) : Json :=
  match st.setup.profile.module with
  | .anthropic _ => if st.refusal.isSome then objOf [] else .obj st.reported
  | .gemini _ =>
    match st.reported.get? "promptFeedback" with
    | some f => objOf [("promptFeedback", f)]
    | none => .obj st.reported
  | _ => .obj st.reported

/-- The input side of a usage record, and its output side. -/
def inputOf (u : UsageRecord) : InputTokens := ⟨u.input, u.cacheRead, u.cacheWrite⟩
def outputOf (u : UsageRecord) : OutputTokens := ⟨u.output, u.reasoning⟩

/-- The usage a stream has read, as `usage` reads the body it adds up to (`Usage.ofBody`): both
sides once the stream completed, its input side only before (or when it ended otherwise); none of a
side when that usage is missing, invalid or inconsistent. -/
def usageRead (st : StreamState) : UsageRead :=
  match Usage.ofBody st.setup.profile.module (meterBody st) with
  | .ok u => ⟨some (inputOf u), if st.phase = .completed then some (outputOf u) else none⟩
  | .error _ => ⟨none, none⟩

/-- What a stream reports at any point: the usage read, the images and server-side tool calls as
`charge` counts them in the body it adds up to, the content bytes forwarded, its phase. -/
def report (st : StreamState) : StreamReport :=
  let m := st.setup.profile.module
  ⟨usageRead st, Billing.images m (meterBody st), Billing.toolCalls m (meterBody st), st.forwarded, st.phase⟩

/-- A stream that ends with an error: `interrupted` once it showed something, else `failed`. -/
def broke (st : StreamState) : StreamState :=
  { st with phase := if st.started then .interrupted else .failed }

/-- The state a session of module `m` is left in when it was fed the whole stream `s` and the
transport ended clean (`Stream.close`), told by the core: an error ends it (`broke`); else its reply
is finished and what was not shown of it is shown (its bytes forwarded), and it has completed. -/
def wholeEnd (m : Module) (s : StreamInput) : StreamState :=
  let (st, _, f) := coreRun m s
  if f.isSome then broke st else
  let su := coreSetup m
  match raw st with
  | .error _ => broke st
  | .ok r =>
    match finish su.profile su.conversation none r with
    | .error _ => broke st
    | .ok r =>
      match rest su.profile su.conversation st r with
      | none => broke st
      | some ds => { st with phase := .completed, forwarded := st.forwarded + (ds.map Delta.bytes).sum }

/-! ## The charge of an answer -/

/-- The UTF-8 bytes of the client request's text, as the router reads it for its estimate: each
message's content string or the texts of its content parts (`Features.textBytes`), and an
embeddings request's input strings. -/
def textBytes (req : Json) : Nat :=
  ((Features.messages req).map Features.textBytes).sum
    + (((((req.field? "input").bind Embeddings.inputOf).getD ([], [])).1).map String.utf8ByteSize).sum

/-- The client request's output limit: the smallest of `max_tokens`, `max_completion_tokens` and
`max_output_tokens` it gives; none when it gives none. -/
def outputLimit (req : Json) : Option Nat :=
  (["max_tokens", "max_completion_tokens", "max_output_tokens"].filterMap req.getNat).foldl
    (fun acc n => some ((acc.map (min n)).getD n)) none

/-- ⌈n / b⌉: the tokens estimated for `n` bytes at `b` bytes per token (absent: 4). -/
def tokens (b : Option Ratio) (n : Nat) : Nat :=
  let r := b.getD ⟨4, 1⟩
  (n * r.den + r.num - 1) / r.num

/-- The output tokens estimated for `f` content bytes: ⌈f / b⌉, at most the request's limit. -/
def outputTokens (b : Option Ratio) (req : Json) (f : Nat) : Nat :=
  match outputLimit req with
  | some l => min (tokens b f) l
  | none => tokens b f

/-- The content bytes of a reply: the UTF-8 bytes of its texts, reasoning, tool names and tool
arguments (as compact JSON). -/
def contentBytes : Reply → Nat
  | .turn t _ _ => (t.parts.map fun x => match x.common with
      | .text s | .reasoning s => s.utf8ByteSize
      | .toolCall _ n a => n.utf8ByteSize + (Json.obj a).compact.utf8ByteSize
      | _ => 0).sum
  | .refused .. => 0

/-- What is metered of a stream report for model `m` and request `req`: a side the report has is
charged as reported, a side it lacks is estimated (input from the request's text, cache reads and
writes 0; output from the bytes forwarded, reasoning 0); a stream that `failed` is no answer. -/
def ofReport (m : ModelCfg) (req : Json) (r : StreamReport) : Except UsageError (Metered × Bool × Estimated) :=
  if r.phase = .failed then .error .noAnswer else
  let i : InputTokens := r.usage.input.getD ⟨tokens m.bytesPerToken (textBytes req), 0, 0⟩
  let o : OutputTokens := r.usage.output.getD ⟨outputTokens m.bytesPerToken req r.forwarded, 0⟩
  .ok (⟨⟨i.input, i.cacheRead, i.cacheWrite, o.output, o.reasoning⟩, r.images, Ratio.zero, r.toolCalls⟩,
       false, ⟨r.usage.input.isNone, r.usage.output.isNone⟩)

/-- A body shaped as an OpenAI embeddings answer (`"object": "list"` and a `data` array), as
`Usage.embeddingsTokens` reads one: estimated on an embeddings model, it is priced by its tokens
alone, as when its usage is reported; on any other model by the formula of every other answer. -/
def embeddingsShape (b : Json) : Bool :=
  b.getStr "object" = some "list" && (b.getArr "data").isSome

/-- What is metered of an answer of module `mod` for model `m`. A report: `ofReport`. An answer
given whole: what `charge` meters of it when that is a valid usage; else a body has both sides
estimated (the output from the content bytes of the reply it decodes to, 0 when it decodes to none),
its images and server-side tool calls as `charge` counts them, an embeddings answer of an
embeddings model priced as one (`embeddingsShape`); a whole stream is metered as the report of a
session fed all of it and ended clean (`wholeEnd`); an HTTP error or no answer is no answer. -/
def meteredAnswer (q : AnswerQuery) (mod : Module) (m : ModelCfg) : Except UsageError (Metered × Bool × Estimated) :=
  match q.answer with
  | .stream r => ofReport m q.request r
  | .whole x =>
    match Billing.metered mod x with
    | .ok y => .ok (y, Billing.isEmbeddings mod x, ⟨false, false⟩)
    | .error _ =>
      match x with
      | .body b =>
        let f := match (wire mod).decode mod (stripEnvelope b) with
          | .ok r => contentBytes r
          | .error _ => 0
        .ok (⟨⟨tokens m.bytesPerToken (textBytes q.request), 0, 0, outputTokens m.bytesPerToken q.request f, 0⟩,
              Billing.images mod b, Ratio.zero, Billing.toolCalls mod b⟩,
             m.capabilities.embeddings && embeddingsShape b, ⟨true, true⟩)
      | .stream s => ofReport m q.request (report (wholeEnd mod s))
      | .failed _ | .transport _ => .error .noAnswer

/-- The `chargeAnswer` command: the config checked (in the basis), then the billing section, as
`charge` checks them; the record of what `meteredAnswer` meters. -/
def chargeAnswerObs (c : Config) (b : Billing) (q : AnswerQuery) : Obs :=
  let c := c.basis
  match c.check with
  | some e => .invalidConfig e
  | none =>
    match Billing.check c b with
    | some e => .invalidBilling e
    | none => Billing.recordOf c b q.user q.route q.deployment q.requestId q.time q.labels (meteredAnswer q)

end Answer

end Spec
