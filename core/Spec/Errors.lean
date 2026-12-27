import Spec.Seal
/-
The neutral error model: what each class means to a client (its standard HTTP status, whether it is
retryable, its name and neutral text), how a provider's error is read (its type, code and message
verbatim, and when to retry), and how the gateway's own errors are worded.
-/
namespace Spec
open Json

/-! ## Names -/

def AnthropicHost.name : AnthropicHost → String
  | .anthropic => "anthropic" | .vertex => "vertex" | .bedrockInvoke => "bedrock_invoke"
  | .bedrockMantle => "bedrock_mantle" | .foundry => "foundry" | .deepseek => "deepseek"
  | .kimi => "kimi" | .doubao => "doubao" | .zai => "zai" | .minimax => "minimax"
  | .perplexity => "perplexity"

def GeminiHost.name : GeminiHost → String
  | .aiStudio => "ai_studio" | .vertex => "vertex"

def ResponsesHost.name : ResponsesHost → String
  | .openai => "openai" | .azure => "azure" | .xai => "xai"

def ReasoningCarrier.name : ReasoningCarrier → String
  | .reasoningContent => "reasoning_content" | .reasoning => "reasoning"
  | .reasoningDetails => "reasoning_details" | .think => "think"
  | .encryptedOnMessage => "encrypted_content" | .none => "none"

def PassBack.name : PassBack → String
  | .always => "always" | .inToolLoops => "in_tool_loops" | .never => "never"

/-- A module's name, with its envelope or dialect: how a gateway error names its target. -/
def Module.name : Module → String
  | .anthropic h => "anthropic/" ++ h.name
  | .gemini h => "gemini/" ++ h.name
  | .geminiInteractions => "gemini_interactions"
  | .responses h => "responses/" ++ h.name
  | .bedrockConverse => "bedrock_converse"
  | .chat c b => "chat/" ++ c.name ++ "/" ++ b.name
  | .cohere => "cohere"
  | .mistral => "mistral"
  | .ollama => "ollama"

/-! ## The classes -/

/-- The standard HTTP status of a class. -/
def ErrorClass.status : ErrorClass → Nat
  | .invalidRequest => 400 | .authentication => 401 | .permission => 403 | .notFound => 404
  | .requestTooLarge => 413 | .contextLengthExceeded => 400 | .unsupportedFeature => 400
  | .rateLimited => 429 | .quotaExceeded => 429 | .overloaded => 503 | .serverError => 500
  | .timeout => 504 | .refused => 400 | .streamInterrupted => 502

/-- Retryable exactly for rate_limited, overloaded, server_error, timeout, stream_interrupted. -/
def ErrorClass.retryable : ErrorClass → Bool
  | .rateLimited | .overloaded | .serverError | .timeout | .streamInterrupted => true
  | _ => false

/-- The class as the client reads it, in `error.type`. -/
def ErrorClass.name : ErrorClass → String
  | .invalidRequest => "invalid_request" | .authentication => "authentication"
  | .permission => "permission" | .notFound => "not_found"
  | .requestTooLarge => "request_too_large" | .contextLengthExceeded => "context_length_exceeded"
  | .unsupportedFeature => "unsupported_feature" | .rateLimited => "rate_limited"
  | .quotaExceeded => "quota_exceeded" | .overloaded => "overloaded"
  | .serverError => "server_error" | .timeout => "timeout" | .refused => "refused"
  | .streamInterrupted => "stream_interrupted"

/-- The neutral text of a class: the message shown instead of the provider's when it is hidden. -/
def ErrorClass.text : ErrorClass → String
  | .invalidRequest => "The request is invalid."
  | .authentication => "Authentication failed."
  | .permission => "Permission denied."
  | .notFound => "Not found."
  | .requestTooLarge => "The request is too large."
  | .contextLengthExceeded => "The conversation exceeds the model's context window."
  | .unsupportedFeature => "The model cannot express a feature of the request."
  | .rateLimited => "Rate limit reached."
  | .quotaExceeded => "Quota or credits exhausted."
  | .overloaded => "The model is overloaded."
  | .serverError => "The model's provider failed."
  | .timeout => "The model's provider timed out."
  | .refused => "The model refused the request."
  | .streamInterrupted => "The stream ended before it was complete."

/-- The statuses with a standard meaning, kept as the provider sent them. -/
def standardStatuses : List Nat := [400, 401, 403, 404, 408, 413, 422, 429, 500, 502, 503, 504, 529]

/-- The class of a status, when the provider's type and code name none. -/
def classOfStatus (n : Nat) : ErrorClass :=
  if n = 401 then .authentication else if n = 402 then .quotaExceeded
  else if n = 403 then .permission else if n = 404 then .notFound
  else if n = 408 ∨ n = 504 then .timeout else if n = 413 then .requestTooLarge
  else if n = 429 then .rateLimited else if n = 503 ∨ n = 529 then .overloaded
  else if 400 ≤ n ∧ n < 500 then .invalidRequest else .serverError

/-! ## Reading a provider error -/

def lower (s : String) : String := strOf (s.toList.map Char.toLower)

/-- A response header, its name compared without case. -/
def header (hs : List (String × String)) (name : String) : Option String :=
  (hs.find? fun h => lower h.1 == lower name).map (·.2)

/-- Error fields belong to the nested `error` object when present, else to the body itself. -/
def errorSource (body : Json) : Json :=
  match body.field? "error" with
  | some (.obj m) => .obj m
  | _ => body

/-- Inside a successful HTTP response, some providers (e.g. OpenRouter) put the HTTP status
in a numeric `code`. Accept only exact integers with a known meaning, including 402 (quota,
shown as 429). Zero means no status; a provider's private numbers are not HTTP statuses. -/
def inBandStatus (body : Json) : Nat :=
  match (errorSource body).getNat "code" with
  | some n => if n == 402 || standardStatuses.contains n then n else 0
  | none => 0

/-- The provider's own error, verbatim: its type (Anthropic/OpenAI `error.type`, Google
`error.status`, AWS `x-amzn-ErrorType` up to its `:` or `__type`), its code (`error.code` or `code`
when a string), its message (`error.message`, `message`, `Message`, Ollama's `error` string, else
the body's text). -/
def detailOf (e : NativeError) : ProviderDetail :=
  let src := errorSource e.body
  let amzn := (header e.headers "x-amzn-ErrorType").map fun t => strOf (t.toList.takeWhile (· ≠ ':'))
  { status := e.status,
    type := (src.getStr "type").or ((src.getStr "status").or (amzn.or (e.body.getStr "__type"))),
    code := src.getStr "code",
    message := ((src.getStr "message").or ((src.getStr "Message").or (e.body.getStr "error"))).getD
      (match e.body with | .str s => s | b => b.compact) }

/-- The class of a native error under a module's table of documented error types and codes: its
code if the table names it, else its type, else its status. Exactly one class, always. -/
def classifyWith (table : List (String × ErrorClass)) (e : NativeError) : ErrorClass :=
  let d := detailOf e
  match (d.code.bind fun k => table.lookup k).or (d.type.bind fun t => table.lookup t) with
  | some c => c
  | none => classOfStatus e.status

/-- Anthropic's error types (https://platform.claude.com/docs/en/api/errors.md). -/
def anthropicTable : List (String × ErrorClass) :=
  [("invalid_request_error", .invalidRequest), ("authentication_error", .authentication),
   ("billing_error", .quotaExceeded), ("permission_error", .permission),
   ("not_found_error", .notFound), ("request_too_large", .requestTooLarge),
   ("rate_limit_error", .rateLimited), ("api_error", .serverError),
   ("timeout_error", .timeout), ("overloaded_error", .overloaded)]

/-- google.rpc status names (https://aistudio.google.com/docs/api-errors.md). -/
def googleTable : List (String × ErrorClass) :=
  [("INVALID_ARGUMENT", .invalidRequest), ("FAILED_PRECONDITION", .invalidRequest),
   ("UNAUTHENTICATED", .authentication), ("PERMISSION_DENIED", .permission),
   ("NOT_FOUND", .notFound), ("RESOURCE_EXHAUSTED", .rateLimited), ("INTERNAL", .serverError),
   ("UNAVAILABLE", .overloaded), ("DEADLINE_EXCEEDED", .timeout)]

/-- AWS exception names, as response type and as in-stream exception (Converse, ConverseStream:
https://docs.aws.amazon.com/bedrock/latest/APIReference/API_runtime_ConverseStream.html). -/
def awsTable : List (String × ErrorClass) :=
  [("ValidationException", .invalidRequest), ("validationException", .invalidRequest),
   ("AccessDeniedException", .permission), ("UnrecognizedClientException", .authentication),
   ("ResourceNotFoundException", .notFound), ("ThrottlingException", .rateLimited),
   ("throttlingException", .rateLimited), ("ServiceQuotaExceededException", .quotaExceeded),
   ("ModelTimeoutException", .timeout), ("ServiceUnavailableException", .overloaded),
   ("serviceUnavailableException", .overloaded), ("ModelNotReadyException", .overloaded),
   ("InternalServerException", .serverError), ("internalServerException", .serverError),
   ("ModelStreamErrorException", .serverError), ("modelStreamErrorException", .serverError),
   ("ModelErrorException", .serverError)]

/-- OpenAI-shaped error types and codes (https://developers.openai.com/api/docs/guides/error-codes.md),
also used by the chat-completions dialects, Mistral and Cohere. -/
def openaiTable : List (String × ErrorClass) :=
  [("invalid_request_error", .invalidRequest), ("context_length_exceeded", .contextLengthExceeded),
   ("invalid_api_key", .authentication), ("authentication_error", .authentication),
   ("permission_error", .permission), ("model_not_found", .notFound),
   ("insufficient_quota", .quotaExceeded), ("rate_limit_exceeded", .rateLimited),
   ("server_error", .serverError), ("content_filter", .refused)]

/-! ## When to retry -/

def digitsOnly (s : List Char) : Bool := !s.isEmpty && s.all Read.isDigit

/-- A duration unit and its length in nanoseconds; the longer names first. -/
def durationUnit : List Char → Option (Nat × List Char)
  | 'm' :: 's' :: r => some (1000000, r)
  | 'u' :: 's' :: r => some (1000, r)
  | 'µ' :: 's' :: r => some (1000, r)
  | 'n' :: 's' :: r => some (1, r)
  | 'h' :: r => some (3600000000000, r)
  | 'm' :: r => some (60000000000, r)
  | 's' :: r => some (1000000000, r)
  | _ => none

/-- A duration as Go and protobuf write it (`1.5s`, `6m0s`, `20ms`): terms of a decimal number and
a unit, in nanoseconds, each term rounded up. `fuel` bounds the terms. -/
def durationNs : (fuel : Nat) → List Char → Option Nat
  | _, [] => some 0
  | 0, _ => none
  | n + 1, cs => do
    let (int, r) := cs.span Read.isDigit
    let (frac, r) ← Read.fraction r
    if int = [] then none else
    let (u, r) ← durationUnit r
    let num := Read.digitsVal (int ++ frac) * u
    let den := 10 ^ frac.length
    let rest ← durationNs n r
    pure ((num + den - 1) / den + rest)

/-- Whole seconds, rounded up: never retry too early. -/
def durationSeconds (s : String) : Option Nat :=
  (durationNs s.length s.toList).map fun ns => (ns + 999999999) / 1000000000

/-- Google's google.rpc.RetryInfo `retryDelay` in `error.details`. -/
def retryInfo (body : Json) : Option Nat :=
  ((body.path ["error", "details"]).bind items?).bind fun ds =>
    ds.findSome? fun d => (d.getStr "retryDelay").bind durationSeconds

/-- When to retry: the `Retry-After` header (seconds, or an HTTP-date kept verbatim); else Gemini's
RetryInfo; else the later of OpenAI's `x-ratelimit-reset-requests` / `-tokens`. -/
def retryAfterOf (e : NativeError) : Option RetryAfter :=
  match header e.headers "retry-after" with
  | some v => if digitsOnly v.toList then some (.seconds (Read.digitsVal v.toList)) else some (.date v)
  | none =>
    match retryInfo e.body with
    | some n => some (.seconds n)
    | none =>
      match ((header e.headers "x-ratelimit-reset-requests").bind durationSeconds),
            ((header e.headers "x-ratelimit-reset-tokens").bind durationSeconds) with
      | some a, some b => some (.seconds (max a b))
      | some a, none => some (.seconds a)
      | none, some b => some (.seconds b)
      | none, none => none

/-! ## The errors shown -/

/-- A provider's error of class `cls`: its standard status kept, any other status replaced by the
class's; its type, code and message verbatim, and when to retry. With `hideProvider` the message is
the class's text and the provider's type, code and message are left out; class, status and
retryAfter are kept. -/
def providerError (p : Profile) (cls : ErrorClass) (e : NativeError) : NeutralError :=
  let status := if standardStatuses.contains e.status then e.status else cls.status
  let d := detailOf e
  { cls, status, message := if p.hideProvider then cls.text else d.message,
    origin := .provider (if p.hideProvider then ⟨status, none, none, cls.text⟩ else d),
    retryable := cls.retryable, retryAfter := retryAfterOf e, param := none, size := none }

/-- An error the gateway makes: the rule that rejected, the offending field path, and the target
(unless the provider is hidden). -/
def gatewayError (p : Profile) (cls : ErrorClass) (status : Nat) (rule : String)
    (param : Option String) (size : Option SizeOver) : NeutralError :=
  { cls, status,
    message := rule ++ (match param with | some x => " at " ++ x | none => "")
      ++ (if p.hideProvider then "" else " (target " ++ p.module.name ++ ")"),
    origin := .gateway rule, retryable := cls.retryable, retryAfter := none, param, size }

/-- A native response that is not of the documented shape: the provider's fault, server_error 502. -/
def malformed (p : Profile) (rule : String) : NeutralError :=
  gatewayError p .serverError 502 ("malformed response: " ++ rule) none none

/-- A stream that ended without its end marker. -/
def interrupted (p : Profile) : NeutralError :=
  gatewayError p .streamInterrupted 502 "stream ended without its end marker" none none

/-- No HTTP answer came: timeout 504, or server_error 502; both retryable. -/
def transportError (p : Profile) : TransportFailure → NeutralError
  | .timeout => gatewayError p .timeout 504 "upstream timeout" none none
  | .connectionFailed => gatewayError p .serverError 502 "upstream connection failed" none none

end Spec
