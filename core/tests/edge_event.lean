import Impl
import Impl.Edge.Stream
/-
Single events of a provider's stream as a client reads them (Impl/Edge/Event.lean).
-/
open Spec Spec.Edge Impl.Edge

def native : Call := { kind := .responses, route := "public", request := "q", id := "resp_q", guarded := true, native := true }

def ruled : Call := { native with policy := some {
  event := { strip := true }
  errors := [⟨[], 529, object [("error", object [("message", .str "later")])], [("type", .str "error"), ("message", .str "later")]⟩] } }

def textOf (ps : List Piece) : String := String.join (ps.map fun p => match p with | .text s => s | .seal _ _ _ => "SEAL")

def show_ (c : Call) (ev : String) : Shown := (event c Impl.readJson {} ev).2

def refused (c : Call) (ev : String) : Bool := match show_ c ev with | .refused => true | _ => false
def shownAs (c : Call) (ev : String) (p : String → Bool) : Bool := match show_ c ev with | .event ps _ => p (textOf ps) | _ => false
def failedAs (c : Call) (ev : String) (p : String → Bool) : Bool := match show_ c ev with | .failure ps => p (textOf ps) | _ => false

def said (type rest : String) : String := "event: " ++ type ++ "\ndata: {\"type\":\"" ++ type ++ "\"" ++ rest ++ "}\n\n"

-- An error without a rule: its own text, cleaned, and nothing that stood beside it.
#guard failedAs native "data: {\"error\":{\"message\":\"overloaded\",\"code\":503},\"provider\":\"VENDOR\",\"model\":\"far\",\"id\":\"x1\"}\n\n"
  fun t => t.contains "overloaded" && !t.contains "VENDOR" && !t.contains "far" && !t.contains "x1"
-- What names the error is cleaned as its text is: the type, the code and the parameter.
#guard failedAs { native with redact := redact ["sk-far-key"] ["VENDOR"] }
    "data: {\"error\":{\"message\":\"down\",\"type\":\"VENDOR_down\",\"code\":\"VENDOR.far\",\"param\":\"sk-far-key\"}}\n\n"
  fun t => t.contains "[provider].far" && t.contains "[provider]_down" && t.contains "\"param\":\"[redacted]\"" &&
    !t.contains "VENDOR" && !t.contains "sk-far-key"
-- A client that left tells nothing of the deployment, a provider that cut its answer does.
#guard (attempt native Impl.readJson 0 .gone).counts == none && (attempt native Impl.readJson 0 .reset).counts == some true
-- What a provider calls its refusal, for the log: its type and its code, never its message or what it quotes.
def namedBy (body : String) : String := (attempt { native with redact := redact ["sk-far-key"] ["VENDOR"] } Impl.readJson 400 (.status body)).named
#guard namedBy "{\"error\":{\"message\":\"the text of a person\",\"type\":\"invalid_request_error\",\"code\":\"invalid_parameter_error\"}}"
  == "invalid_request_error/invalid_parameter_error"
#guard namedBy "{\"error\":{\"message\":\"m\",\"type\":\"data_inspection_failed\",\"code\":\"data_inspection_failed\"}}" == "data_inspection_failed"
#guard namedBy "{\"error\":{\"message\":\"m\",\"type\":\"invalid_request_error\"}}" == "invalid_request_error"
#guard namedBy "{\"code\":\"InvalidParameter\",\"message\":\"m\"}" == "InvalidParameter"
#guard namedBy "{\"error\":{\"type\":\"bad\",\"code\":\"the text of a person\"}}" == "bad"
#guard namedBy "{\"error\":{\"type\":\"sk-far-key\",\"code\":\"VENDOR_down\"}}" == ""
#guard namedBy "no json" == "" && namedBy "" == ""
-- The refusal of a streamed call comes as an event of the stream; other lines may stand before its data.
#guard namedBy "data: {\"error\":{\"code\":\"invalid_parameter_error\",\"message\":\"m\",\"type\":\"invalid_request_error\"},\"id\":\"x\"}\n\n"
  == "invalid_request_error/invalid_parameter_error"
#guard namedBy "id:1\r\nevent:error\r\n:HTTP_STATUS/400\r\ndata:{\"code\":\"InvalidParameter\",\"message\":\"m\"}\r\n\r\n" == "InvalidParameter"
#guard namedBy "a line with data: {\"error\":{\"type\":\"bad\"}}" == "" && namedBy "data:" == "" && namedBy "data: no json\n\n" == ""
-- With a rule: the operator's text alone.
#guard failedAs ruled (said "response.failed" ",\"response\":{\"error\":{\"message\":\"VENDOR is down\",\"code\":\"x\"}}")
  fun t => t.contains "later" && !t.contains "VENDOR"
-- Another kind of value than the protocol's.
#guard shownAs native (said "response.output_text.delta" ",\"output_index\":1,\"delta\":\"hi\"") (·.contains "hi")
#guard refused native (said "response.output_text.delta" ",\"output_index\":1.5,\"delta\":\"hi\"")
#guard refused native (said "response.output_text.delta" ",\"sequence_number\":\"7\",\"delta\":\"hi\"")
#guard refused native "event: response.output_text.delta\ndata: {\"type\":[],\"delta\":\"hi\"}\n\n"
-- Another shape than the protocol's: what a provider writes in the place of an item, a part or a list of them is not read.
def narrow : Call := { native with policy := some { event := {
  strip := true, items := ⟨some ["type"], []⟩, parts := ⟨some ["text"], []⟩, usage := ⟨some ["input_tokens"], []⟩ } } }
def ended (response : String) : String := said "response.completed" (",\"response\":{" ++ response ++ "}")
#guard ["{\"content\":[P]}", "{\"type\":7,\"content\":[P]}", "{\"type\":\"new\",\"error\":\"VENDOR\",\"content\":[P]}",
    "{\"type\":\"reasoning\",\"error\":\"VENDOR\",\"summary\":[P]}"].all fun item =>
  let item := item.replace "P" "{\"text\":\"hi\",\"error\":{\"message\":\"VENDOR\"}}"
  [narrow, { narrow with native := false }].all fun c =>
    [ended ("\"output\":[" ++ item ++ "]"), said "response.output_item.done" (",\"item\":" ++ item)].all fun ev =>
      shownAs c ev fun t => t.contains "hi" && !t.contains "VENDOR"
#guard ["{\"error\":\"VENDOR\"}", "\"VENDOR\"", "[\"VENDOR\"]", "[[{\"error\":\"VENDOR\"}]]", "[{\"content\":{\"error\":\"VENDOR\"}}]",
    "[{\"content\":[\"VENDOR\"]}]", "[{\"type\":\"reasoning\",\"summary\":[[{\"error\":\"VENDOR\"}]]}]"].all fun output =>
  refused narrow (ended ("\"output\":" ++ output))
#guard ["\"item\":\"VENDOR\"", "\"part\":[{\"error\":\"VENDOR\"}]", "\"part\":\"VENDOR\"", "\"response\":\"VENDOR\""].all fun m =>
  refused narrow (said "response.x" ("," ++ m))
#guard refused { narrow with kind := .chat } "data: {\"choices\":[\"VENDOR\"]}\n\n"
-- A list of another protocol is not read, nor what an event repeats of the request in its own place.
#guard ["\"choices\":[{\"message\":\"VENDOR\"}]", "\"choices\":\"VENDOR\"", "\"data\":{\"error\":\"VENDOR\"}"].all fun m =>
  shownAs narrow (ended ("\"output\":[]," ++ m)) fun t => t.contains ":null" && !t.contains "VENDOR"
#guard ["\"tools\":[{\"error\":\"VENDOR\"}]", "\"tool_choice\":\"VENDOR\"", "\"choices\":[{\"message\":\"VENDOR\"}]", "\"data\":\"VENDOR\""].all fun m =>
  shownAs narrow (said "response.output_text.delta" (",\"delta\":\"hi\"," ++ m)) fun t => t.contains "hi" && !t.contains "VENDOR"
#guard shownAs narrow (ended "\"output\":[],\"usage\":\"VENDOR\"") (·.contains "\"usage\":null")
-- Beside the content: a word of the protocol, a number, a truth value or null; what repeats the request is the request's own.
#guard ["\"status\":\"VENDOR is down\"", "\"object\":{\"error\":\"VENDOR\"}", "\"incomplete_details\":{\"reason\":\"VENDOR is down\"}",
    "\"usage\":{\"input_tokens\":{\"error\":\"VENDOR is down\",\"VENDOR is down\":1}}", "\"tools\":[{\"error\":\"VENDOR\"}]", "\"tool_choice\":\"VENDOR\"",
    "\"text\":\"VENDOR\"", "\"created_at\":\"VENDOR is down\""].all fun m =>
  shownAs narrow (ended ("\"output\":[]," ++ m)) fun t => !t.contains "VENDOR"
#guard shownAs narrow (ended ("\"object\":\"response\",\"status\":\"incomplete\",\"incomplete_details\":{\"reason\":\"max_output_tokens\"}," ++
    "\"created_at\":7,\"store\":false,\"usage\":{\"input_tokens\":{\"cached_tokens\":3}}"))
  fun t => ["\"object\":\"response\"", "\"status\":\"incomplete\"", "\"reason\":\"max_output_tokens\"", "\"created_at\":7", "\"store\":false", "\"cached_tokens\":3"].all (t.contains ·)
#guard shownAs { narrow with echo := [("tools", .arr (.cons (.str "mine") .nil))] } (ended "\"output\":[],\"tools\":[],\"tool_choice\":1")
  fun t => t.contains "\"tools\":[\"mine\"]" && t.contains "\"tool_choice\":\"auto\""
#guard ["{\"error\":\"VENDOR\"}", "[\"VENDOR\"]", "7"].all fun x => refused narrow (said "response.output_text.delta" (",\"delta\":" ++ x)) &&
  refused narrow (said "response.output_item.done" (",\"item\":{\"type\":\"function_call\",\"arguments\":" ++ x ++ "}"))
#guard refused narrow "event: x y\ndata: {\"type\":\"x y\"}\n\n"
-- An id the policy leaves alone is the provider's text; another kind of value in its place is not shown.
#guard ["\"id\":X", "\"output\":[{\"type\":\"message\",\"id\":X}]", "\"output\":[{\"type\":\"reasoning\",\"id\":X}]"].all fun m =>
  [narrow, { narrow with native := false }].all fun c =>
    shownAs c (ended (m.replace "X" "{\"error\":\"VENDOR\"}")) (fun t => t.contains "\"id\":null" && !t.contains "VENDOR") &&
    shownAs c (ended (m.replace "X" "\"far_1\"")) (·.contains "\"id\":\"far_1\"")
#guard shownAs narrow (said "response.output_text.delta" ",\"item_id\":{\"error\":\"VENDOR\"},\"delta\":\"hi\"")
  fun t => t.contains "\"item_id\":null" && !t.contains "VENDOR"
#guard shownAs narrow (ended "\"output\":null,\"usage\":null") (·.contains "\"output\":null")
-- No JSON, an error without data, a value in two data lines that the core reads one by one.
#guard refused native "data: {\"type\":\n\n" && refused ruled "event: error\n\n" && refused ruled "event: error\ndata: [DONE]\n\n"
#guard refused native "data: {\"type\":\"response.output_text.delta\",\ndata: \"delta\":\"hi\"}\n\n"
-- The provider's comments and ids of events are not passed on by a view that writes events anew.
#guard shownAs ruled (": VENDOR\nid: VENDOR\n" ++ said "response.output_text.delta" ",\"delta\":\"hi\"")
  fun t => t.contains "hi" && !t.contains "VENDOR"
-- A byte that begins no character is one character for the client, as for any reader of UTF-8.
#guard Live.textOf ⟨#[104, 255, 105]⟩ == "h\ufffdi"
