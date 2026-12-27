import Impl.Edge.Request
import Impl.Edge.Seals
/- Regression cases of the request rules. A result is compared by its text, the names in order. -/
namespace Impl.Edge.Tests
open Spec Spec.Edge Impl.Edge

private local instance : Coe String Json := ⟨.str⟩
private local instance : Coe Bool Json := ⟨.bool⟩

private def text (r : Option Members) : Option String := r.map fun ms => canon (object ms)

/-! ## Numbers -/

-- One with a big exponent goes on as it was written, any other is written out.
#guard (Impl.readJson "[1e9999,-2.5E-50,1e49]").map Impl.showJson ==
  some ("[1e9999,-2.5E-50,1" ++ "".pushn '0' 49 ++ "]")

/-! ## Native history -/

/-- The payloads of the seals below. -/
private def read : String → Option Json
  | "plain" => some (object [("encrypted_content", "provider-value")])
  | "completed" => some (object [("encrypted_content", "provider-value"), ("status", "completed")])
  | "hidden" => some (object [("encrypted_content", "original"), ("id", "rs_remote"), ("extra", "private"),
      ("status", "completed")])
  | "empty" => some (object [("encrypted_content", "")])
  | "array" => some (array [])
  | _ => none

private def send (aliases : Bool) (opened : List (Option String)) (items : List Json) : Option String :=
  text (nativePrepare aliases [("input", array items)] opened read)

private def item (content : String) (more : Members := []) : Json :=
  object (("type", "reasoning") :: ("summary", array []) :: ("id", "rs") :: ("encrypted_content", content) :: more)
private def sealed : String := "provant:native-v1:SEAL"
private def ok : Json := object [("role", "user"), ("content", "ok")]

-- The seal of an item is bound to what the client shows of it, but for the status.
#guard nativeSlots false [("input", array [item sealed [("status", "completed")], item "provider-value", ok])] =
  [⟨.native, r#"{"id":"rs","summary":[],"type":"reasoning"}"#, "SEAL"⟩]

-- What opens is sent as the provider wrote it, a bare item is not sent, the provider stores nothing.
#guard send false [some "plain"] [item sealed, item "provider-value", ok] = some
  r#"{"input":[{"encrypted_content":"provider-value","id":"rs","summary":[],"type":"reasoning"},{"content":"ok","role":"user"}],"store":false}"#

-- What does not open is left out, and refuses nothing. A payload without the content does not count.
#guard [none, some "empty", some "array", some "no JSON"].all fun p =>
  send false [p] [item sealed, ok] = some r#"{"input":[{"content":"ok","role":"user"}],"store":false}"#
#guard send false [] [item sealed] = some r#"{"input":[],"store":false}"#

-- A status the client leaves out comes back; another one than was sealed loses the item.
#guard send false [some "completed"] [item sealed] = some
  r#"{"input":[{"encrypted_content":"provider-value","id":"rs","status":"completed","summary":[],"type":"reasoning"}],"store":false}"#
#guard send false [some "completed"] [item sealed [("status", "incomplete")]] = some r#"{"input":[],"store":false}"#
#guard send false [some "plain"] [item sealed [("status", "completed")]] = some r#"{"input":[],"store":false}"#

-- The members and the id a hook kept from the client come back over those it was shown.
#guard send false [some "hidden"] [object [("type", "reasoning"), ("id", "rs_public"),
    ("encrypted_content", sealed)]] = some
  r#"{"input":[{"encrypted_content":"original","extra":"private","id":"rs_remote","status":"completed","type":"reasoning"}],"store":false}"#

-- An edited item asks for another binding, so that its seal does not open.
#guard ([[("id", "else")], [("summary", .null)], [("extra", "added")]] : List Members).all fun edit =>
  (nativeSlots false [("input", array [item sealed edit])]).map (·.aad) ≠
    [r#"{"id":"rs","summary":[],"type":"reasoning"}"#]

-- A sealed text of two lines is none.
#guard ["SE\nAL", "SEAL\r", "SEAL\r\n"].all fun t =>
  nativeSlots false [("input", array [item ("provant:native-v1:" ++ t)])] = []

-- A provider's state in another place refuses the request.
#guard [object [("type", "item_reference")], object [("type", "message"), ("content", array [item "x"])],
    object [("type", "message"), ("content", sealed)], object [("type", "message"), ("encrypted_content", sealed)],
    object [("seal", "x")], object [("role", "user"), ("content", "see provant:{\"parts\":[]}")]].all fun x =>
  send false [some "plain"] [x] = none

-- The schema of a tool may use those names; an id of the client's own items is not sent.
#guard send false [] [object [("type", "function_call"), ("id", "fc_1"), ("call_id", "match"),
    ("parameters", object [("signature", "x")])]] = some
  r#"{"input":[{"call_id":"match","parameters":{"signature":"x"},"type":"function_call"}],"store":false}"#

-- The request asks for no state, and names none.
#guard ([("store", true), ("store", .null), ("previous_response_id", "resp_1"), ("conversation", "conv"),
    ("metadata", object [("seal", "x")])] : Members).all fun m => nativePrepare false [("input", "hi"), m] [] read = none
#guard text (nativePrepare false [("store", false), ("previous_response_id", .null), ("input", "hi")] [] read) =
  some r#"{"input":"hi","previous_response_id":null,"store":false}"#
#guard ([[], [("input", .null)], [("input", "provant:{")]] : List Members).all fun r =>
  nativePrepare false r [] read = none

/-! ### Approvals -/

private def ask (id : String) : Json :=
  object [("type", "mcp_approval_request"), ("id", id), ("name", "f"), ("server_label", "tools")]
private def reply (id : String) : Json :=
  object [("type", "mcp_approval_response"), ("approval_request_id", id), ("approve", false)]

-- Both references open to the provider's name, and nothing else of the items changes.
#guard nativeSlots true [("input", array [ask "apv_pv1_A", reply "apv_pv1_A"])] =
  [⟨.native, "apv_pv1_", "A"⟩, ⟨.native, "apv_pv1_", "A"⟩]
#guard send true [some "approval_private", some "approval_private"] [ask "apv_pv1_A", reply "apv_pv1_A"] = some
  r#"{"input":[{"id":"approval_private","name":"f","server_label":"tools","type":"mcp_approval_request"},{"approval_request_id":"approval_private","approve":false,"type":"mcp_approval_response"}],"store":false}"#

-- No other approval passes: a provider's name, a broken or foreign reference, none.
#guard ["approval_private", "apv_pv1_Ax", "provant:native-v1:other", ""].all fun id =>
  send true [none] [reply id] = none
#guard send true [] [object [("type", "mcp_approval_response"), ("approve", true)]] = none
#guard send true [some ""] [reply "apv_pv1_A"] = none
#guard send true [some (String.ofList (List.replicate 1025 'a'))] [reply "apv_pv1_A"] = none
#guard nativeSlots true [("input", array [reply ("apv_pv1_" ++ String.ofList (List.replicate 1537 'A'))])] = []

-- A call names its approval, if it had one, and loses its own id.
#guard send true [some "approval_private"] [object [("type", "mcp_call"), ("id", "mc_backend"),
    ("approval_request_id", "apv_pv1_A")], object [("type", "mcp_call"), ("id", "mc_backend")]] = some
  r#"{"input":[{"approval_request_id":"approval_private","type":"mcp_call"},{"type":"mcp_call"}],"store":false}"#

-- Where clients are shown the provider's names, those pass; a reference still has to open.
#guard send false [] [reply "approval_private"] = some
  r#"{"input":[{"approval_request_id":"approval_private","approve":false,"type":"mcp_approval_response"}],"store":false}"#
#guard send false [none] [reply "apv_pv1_A"] = none

/-! ## Continuation state -/

private def routed (route : Json) : Members :=
  [("messages", array [ok, object [("role", "assistant"), ("provant", object [("parts", array []), ("route", route)])]])]
private def blocked (content : String) : Members := [("input", array [item content])]

-- The sealed route opens, and the rest of its block is as it was.
#guard routeSlots (routed "pv-route-v1:R") = some [⟨.route, "route", "R"⟩]
#guard text (routeOpen (routed "pv-route-v1:R") [some "a/one"]) = some
  r#"{"messages":[{"content":"ok","role":"user"},{"provant":{"parts":[],"route":"a/one"},"role":"assistant"}]}"#

-- One that does not open refuses the request, and so does one in the clear.
#guard routeOpen (routed "pv-route-v1:Rx") [none] = none ∧ routeOpen (routed "pv-route-v1:Rx") [] = none
#guard ["a/one", "", "provant:pv-route-v1:R", " pv-route-v1:R"].all fun r =>
  routeSlots (routed r) = none ∧ routeOpen (routed r) [some "a/one"] = none
#guard routeSlots (routed .null) = some [] ∧ (routeOpen (routed .null) []).isSome

-- The block of a reasoning item likewise. What a provider sealed itself is not the gateway's to open.
#guard routeSlots (blocked "provant:pv-route-v1:B") = some [⟨.route, "item", "B"⟩]
#guard ((routeOpen (blocked "provant:pv-route-v1:B") [some "provant:{}"]).bind (get "input")).map canon = some
  r#"[{"encrypted_content":"provant:{}","id":"rs","summary":[],"type":"reasoning"}]"#
#guard routeSlots (blocked "provant:{}") = none ∧ routeOpen (blocked "provant:{}") [] = none
#guard ["provider-value", "provant:native-v1:SEAL", "pv-route-v1:B"].all fun c =>
  routeSlots (blocked c) = some [] ∧ text (routeOpen (blocked c) []) = text (some (blocked c))

-- The seals of messages come before those of the input; no other text is looked at.
#guard (routeSlots (blocked "provant:pv-route-v1:B" ++ routed "pv-route-v1:R")).map (·.map (·.text)) = some ["R", "B"]
#guard routeSlots [("messages", array [object [("role", "user"), ("content", "provant:{")]])] = some []

/-! ## Names -/

#guard ["user", "safety_identifier", "provider", "payer", "pricing_version", "account", "User", "MODEL",
    "price_boo\u212as", "prov\u0130der"].all fun k => reservedField [("model", "cheap"), (k, "forged")]
#guard ["model", "messages", "users", "metadata"].all fun k => !reservedField [(k, "x")]
#guard singleCandidate [("n", .num 1 0), ("messages", array [])] ∧ singleCandidate []
#guard ([("n", .num 2 0), ("N", .num 2 0), ("best_of", "1"), ("candidate_count", .null)] : Members).all fun m =>
  !singleCandidate [m]

/-! ## The operator's edits -/

private def who := identityOf "member" "org" [("chat", "trusted"), ("none", "")] true
#guard who .user = some "member" ∧ who .account = some "org" ∧ who (.attribute "chat") = some "trusted"
#guard who (.attribute "none") = none ∧ who (.attribute "other") = none
#guard identityOf "member" "org" [] false .user = none ∧ identityOf "" "org" [] true .user = none

private def policy : List Edit :=
  [⟨"metadata", .remove⟩, ⟨"seed", .add (.num 2 0)⟩, ⟨"top_p", .add (.num 9 1)⟩,
   ⟨"temperature", .set (.num 25 2)⟩, ⟨"prompt_cache_key", .identity (.attribute "chat") (some .account)⟩,
   ⟨"safety_identifier", .identity .user none⟩]
private def body : Members :=
  [("model", "deployed"), ("Prompt_Cache_Key", "forged"), ("metadata", object [("chat", "forged")]),
   ("seed", .num 9007199254740993 0), ("provider", object [("only", array ["fixed"])])]

-- The caller's identity stands under every spelling of its name; what is only added keeps the client's.
#guard text (applyEdits false who policy body) = some
  r#"{"model":"deployed","prompt_cache_key":"trusted","provider":{"only":["fixed"]},"safety_identifier":"member","seed":9007199254740993,"temperature":0.25,"top_p":0.9}"#
#guard ((applyEdits false (identityOf "member" "org" [] true) policy body).bind (get "prompt_cache_key")) = some "org"
#guard applyEdits false (identityOf "member" "org" [] false) policy body = none
#guard ["\u017fafety_identifier", "SAFETY_IDENTIFIER"].all fun k =>
  text (applyEdits false who [⟨"safety_identifier", .identity .user none⟩] [(k, "forged")]) =
    some r#"{"safety_identifier":"member"}"#

private def slots : List Edit :=
  [⟨"temperature", .set (.num 4 1)⟩, ⟨"parallel_tool_calls", .set false⟩, ⟨"reasoning_effort", .set "high"⟩,
   ⟨"verbosity", .set "low"⟩, ⟨"seed", .set (.num 3 0)⟩]

-- Two options stand in objects of the Responses form, and three it does not have.
#guard text (applyEdits true who slots [("input", "x"), ("reasoning", object [("summary", "auto"), ("Effort", "x")]),
    ("text", object [("format", object [("type", "json_object")])])]) = some
  r#"{"input":"x","parallel_tool_calls":false,"reasoning":{"effort":"high","summary":"auto"},"temperature":0.4,"text":{"format":{"type":"json_object"},"verbosity":"low"}}"#
#guard text (applyEdits false who slots [("model", "x")]) = some
  r#"{"model":"x","parallel_tool_calls":false,"reasoning_effort":"high","seed":3,"temperature":0.4,"verbosity":"low"}"#
#guard text (applyEdits true who [⟨"verbosity", .remove⟩] [("text", .null)]) = some r#"{"text":null}"#
#guard applyEdits true who [⟨"verbosity", .remove⟩] [("text", "x")] = none
#guard ["model", "input", "store", "max_tokens", "Temperature"].all fun k =>
  applyEdits false who [⟨k, .set "x"⟩] body = none

/-! ## The client's own body -/

#guard text (some (passBody "deployed" [("model", "cheap"), ("provider", object []), ("stream", false),
    ("input", "x")])) = some r#"{"input":"x","model":"deployed"}"#
#guard text (some (passBody "deployed" [("stream", true)])) = some r#"{"model":"deployed","stream":true}"#

/-! ## The seals of a block's parts -/

private def madeBy (mark : Json) : Members :=
  [("messages", array [object [("role", "user"), ("content", "x")], object [("role", "assistant"),
    ("provant", object [("route", "pv-route-v1:R"), ("parts", array [object [("type", "text"), ("length", .num 2 0)],
      object [("type", "reasoning"), ("text", "t"), ("seal", mark)]])])]])]

private def maker : Json := object [("issuer", "maker")]

#guard (stateSlots (madeBy "pv-route-v1:S")).map (·.map fun s => (s.aad, s.text)) = some [("route", "R"), ("seal", "S")]
#guard (stateSlots (madeBy .null)).map (·.map (·.aad)) = some ["route"]
#guard [maker, "S", .bool true].all fun s => stateSlots (madeBy s) = none
#guard ((stateOpen (madeBy "pv-route-v1:S") [some "r", some "{\"issuer\":\"maker\"}"] Impl.readJson).map fun r =>
  (Impl.Json.run "" [.val (object r)]).contains "\"seal\":{\"issuer\":\"maker\"}") = some true
#guard [[], [some "r"], [some "r", none], [none, some "{}"], [some "r", some "{"]].all fun os =>
  stateOpen (madeBy "pv-route-v1:S") os Impl.readJson = none

end Impl.Edge.Tests
