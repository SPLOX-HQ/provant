import Impl
import Impl.Edge.Keep
/-
What is accepted of a conversation the gateway keeps, what is sent of it, and where to
(Impl/Edge/Keep.lean).
-/
open Spec Spec.Edge Impl.Edge

def said (j : String) : Json := (Impl.readJson j).getD .null
def all (j : String) : List Json := items (said j)
def text (xs : List Json) : String := canon (array xs)

/-! ## The request -/

def chat (r : String) : Asked := { kind := some .chat, kept := true, request := (members (said r)).getD [] }
def responses (r : String) : Asked := { chat r with kind := some .responses }

-- A turn is stored when the client asks for it, or goes on from one of the same API.
#guard (chat "{}").taken = some { kept := true }
#guard (chat r#"{"store":true}"#).taken = some { kept := true, head := "chatcmpl-pv-" }
#guard ({ chat "{}" with parents := ["chatcmpl-pv-1"] }).taken =
  some { kept := true, head := "chatcmpl-pv-", parent := "chatcmpl-pv-1" }
#guard (responses r#"{"previous_response_id":"resp_pv_1"}"#).taken =
  some { kept := true, head := "resp_pv_", parent := "resp_pv_1" }
#guard [r#"{"store":"true"}"#, r#"{"store":null}"#, r#"{"previous_response_id":""}"#, r#"{"previous_response_id":1}"#,
  r#"{"previous_response_id":"resp_1"}"#, r#"{"previous_response_id":"chatcmpl-pv-1"}"#,
  r#"{"previous_response_id":"resp_pv_1","store":false}"#].all fun r => (responses r).taken.isNone
#guard [chat r#"{"previous_response_id":"chatcmpl-pv-1"}"#, { chat "{}" with parents := ["resp_pv_1"] },
  { chat "{}" with parents := [""] }, { chat "{}" with parents := ["chatcmpl-pv-1", "chatcmpl-pv-1"] },
  { responses "{}" with parents := ["resp_pv_1"] }].all (·.taken.isNone)

-- Where no conversation is kept, one can be neither named nor asked for.
def unkept (r : String) : Asked := { chat r with kept := false }
#guard (unkept r#"{"store":true,"previous_response_id":"resp_1","messages":[{"provant":{}}]}"#).taken = some {}
#guard [unkept r#"{"previous_response_id":"resp_pv_1"}"#, { unkept "{}" with parents := ["x"] },
  { unkept "{}" with replays := ["start"] }, { chat "{}" with kind := none, parents := ["x"] }].all (·.taken.isNone)

-- A client brings no private state, in no part of a conversation and in no text.
#guard ["provant", "reasoning_details", "reasoning_content", "encrypted_content", "signature", "thinking", "seal",
  "reasoning"].all fun k => (chat ("{\"messages\":[{\"role\":\"assistant\",\"" ++ k ++ "\":null}]}")).taken.isNone
#guard ["reasoning", "thinking", "redacted_thinking", "artifact"].all fun t =>
  (responses ("{\"input\":[{\"type\":\"" ++ t ++ "\"}]}")).taken.isNone &&
  (chat ("{\"messages\":[{\"role\":\"user\",\"content\":[{\"type\":\"" ++ t ++ "\"}]}]}")).taken.isNone
#guard (chat r#"{"messages":[{"role":"tool","content":"{\"a\":\"provant:{\\\"parts\\\":1}\"}"}]}"#).taken.isNone
#guard (chat r#"{"tools":[{"x":[["say provant:native-v1:e30"]]}]}"#).taken.isNone
-- A tool's own names, a request's settings and the gateway's bare name are no private state.
#guard [r#"{"tools":[{"function":{"parameters":{"properties":{"signature":{"type":"thinking"}}}}}]}"#,
  r#"{"messages":[{"role":"assistant","tool_calls":[{"function":{"arguments":"{\"signature\":1}"}}]}]}"#,
  r#"{"model":"m","reasoning":{"effort":"high"}}"#,
  r#"{"messages":[{"role":"user","content":"provant: {} and provant:"}]}"#].all fun r => (chat r).taken.isSome

/-! ## A transcript with its reasoning -/

def turnId : String := "chatcmpl-pv-" ++ "".pushn '0' 48
def replayed (mode : Replay) (r : String) : Asked :=
  { chat r with replay := some mode, replays := [turnId], credentials := 1, clear := true }
def echo : String := r#"{"store":true,"messages":[{"role":"assistant","content":"a","reasoning":"t","reasoning_content":"t"}]}"#

#guard (replayed .aloud echo).taken =
  some { kept := true, head := "chatcmpl-pv-", parent := turnId, replay := some .aloud }
#guard ({ replayed .aloud echo with replays := ["start"] }).taken =
  some { kept := true, head := "chatcmpl-pv-", replay := some .aloud }
#guard (replayed .silent echo).taken.isNone
-- One text under two names, of an answer, and nothing else of its state.
#guard [r#"{"role":"assistant","reasoning":"t","reasoning_content":"u"}"#, r#"{"role":"assistant","reasoning":["t"]}"#,
  r#"{"role":"user","reasoning":"t"}"#, r#"{"role":"assistant","reasoning":"t","signature":"s"}"#].all fun m =>
    (replayed .aloud ("{\"store\":true,\"messages\":[" ++ m ++ "]}")).taken.isNone
-- Only as the operator allows, of one caller, to be stored, and of a clear body.
#guard let a := replayed .aloud echo
  [{ a with replay := none }, { a with replays := [turnId, turnId] }, { a with replays := ["x"] },
   { a with parents := [turnId] }, { a with credentials := 2 }, { a with users := 2 }, { a with clear := false },
   { a with kind := some .responses }, replayed .aloud "{\"messages\":[]}", replayed .aloud r#"{"store":false}"#,
   replayed .aloud r#"{"store":true,"user":""}"#, replayed .aloud r#"{"store":true,"user":"a\nb"}"#,
   replayed .aloud r#"{"store":true,"safety_identifier":1}"#].all (·.taken.isNone)

/-! ## The conversation -/

def request (messages : String) : Members := [("model", .str "m"), ("messages", said messages)]

def sentBy (q : Course) : Option (String × String) :=
  match q.resume with
  | .on messages input _ _ => some (text messages, text input)
  | _ => none

-- The instructions go first and are not stored as a message; the stored seal is sent as it is.
def sealed : String := r#"{"role":"assistant","content":"first","provant":{"parts":[{"seal":{"payload":"kept","prefix_hash":"hash"}}]}}"#
def answers : Course where
  kind := .responses
  parent := "p"
  turns := [said ("{\"input\":[{\"role\":\"user\",\"content\":\"hi\"}],\"answer\":" ++ sealed ++ ",\"source\":\"a\"}")]
  request := request r#"[{"role":"system","content":"new"},{"role":"user","content":"more"}]"#
  instructions := some (.str "new")
#guard sentBy answers = some
  (text (all ("[{\"role\":\"system\",\"content\":\"new\"},{\"role\":\"user\",\"content\":\"hi\"}," ++ sealed ++
    ",{\"role\":\"user\",\"content\":\"more\"}]")), text (all r#"[{"role":"user","content":"more"}]"#))
#guard match answers.resume with
  | .on _ _ (some c) _ => canon (object c) == r#"{"instructions":"new","model":"m"}"#
  | _ => false
#guard answers.resume.status true = "hit"
-- Without its stored turns, or with one that cannot be used, a conversation does not go on.
#guard [[], [said "{}"], [said r#"{"answer":{"role":"user"},"source":"a"}"#],
  [said r#"{"answer":{"role":"assistant"},"source":""}"#]].all fun ts => ({ answers with turns := ts }).resume.status true = "miss"
#guard ({ answers with request := request r#"[{"role":"system","content":"new"}]"# }).resume.status true = "mismatch"

-- A chat request sends what is new, or the whole transcript as its client had it.
def chats (messages : String) : Course := { answers with kind := .chat, instructions := none, request := request messages }
def visibly : String := r#"{"role":"user","content":"hi"},{"content":"first","role":"assistant"}"#
#guard [r#"[{"role":"user","content":"more"}]"#, "[" ++ visibly ++ r#",{"role":"user","content":"more"}]"#].all fun m =>
  sentBy (chats m) = some (text (all ("[{\"role\":\"user\",\"content\":\"hi\"}," ++ sealed ++
    ",{\"role\":\"user\",\"content\":\"more\"}]")), text (all r#"[{"role":"user","content":"more"}]"#))
#guard ["[" ++ visibly ++ "]", "[" ++ visibly ++ "," ++ sealed ++ "]", "[]",
  r#"[{"role":"assistant","content":"first"},{"role":"user","content":"more"}]"#,
  r#"[{"role":"user","content":"hi"},{"role":"assistant","content":"other"},{"role":"user","content":"more"}]"#].all fun m =>
    (chats m).resume.status true = "mismatch"

/-! ## A replay -/

def stored (answer block : String) : Json :=
  said ("{\"input\":[{\"role\":\"user\",\"content\":\"hi\"}],\"answer\":" ++ answer ++ ",\"source\":\"a\",\"block\":" ++ block ++ "}")
def replay (mode : Replay) (turns : List Json) (messages : String) : Course :=
  { kind := .chat, replay := some mode, parent := turnId, turns, request := request messages }

-- An answer that was all reasoning comes back with a null content and its text under either name.
def only : Json := stored r#"{"role":"assistant","content":"","reasoning_content":"only"}"# r#"{"parts":[{"type":"reasoning","text":"only"}]}"#
def thought (names : String) : Course := replay .aloud [only]
  ("[{\"role\":\"user\",\"content\":\"hi\"},{\"role\":\"assistant\",\"content\":null," ++ names ++ "},{\"role\":\"user\",\"content\":\"continue\"}]")
#guard [r#""reasoning":"only","reasoning_content":null"#, r#""reasoning":"only","reasoning_content":"""#,
  r#""reasoning":"only","reasoning_content":"only""#, r#""reasoning_content":"only""#].all fun names =>
    match (thought names).resume with
    | .on messages _ none t => t = { echo := some true } && text messages == text (all (r#"[{"role":"user","content":"hi"},
        {"role":"assistant","content":"","provant":{"parts":[{"type":"reasoning","text":"only"}]}},{"role":"user","content":"continue"}]"#))
    | _ => false
#guard [r#""reasoning":"other""#, r#""x":1"#].all fun names => (thought names).resume.status true = "mismatch"
-- Text of the state that the client did not read is told of; a row without its state is of no use.
#guard match (replay .aloud [stored r#"{"role":"assistant","content":"a"}"# r#"{"parts":[{"type":"reasoning","text":"more"}]}"#]
    r#"[{"role":"user","content":"hi"},{"role":"assistant","content":"a"},{"role":"user","content":"go"}]"#).resume with
  | .on _ _ _ t => t = { echo := some false }
  | _ => false
#guard (replay .silent [said r#"{"input":[],"answer":{"role":"assistant"},"source":"a"}"#] "[]").resume.status true = "miss"

-- Each open call has one result, in any order, before anything else; no answer comes from the client.
def called (results : String) : Course :=
  let calls := r#"{"role":"assistant","content":null,"tool_calls":[{"id":"c1"},{"id":"c2"}]}"#
  replay .silent [stored calls r#"{"parts":[]}"#] ("[{\"role\":\"user\",\"content\":\"hi\"}," ++ calls ++ results ++ "]")
def result (id : String) : String := ",{\"role\":\"tool\",\"tool_call_id\":\"" ++ id ++ "\",\"content\":\"ok\"}"
def user : String := r#",{"role":"user","content":"go"}"#
#guard [result "c1" ++ result "c2", result "c2" ++ result "c1" ++ user].all fun r => (called r).resume.status true = "hit"
#guard ["", user, result "c1", result "c1" ++ user, result "c1" ++ result "c1", result "c1" ++ user ++ result "c2",
  result "c1" ++ result "c2" ++ result "c2", result "c1" ++ result "c3", result "c1" ++ result "c2" ++ r#",{"role":"assistant","content":"x"}"#].all
    fun r => (called r).resume.status true = "mismatch"
#guard match (called (result "c1" ++ result "c2")).resume with | .on _ _ _ t => t = { owner := "a" } | _ => false

-- A new one has no turns before it.
#guard ({ replay .silent [] r#"[{"role":"user","content":"hi"}]"# with parent := "" }).resume.status false = "new"
#guard ({ replay .silent [] r#"[{"role":"user","content":"hi"},{"role":"assistant","content":"x"}]"# with parent := "" }).resume.status false = "invalid"
#guard ({ replay .silent [only] r#"[{"role":"user","content":"hi"}]"# with parent := "" }).resume.status false = "miss"

/-! ## The target -/

-- Open tool calls go back to who made them only.
#guard (({ owner := "a" } : Thread).bound .drop "acc" "a").isSome && (({ owner := "a" } : Thread).bound .drop "acc" "b").isNone
#guard (({} : Thread).bound .asText "acc" "b").any fun b => b.account == "acc" && !b.foreign
#guard (({} : Thread).bound .drop "" "a").isNone && (({} : Thread).bound .drop "acc" "").isNone
-- A target that shows the reasoning of others never gets a text its client did not read.
#guard [ForeignReasoning.asText, .asReasoning].all fun r => (({ echo := some false } : Thread).bound r "acc" "a").isNone &&
  (({ echo := some true } : Thread).bound r "acc" "a").any (·.foreign)
#guard (({ echo := some false } : Thread).bound .drop "acc" "a").any (!·.foreign)

def deployment : DeploymentCfg :=
  { model := "m", provider := "p", name := "n", issuer := "i", accountBound := false, rpm := none, tpm := none
    timeout := none, ttftTimeout := none, accountScope := some "operator", modelRule := some .any
    foreignReasoning := .asText, requestTail := true }
#guard (Bound.deployment ⟨"acc", false⟩ deployment) =
  { deployment with accountScope := some "acc", modelRule := some .exact, foreignReasoning := .drop }
#guard (Bound.deployment ⟨"acc", true⟩ deployment).foreignReasoning = .asText
