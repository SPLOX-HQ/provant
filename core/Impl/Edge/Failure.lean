import Impl.Edge.Scrub
/-
Impl.Edge.Failure: a provider's failure as the router, the deployment's health and the client know
it. An error the operator has a rule for is answered by the rule's own text alone.
-/
namespace Impl.Edge
open Spec Spec.Edge

/-! ## The operator's error rules -/

def errorStatus (n : Nat) : Bool := decide (400 ≤ n ∧ n ≤ 599)

/-- The status a failure is matched by: the first of the two that is an error's, else 502. -/
def failureStatus (actual classified : Nat) : Nat :=
  if errorStatus actual then actual else if errorStatus classified then classified else 502

/-- A numeric code read as an error status; 0 when it is none. -/
def codeStatus (x : Option Json) : Nat :=
  match x.bind Json.nat? with
  | some n => if errorStatus n then n else 0
  | none => 0

def _root_.Spec.Edge.Rule.takes (r : Rule) (status : Nat) : Bool := r.statuses.isEmpty || r.statuses.contains status

/-- The rule for a provider's failure of `status`: the first that takes it. -/
def rule (p : Option Policy) (status : Nat) : Option Rule :=
  p.bind fun p => p.errors.find? (·.takes status)

/-- A rule's answer as the last event of a stream. -/
def ruleEvent (kind : Kind) (seq : Nat) (r : Rule) : String :=
  match kind with
  | .responses =>
    (Impl.Json.run "event: error\ndata: " [.val (object (r.event ++ [("sequence_number", .nat seq)]))]) ++ "\n\n"
  | .chat => (Impl.Json.run "data: " [.val r.body]) ++ "\n\n"

/-- The gateway's own error as the last event of a stream. -/
def errorEvent (kind : Kind) (origin code message : String) : String :=
  let own : String × Json := ("provant", object [("origin", .str origin)])
  match kind with
  | .responses =>
    (Impl.Json.run "event: error\ndata: " [.val (object [("type", .str "error"), ("code", .str code),
      ("message", .str message), ("param", .null), own])]) ++ "\n\n"
  | .chat =>
    (Impl.Json.run "data: " [.val (object [("error", object [("message", .str message),
      ("type", .str "server_error"), ("param", .null), ("code", .str code), own])])]) ++ "\n\n"

/-- The last event of a stream whose provider let it down after content: the rule for 502, else the
gateway's own. -/
def stopEvent (c : Call) (seq : Nat) (origin code message : String) : String :=
  match rule c.policy 502 with
  | some r => ruleEvent c.kind seq r
  | none => errorEvent c.kind origin code message

/-! ## An error inside an answer of status 200 -/

def isSet (k : String) (ms : Members) : Bool :=
  match get k ms with
  | none | some .null => false
  | _ => true

def within (k : String) (ms : Members) : Option Members := (get k ms).bind members

/-- The status of the provider's error an event of a stream carries; none: it is no error. `name` is
the event's own name. -/
def eventError (name : String) (ms : Members) : Option Nat :=
  let nested := (within "response" ms).getD []
  let type := getStr "type" ms
  if ["error", "response.failed"].contains name || ["error", "response.failed"].contains type
      || getStr "status" nested = "failed" || isSet "error" ms || isSet "error" nested then
    let found := (within "error" ms).or (within "error" nested)
    let e := found.getD (if type = "error" then ms else [])
    let code := codeStatus (get "code" e)
    some (failureStatus (if code = 0 then codeStatus (((within "provant" e).getD []) |> get "status") else code) 0)
  else none

/-- The error of a whole answer that is passed through; none: it is no error. -/
def answerError (ms : Members) : Option Json :=
  match get "error" ms with
  | some (.obj .nil) => if getStr "status" ms = "failed" then some (.obj .nil) else none
  | some .null | none => if getStr "status" ms = "failed" then some (.obj .nil) else none
  | some e => some e

/-! ## The attempt -/

/-- What is told of an attempt that failed. `answered`: the status of the provider's answer, 0 when
there was none. -/
def told (c : Call) (read : String → Option Json) (answered : Nat) (f : Fault) : Failure :=
  let made := fun (cls message code : String) (seen matched : Nat) =>
    ({ cls, message := if c.quiet then genericMessage 502 else message, code, seen, status := matched,
       counts := some (code != "upstream_empty" && healthFailure seen cls) } : Failure)
  let broken := fun (code : String) (seen : Nat) =>
    made "server_error" (failMessage code) code seen (failureStatus answered seen)
  let said := fun (status : Nat) (m : String) => if m = "" then genericMessage status else m
  match f with
  | .unauthorized => made "authentication" "The gateway could not authenticate to the provider." "" answered (failureStatus answered 0)
  | .unreachable => broken "upstream_unreachable" 0
  | .timeout => made "timeout" "The provider did not answer in time." "" answered (failureStatus answered 0)
  | .reset => broken "upstream_reset" answered
  | .tooLarge => broken "upstream_body_too_large" answered
  | .gone => { broken "client_gone" answered with counts := none }
  | .status body =>
    let message := if 300 ≤ answered ∧ answered < 400 then
        "upstream answered " ++ toString answered ++ " (a redirect, not followed)"
      else said answered (providerMessage c.redact (errorJson read body))
    made (classify answered body) message "" answered (failureStatus answered 0)
  | .malformed => broken "upstream_malformed" 502
  | .core e =>
    let code := coreFailure e
    if code ≠ "" then made (if getStr "type" e = "" then "server_error" else getStr "type" e) (failMessage code) code 200 502
    else
      let (seen, cls) := inBandFailure e
      made cls (scrubMessage c.redact seen (getStr "message" e)) "" seen (failureStatus seen 0)
  | .inside e =>
    made "server_error" (said 502 (providerMessage c.redact (some (object [("error", e)])))) "" 502
      (failureStatus (codeStatus (((members e).getD []) |> get "code")) 0)

/-- What the provider called its error, for the gateway's log; "" when the error is not the provider's. -/
def errorName (c : Call) (read : String → Option Json) : Fault → String
  | .status body => providerNames c.redact (errorJson read body)
  | .inside e => providerNames c.redact (some e)
  | .core e => if coreFailure e = "" then providerNames c.redact (some (object e)) else ""
  | _ => ""

/-- An attempt that failed: what is told of it, and what the provider called its error. -/
def attempt (c : Call) (read : String → Option Json) (answered : Nat) (f : Fault) : Failure :=
  { told c read answered f with named := errorName c read f }

end Impl.Edge
