import Spec.Limits
import Impl.Router
/-
The `retry_after_h` command: the wait a client is told, in whole seconds.
-/
namespace Impl.Limits
open Spec Spec.Limits
open Impl.DecideFast (mapOf)

/-- The first moment from `x` on that no span holds; the spans are in the order of both their ends. -/
def free (x : Nat) : List (Nat × Nat) → Nat
  | [] => x
  | (a, b) :: ss => free (if a ≤ x ∧ x < b then b else x) ss

/-- The spans in which more than `allowedFails` failures are recent: of each `allowedFails + 1`
neighbours, from the last one until the first is `cooldownSeconds` old. -/
def spans (r : HealthCfg) (failures : List Nat) : List (Nat × Nat) :=
  let fs := failures.mergeSort
  (fs.drop r.allowedFails).zip (fs.map (· + r.cooldownSeconds))

/-- The first moment from now on at which the row does not rest. -/
def back (r : HealthCfg) (now : Nat) (e : HealthEntry) : Nat :=
  free (max now (e.pausedUntil.getD 0)) (spans r e.failures)

/-- The seconds until the row returns; none: it does not rest. -/
def left (r : HealthCfg) (now : Nat) (e : HealthEntry) : Option Nat :=
  let n := back r now e - now
  if n = 0 then none else some n

/-- The seconds until the first of the resting deployments returns; none: none rests. -/
def rest (c : Config) (health : List HealthEntry) (now : Nat) : Option Nat :=
  let rows := mapOf (·.deployment) health
  (c.deployments.filterMap fun d => (rows[d.id]?).bind (left c.health now)).min?.map (min · (longest c.health))

/-- The whole seconds until what a header asks for. -/
def delay (now : Nat) : Asks → Nat
  | .seconds x => max 1 ((x.num + x.den - 1) / x.den)
  | .moment t => max 1 (t - now)

/-- The wait in seconds. An attempt's is also the pause of its deployment. -/
def wait : Failure → Option Nat
  | .attempt status header now =>
    if status = 200 then none
    else ((asks header).map (delay now)).filter (· < never)
  | .refusal status resets now =>
    if status = 429 then resets.map fun t => max 1 (t - now) else none
  | .route status attempts config health now =>
    if status = 429 then
      (attempts.filterMap fun (s, n) => if s = 429 ∧ n ≠ 0 then some n else none).min?
    else if status = 503 then rest config health now
    else none

end Impl.Limits
