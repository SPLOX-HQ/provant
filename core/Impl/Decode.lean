import Spec
import Impl.Sha256
import Impl.Seal
/-
Impl.Decode: what a provider answered, made neutral.

Contract: `decode_eq`, `decodeStream_eq`, `mapError_eq`, `transportError_eq`: each returns what
the specification's function of the same name returns, for every argument.
-/
namespace Impl

open Spec in
/-- `Spec.issuer`, the prefix hash of turn `k` of `c` read from `P c k`. -/
def issuerWith (P : Conversation → Nat → String) (p : Profile) (c : Conversation) (endUser : Option String) :
    Tag :=
  { module := p.module, issuer := p.issuer, account := p.account, model := p.model,
    modelFamily := p.modelFamily, endUser, prefixHash := P c c.turns.length }

open Spec in
/-- `Spec.finish` on `issuerWith P`. -/
def finishWith (P : Spec.Conversation → Nat → String) (p : Profile) (c : Conversation) (u : Option String) :
    Reply → Except NeutralError Reply
  | .turn t r us =>
    let ps := (indexed t.parts).filterMap
      (finishPart (issuerWith P p c u) c.turns.length (idMap c (wire p.module).idOk))
    if ps = [] ∧ (r = .other ∨ r = .toolUse) then .error (malformed p "a turn with no part")
    else .ok (.turn ⟨.assistant, ps⟩ r us)
  | .refused why code => .ok (.refused why (if p.hideProvider then none else code))

open Spec in
/-- `Spec.decode` on `finishWith P`; the usage the client is shown (`clientUsage`). -/
def decodeWith (P : Spec.Conversation → Nat → String) (p : Profile) (c : Conversation) (u : Option String)
    (r : Json) : Except NeutralError Reply :=
  match (wire p.module).decode p.module (stripEnvelope r) with
  | .error f => .error (f.error p)
  | .ok x => (finishWith P p c u x).map (·.withUsage (clientUsage p.module (stripEnvelope r)))

open Spec in
/-- `Spec.decodeStream` on `decodeWith P`. -/
def decodeStreamWith (P : Spec.Conversation → Nat → String) (p : Profile) (c : Conversation) (u : Option String)
    (st : StreamInput) : Except NeutralError Reply :=
  match (wire p.module).events p.module (joined st) with
  | .error f => .error (f.error p)
  | .ok evs =>
    match (wire p.module).assemble p.module evs with
    | .error f => .error (f.error p)
    | .ok body => decodeWith P p c u body

theorem decodeWith_spec (p : Spec.Profile) (c : Spec.Conversation) (u : Option String)
    (r : Spec.Json) : decodeWith Spec.prefixHash p c u r = Spec.decode p c u r := rfl

theorem decodeStreamWith_spec (p : Spec.Profile) (c : Spec.Conversation) (u : Option String)
    (st : Spec.StreamInput) :
    decodeStreamWith Spec.prefixHash p c u st = Spec.decodeStream p c u st := rfl

theorem fast_hash : Impl.Seal.hashDigest = Spec.prefixHash :=
  funext fun c => funext fun k => Impl.Seal.hashDigest_eq c k

/-- Decode with the prefix hash fed piece by piece into the incremental SHA-256 (Impl/Seal.lean). -/
def decode (p : Spec.Profile) (c : Spec.Conversation) (u : Option String) (r : Spec.Json) :
    Except Spec.NeutralError Spec.Reply :=
  decodeWith Impl.Seal.hashDigest p c u r

def decodeStream (p : Spec.Profile) (c : Spec.Conversation) (u : Option String)
    (st : Spec.StreamInput) : Except Spec.NeutralError Spec.Reply :=
  decodeStreamWith Impl.Seal.hashDigest p c u st

def mapError (p : Spec.Profile) (e : Spec.NativeError) : Spec.NeutralError :=
  Spec.mapError p e

def transportError (p : Spec.Profile) (f : Spec.TransportFailure) : Spec.NeutralError :=
  Spec.transportError p f

theorem decode_eq (p : Spec.Profile) (c : Spec.Conversation) (u : Option String) (r : Spec.Json) :
    decode p c u r = Spec.decode p c u r := by
  unfold decode; rw [fast_hash]; exact decodeWith_spec p c u r

theorem decodeStream_eq (p : Spec.Profile) (c : Spec.Conversation) (u : Option String)
    (st : Spec.StreamInput) : decodeStream p c u st = Spec.decodeStream p c u st := by
  unfold decodeStream; rw [fast_hash]; exact decodeStreamWith_spec p c u st

theorem mapError_eq (p : Spec.Profile) (e : Spec.NativeError) : mapError p e = Spec.mapError p e :=
  rfl

theorem transportError_eq (p : Spec.Profile) (f : Spec.TransportFailure) :
    transportError p f = Spec.transportError p f := rfl

end Impl
