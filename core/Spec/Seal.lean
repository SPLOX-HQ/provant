import Spec.Json
import Spec.Sha256
/-
The sealed layer: which issuer a seal names, the hash of the prefix it was issued after, and when a
provider may receive it back. Also the impossibility that is the reason for that rule.
-/
namespace Spec

/-! ## The prefix digest

A seal is tagged with the SHA-256 hash of a digest of the conversation prefix it was issued after:
the top system prompt, the tools and every earlier turn. Cache breakpoints are left out, because a
signature is not bound to cache_control and a moving marker must not invalidate it. An earlier
sealed artifact is digested by its payload alone, never by its tag.

The canonical encoding is self-delimiting: every string as its length in decimal ended by `;`,
then its characters; every number in decimal ended by `;`; alternatives and lists distinguished
by tags or counts. The outer turn sequence is framed with role tags and a distinct end marker.
A system turn is committed by SHA-256 of its full encoding, so even a long moving instruction can
be shared across all alternatives. Distinct prefixes (modulo cache marks and earlier tags) give
distinct bindings unless SHA-256 has a collision, either there or on the outer digest. Collision
resistance is not a theorem. The tag's size does not depend on the conversation. -/
namespace Digest

def nat (n : Nat) : List Char := Nat.toDigits 10 n ++ [';']
def str (s : String) : List Char := nat s.length ++ s.toList
def bool (b : Bool) : List Char := [if b then 't' else 'f']
def int (z : Int) : List Char := (if z < 0 then '-' else '+') :: nat z.natAbs
def list {α : Type} (f : α → List Char) (l : List α) : List Char := nat l.length ++ l.flatMap f

mutual
def json : Json → List Char
  | .null => ['z']
  | .bool b => 'b' :: bool b
  | .num m e => 'n' :: int m ++ nat e
  | .numLit s => 'l' :: str s
  | .str s => 's' :: str s
  | .arr is => 'a' :: items is
  | .obj ms => 'o' :: members ms
def items : Json.Items → List Char
  | .nil => [']']
  | .cons h t => ',' :: json h ++ items t
def members : Json.Members → List Char
  | .nil => ['}']
  | .cons k v t => ',' :: str k ++ json v ++ members t
end

def media : Media → List Char
  | .url m u => 'u' :: str m ++ str u
  | .inline m d => 'i' :: str m ++ str d

def opt (o : Option String) : List Char :=
  match o with
  | some s => '+' :: str s
  | none => ['-']

def resultItem : ResultItem → List Char
  | .text s => 'T' :: str s
  | .image i => 'I' :: media i
  | .json v => 'J' :: json v

def common : Common → List Char
  | .text s => 'T' :: str s
  | .image i => 'I' :: media i
  | .file m n => 'F' :: media m ++ opt n
  | .toolCall id n a => 'C' :: str id ++ str n ++ members a
  | .toolResult id cs e => 'R' :: str id ++ list resultItem cs ++ bool e
  | .reasoning s => 'H' :: str s
  | .artifact => ['A']

def sealed : Option Sealed → List Char
  | none => ['-']
  | some s => '+' :: str s.payload

/-- A part without its cache breakpoint; its seal by payload only. -/
def part (p : Part) : List Char := common p.common ++ sealed p.sealed

def role : Role → List Char
  | .user => ['U']
  | .assistant => ['M']
  | .system none => ['S', '-']
  | .system (some .nextUserMessage) => ['S', 'n']

def turn (t : Turn) : List Char := role t.role ++ list part t.parts

/-- An explicit strictness starts with `t` or `f`; without one the first character is a digit. -/
def tool (t : Tool) : List Char :=
  (t.strict.map bool).getD [] ++ str t.name ++ str t.description ++ json t.inputSchema

/-- Turn frames start with `U`, `M` or `S`. Only a system turn can be the moving tail.
Its inner hash includes the role, placement and every part, exactly as encoded by `turn`. -/
def frame (t : Turn) : List Char :=
  match t.role with
  | .system _ => 'S' :: str (Sha256.ofChars (turn t))
  | _ => turn t

/-- Names the encoding, as `v2:` names it in the hash. -/
def version : List Char := ['V', '2', ';']

end Digest

/-- Append-only up to the final `.` (not a role). The shared header includes both counted lists. -/
def prefixDigest (c : Conversation) (k : Nat) : List Char :=
  Digest.version ++ Digest.list Digest.part c.system ++ Digest.list Digest.tool c.tools
    ++ (c.turns.take k).flatMap Digest.frame ++ ['.']

def prefixHash (c : Conversation) (k : Nat) : String := "v2:" ++ Sha256.ofChars (prefixDigest c k)

/-- The tag of everything a provider issues in its answer to conversation `c`: its module and
issuer, account, model and model family, the end user the request named (`none` when the answer is
read without the client request: the `decode` command), and the hash of all of `c`, after which the
answer's turn is appended. -/
def issuer (p : Profile) (c : Conversation) (endUser : Option String) : Tag :=
  { module := p.module, issuer := p.issuer, account := p.account, model := p.model,
    modelFamily := p.modelFamily, endUser, prefixHash := prefixHash c c.turns.length }

/-- OpenAI Responses binds encrypted reasoning to the end user (`safety_identifier`):
https://developers.openai.com/api/docs/guides/keep-prefix-unchanged.md -/
def Module.bindsEndUser : Module → Bool
  | .responses _ => true
  | _ => false

/-- Whether the model of profile `p` reads what was issued by the model of tag `t`. -/
def modelReads (p : Profile) (t : Tag) : Bool :=
  match p.modelRule with
  | .any => true
  | .exact => t.model == p.model
  | .sameFamily => t.modelFamily == p.modelFamily
  | .among ms => t.model == p.model || ms.contains t.model

/-- Whether the provider of profile `p`, sent the prefix whose hash is `h` for end user `u`, accepts
back what was issued under tag `t` (the seal rule): the same module and issuer; the same account if
the profile binds accounts; a model that reads the issuing model; the same prefix; on a module that
binds the end user, the same end user. -/
def accepts (p : Profile) (u : Option String) (h : String) (t : Tag) : Bool :=
  t.module == p.module && t.issuer == p.issuer && ((!p.accountBound && !t.account.startsWith "scope:") || t.account == p.account)
    && modelReads p t && t.prefixHash == h && (!p.module.bindsEndUser || t.endUser == u)

/-- The payload of the seal of a part of turn `k`, if it may be sent to the provider of `p`.
Otherwise nothing of the seal is sent, and the part is sent by its common layer. -/
def owned (p : Profile) (u : Option String) (c : Conversation) (k : Nat) (x : Part) : Option String :=
  match x.sealed with
  | some s => if accepts p u (prefixHash c k) s.tag then some s.payload else none
  | none => none

/-! ## No transfer between issuers

Which payloads an issuer accepts back is decided by a key only that issuer has; nothing about it
is known from outside except that it accepts what it issued. So a translation, which is computed
without that key, works only if it works whatever the key is. It does not: for any translation and
any two different issuers there is a choice of keys under which the first accepts its artifact and
the second refuses the translation of it. -/

/-- The world as far as seals go: which payloads the issuer under each tag accepts. -/
abbrev Acceptance := Tag → String → Prop

theorem no_transfer (translate : Sealed → String) (a b : Tag) (hab : a ≠ b) (x : String) :
    ∃ acc : Acceptance, acc a x ∧ ¬ acc b (translate ⟨a, x⟩) :=
  ⟨fun t y => t = a ∧ y = x, ⟨rfl, rfl⟩, fun h => hab h.1.symm⟩

end Spec
