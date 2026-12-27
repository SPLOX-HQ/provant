import Spec
import Impl.Prim.Types
import Impl.Prim.Json
import Impl.Mirror.JsonB
import Impl.Prim.Sha256
import Impl.Mirror.Sha256B
import Impl.Prim.Seal

/-
Impl.Mirror.SealB: the definitions of Spec.Seal that reach a recursion whose depth grows with the
input, written again on loops. Each `f` is here as `fR`, which calls the R versions (the loops
themselves are in Impl/Prim and Impl/PrimI), and `fR_eq : @fR = @f` proves the two equal. Maintained
by hand: a change of `f` needs the same change here, and the proof fails until it is made.
-/

namespace Spec

namespace Digest

def resultItemR : ResultItem → List Char
  | .text s => 'T' :: str s
  | .image i => 'I' :: media i
  | .json v => 'J' :: jsonR v

theorem resultItemR_eq : @_root_.Spec.Digest.resultItemR = @_root_.Spec.Digest.resultItem := by
  first
  | (delta _root_.Spec.Digest.resultItemR; (try simp only [Spec.Digest.jsonR_eq]); (try rfl); done)
  | (delta _root_.Spec.Digest.resultItemR _root_.Spec.Digest.resultItem; (try simp only [Spec.Digest.jsonR_eq]); (try rfl); done)
  | (delta _root_.Spec.Digest.resultItemR _root_.Spec.Digest.resultItemR._f _root_.Spec.Digest.resultItem _root_.Spec.Digest.resultItem._f; (try simp only [Spec.Digest.jsonR_eq]); (try rfl); done)
  | (delta _root_.Spec.Digest.resultItemR _root_.Spec.Digest.resultItemR._unary _root_.Spec.Digest.resultItem _root_.Spec.Digest.resultItem._unary; (try simp only [Spec.Digest.jsonR_eq]); (try rfl); done)

def commonR : Common → List Char
  | .text s => 'T' :: str s
  | .image i => 'I' :: media i
  | .file m n => 'F' :: media m ++ opt n
  | .toolCall id n a => 'C' :: str id ++ str n ++ membersR a
  | .toolResult id cs e => 'R' :: str id ++ list resultItemR cs ++ _root_.Spec.Digest.bool e
  | .reasoning s => 'H' :: str s
  | .artifact => ['A']

theorem commonR_eq : @_root_.Spec.Digest.commonR = @_root_.Spec.Digest.common := by
  first
  | (delta _root_.Spec.Digest.commonR; (try simp only [Spec.Digest.membersR_eq, Spec.Digest.resultItemR_eq]); (try rfl); done)
  | (delta _root_.Spec.Digest.commonR _root_.Spec.Digest.common; (try simp only [Spec.Digest.membersR_eq, Spec.Digest.resultItemR_eq]); (try rfl); done)
  | (delta _root_.Spec.Digest.commonR _root_.Spec.Digest.commonR._f _root_.Spec.Digest.common _root_.Spec.Digest.common._f; (try simp only [Spec.Digest.membersR_eq, Spec.Digest.resultItemR_eq]); (try rfl); done)
  | (delta _root_.Spec.Digest.commonR _root_.Spec.Digest.commonR._unary _root_.Spec.Digest.common _root_.Spec.Digest.common._unary; (try simp only [Spec.Digest.membersR_eq, Spec.Digest.resultItemR_eq]); (try rfl); done)

def partR (p : Part) : List Char := commonR p.common ++ sealed p.sealed

theorem partR_eq : @_root_.Spec.Digest.partR = @_root_.Spec.Digest.part := by
  first
  | (delta _root_.Spec.Digest.partR; (try simp only [Spec.Digest.commonR_eq]); (try rfl); done)
  | (delta _root_.Spec.Digest.partR _root_.Spec.Digest.part; (try simp only [Spec.Digest.commonR_eq]); (try rfl); done)
  | (delta _root_.Spec.Digest.partR _root_.Spec.Digest.partR._f _root_.Spec.Digest.part _root_.Spec.Digest.part._f; (try simp only [Spec.Digest.commonR_eq]); (try rfl); done)
  | (delta _root_.Spec.Digest.partR _root_.Spec.Digest.partR._unary _root_.Spec.Digest.part _root_.Spec.Digest.part._unary; (try simp only [Spec.Digest.commonR_eq]); (try rfl); done)

def turnR (t : Turn) : List Char := role t.role ++ list partR t.parts

theorem turnR_eq : @_root_.Spec.Digest.turnR = @_root_.Spec.Digest.turn := by
  first
  | (delta _root_.Spec.Digest.turnR; (try simp only [Spec.Digest.partR_eq]); (try rfl); done)
  | (delta _root_.Spec.Digest.turnR _root_.Spec.Digest.turn; (try simp only [Spec.Digest.partR_eq]); (try rfl); done)
  | (delta _root_.Spec.Digest.turnR _root_.Spec.Digest.turnR._f _root_.Spec.Digest.turn _root_.Spec.Digest.turn._f; (try simp only [Spec.Digest.partR_eq]); (try rfl); done)
  | (delta _root_.Spec.Digest.turnR _root_.Spec.Digest.turnR._unary _root_.Spec.Digest.turn _root_.Spec.Digest.turn._unary; (try simp only [Spec.Digest.partR_eq]); (try rfl); done)

def toolR (t : Tool) : List Char :=
  (t.strict.map bool).getD [] ++ str t.name ++ str t.description ++ jsonR t.inputSchema

theorem toolR_eq : @_root_.Spec.Digest.toolR = @_root_.Spec.Digest.tool := by
  first
  | (delta _root_.Spec.Digest.toolR; (try simp only [Spec.Digest.jsonR_eq]); (try rfl); done)
  | (delta _root_.Spec.Digest.toolR _root_.Spec.Digest.tool; (try simp only [Spec.Digest.jsonR_eq]); (try rfl); done)
  | (delta _root_.Spec.Digest.toolR _root_.Spec.Digest.toolR._f _root_.Spec.Digest.tool _root_.Spec.Digest.tool._f; (try simp only [Spec.Digest.jsonR_eq]); (try rfl); done)
  | (delta _root_.Spec.Digest.toolR _root_.Spec.Digest.toolR._unary _root_.Spec.Digest.tool _root_.Spec.Digest.tool._unary; (try simp only [Spec.Digest.jsonR_eq]); (try rfl); done)

end Digest

def Digest.frameR (t : Turn) : List Char :=
  match t.role with
  | .system _ => 'S' :: Digest.str (Sha256.ofCharsR (Digest.turnR t))
  | _ => Digest.turnR t

theorem Digest.frameR_eq : Digest.frameR = Digest.frame := by
  funext t; cases hr : t.role <;>
    simp only [Digest.frameR, Digest.frame, hr, Sha256.ofCharsR_eq, Digest.turnR_eq]

def prefixDigestR (c : Conversation) (k : Nat) : List Char :=
  Digest.version ++ Digest.list Digest.partR c.system ++ Digest.list Digest.toolR c.tools
    ++ (c.turns.take k).flatMap Digest.frameR ++ ['.']

theorem prefixDigestR_eq : prefixDigestR = prefixDigest := by
  funext c k
  simp only [prefixDigestR, prefixDigest, Digest.partR_eq, Digest.toolR_eq, Digest.frameR_eq]

def prefixHashR (c : Conversation) (k : Nat) : String := "v2:" ++ Sha256.ofCharsR (prefixDigestR c k)

theorem prefixHashR_eq : prefixHashR = prefixHash := by
  funext c k; simp only [prefixHashR, prefixHash, Sha256.ofCharsR_eq, prefixDigestR_eq]

def issuerR (p : Profile) (c : Conversation) (endUser : Option String) : Tag :=
  { module := p.module, issuer := p.issuer, account := p.account, model := p.model,
    modelFamily := p.modelFamily, endUser, prefixHash := prefixHashR c c.turns.length }

theorem issuerR_eq : @_root_.Spec.issuerR = @_root_.Spec.issuer := by
  first
  | (delta _root_.Spec.issuerR; (try simp only [Spec.prefixHashR_eq]); (try rfl); done)
  | (delta _root_.Spec.issuerR _root_.Spec.issuer; (try simp only [Spec.prefixHashR_eq]); (try rfl); done)
  | (delta _root_.Spec.issuerR _root_.Spec.issuerR._f _root_.Spec.issuer _root_.Spec.issuer._f; (try simp only [Spec.prefixHashR_eq]); (try rfl); done)
  | (delta _root_.Spec.issuerR _root_.Spec.issuerR._unary _root_.Spec.issuer _root_.Spec.issuer._unary; (try simp only [Spec.prefixHashR_eq]); (try rfl); done)

def ownedR (p : Profile) (u : Option String) (c : Conversation) (k : Nat) (x : Part) : Option String :=
  match x.sealed with
  | some s => if accepts p u (prefixHashR c k) s.tag then some s.payload else none
  | none => none

theorem ownedR_eq : @_root_.Spec.ownedR = @_root_.Spec.owned := by
  first
  | (delta _root_.Spec.ownedR; (try simp only [Spec.prefixHashR_eq]); (try rfl); done)
  | (delta _root_.Spec.ownedR _root_.Spec.owned; (try simp only [Spec.prefixHashR_eq]); (try rfl); done)
  | (delta _root_.Spec.ownedR _root_.Spec.ownedR._f _root_.Spec.owned _root_.Spec.owned._f; (try simp only [Spec.prefixHashR_eq]); (try rfl); done)
  | (delta _root_.Spec.ownedR _root_.Spec.ownedR._unary _root_.Spec.owned _root_.Spec.owned._unary; (try simp only [Spec.prefixHashR_eq]); (try rfl); done)

end Spec
