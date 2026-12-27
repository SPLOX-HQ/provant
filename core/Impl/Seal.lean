import Spec
import Impl.Num
import Impl.Sha256
/-
Impl.Seal: the prefix hash of a seal, `Spec.prefixHash c k`, computed without building the
digest `Spec.prefixDigest c k`.

The SHA-256 is incremental: a state `Hs` holds the eight UInt32 words of the hash value, a
ByteArray of the pending bytes (fewer than 64), and the number of bytes absorbed. A byte is
pushed onto the buffer; when the buffer holds 64 bytes it is compressed into the hash value and a
new buffer is started. Each piece of the digest (a number, a string, a JSON value, a part, a
turn) is fed into the state as it is met, so the digest list is never built.

Contract (`hashDigest_eq`): `hashDigest c k = Spec.prefixHash c k` for every conversation and
every `k`. It rests on `absorb (absorb s a) b = absorb s (a ++ b)` (`absorb_append`), on the
invariant `Inv` (the hash value is the fold of `compress` over the full blocks absorbed, the
buffer holds the rest), and on `Impl.Sha256.ofChars_eq`.
-/
namespace Impl.Seal

open Impl.Sha256

/-- The incremental SHA-256 state. -/
structure Hs where
  h : St
  buf : ByteArray
  len : Nat

/-! ## A block read straight from the buffer: its 16 words from the bytes -/

theorem get_toNat (b : ByteArray) (n : Nat) :
    (b.get! n).toNat = (b.data.toList.map UInt8.toNat).getD n 0 := by
  simp only [ByteArray.get!, List.getD_eq_getElem?_getD, List.getElem?_map, Array.getElem?_toList]
  rw [getElem!_def]
  cases b.data[n]? <;> rfl

theorem take4 (L : List Nat) (n : Nat) (h : n + 4 ≤ L.length) :
    (L.drop n).take 4 = [L.getD n 0, L.getD (n+1) 0, L.getD (n+2) 0, L.getD (n+3) 0] := by
  rw [List.drop_eq_getElem_cons (i := n) (by omega), List.drop_eq_getElem_cons (i := n + 1) (by omega),
    List.drop_eq_getElem_cons (i := n + 1 + 1) (by omega), List.drop_eq_getElem_cons (i := n + 1 + 1 + 1) (by omega)]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : n < L.length),
    List.getElem?_eq_getElem (by omega : n + 1 < L.length), List.getElem?_eq_getElem (by omega : n + 2 < L.length),
    List.getElem?_eq_getElem (by omega : n + 3 < L.length), Option.getD_some]
  rfl

@[inline] def w4 (b : ByteArray) (i : Nat) : UInt32 :=
  (((b.get! (4 * i)).toUInt32 * 256 + (b.get! (4 * i + 1)).toUInt32) * 256
    + (b.get! (4 * i + 2)).toUInt32) * 256 + (b.get! (4 * i + 3)).toUInt32

theorem toU (x : UInt8) : x.toUInt32 = UInt32.ofNat x.toNat := by
  rw [← UInt8.toNat_toUInt32, UInt32.ofNat_toNat]

theorem w4_eq (b : ByteArray) (i : Nat) (h : 4 * i + 4 ≤ b.size) :
    w4 b i = UInt32.ofNat (Spec.Sha256.word (((b.data.toList.map UInt8.toNat).drop (4 * i)).take 4)) := by
  rw [take4 _ _ (by rw [List.length_map, Array.length_toList, ByteArray.size_data]; omega)]
  have hw : ∀ a b c d : Nat, Spec.Sha256.word [a, b, c, d] = ((a * 256 + b) * 256 + c) * 256 + d := by
    intro a b c d; simp [Spec.Sha256.word]
  have h256 : UInt32.ofNat 256 = 256 := rfl
  rw [hw]
  simp only [w4, toU, get_toNat, UInt32.ofNat_add, UInt32.ofNat_mul, h256]

def wordsGo (b : ByteArray) : Nat → Nat → Array UInt32 → Array UInt32
  | 0, _, a => a
  | f + 1, i, a => wordsGo b f (i + 1) (a.push (w4 b i))

def wordsB (b : ByteArray) : Array UInt32 := wordsGo b 16 0 (Array.emptyWithCapacity 64)

theorem wordsGo_eq (b : ByteArray) : ∀ (f i : Nat) (a : Array UInt32), 4 * (i + f) ≤ b.size →
    (wordsGo b f i a).toList = a.toList ++ (Spec.Sha256.groups 4 f ((b.data.toList.map UInt8.toNat).drop (4 * i))).map
      (fun g => UInt32.ofNat (Spec.Sha256.word g))
  | 0, i, a, _ => by simp [wordsGo, Spec.Sha256.groups]
  | f + 1, i, a, h => by
    have hl : (b.data.toList.map UInt8.toNat).length = b.size := by
      rw [List.length_map, Array.length_toList, ByteArray.size_data]
    have hne : (b.data.toList.map UInt8.toNat).drop (4 * i) ≠ [] := by
      intro e; have := congrArg List.length e; simp only [List.length_drop, hl, List.length_nil] at this; omega
    rw [wordsGo, wordsGo_eq b f (i + 1) _ (by omega)]
    simp only [Spec.Sha256.groups, hne, ite_false, List.map_cons, Array.toList_push, List.append_assoc,
      List.singleton_append, List.drop_drop]
    rw [w4_eq b i (by omega), show 4 * i + 4 = 4 * (i + 1) by omega]

theorem wordsB_eq (b : ByteArray) (h : b.size = 64) :
    wordsB b = words (b.data.toList.map UInt8.toNat) := by
  apply Array.toList_inj.mp
  rw [wordsB, wordsGo_eq b 16 0 _ (by omega)]
  simp [words]

/-- One 64-byte block compressed into the hash value, its words read from the buffer. -/
def compressB (hv : St) (buf : ByteArray) : St :=
  let w := schedule (wordsB buf) 48
  let v := rounds kw w.toList hv
  ⟨hv.a + v.a, hv.b + v.b, hv.c + v.c, hv.d + v.d, hv.e + v.e, hv.f + v.f, hv.g + v.g, hv.h + v.h⟩

theorem compressB_eq (hv : St) (buf : ByteArray) (h : buf.size = 64) :
    compressB hv buf = compress hv (buf.data.toList.map UInt8.toNat) := by
  simp only [compressB, compress, wordsB_eq buf h]

def init : Hs := ⟨h0, ByteArray.emptyWithCapacity 64, 0⟩

/-- One byte absorbed. -/
def byte (s : Hs) (b : UInt8) : Hs :=
  let buf := s.buf.push b
  if buf.size = 64 then ⟨compressB s.h buf, ByteArray.emptyWithCapacity 64, s.len + 1⟩
  else ⟨s.h, buf, s.len + 1⟩

/-- Bytes absorbed, one after the other. -/
def absorb (s : Hs) (l : List UInt8) : Hs := l.foldl byte s

theorem absorb_append (s : Hs) (a b : List UInt8) : absorb (absorb s a) b = absorb s (a ++ b) := by
  simp [absorb, List.foldl_append]

/-- The padding after `n` bytes: `0x80`, zeros, the length in bits as 8 bytes. -/
def padTail (n : Nat) : List UInt8 :=
  0x80 :: (List.replicate ((119 - n % 64) % 64) 0 ++ (Spec.Sha256.bytesBE 8 (8 * n)).map UInt8.ofNat)

/-- The digest: the padding absorbed, the hash value as 32 bytes. -/
def finish (s : Hs) : List Nat :=
  (absorb s (padTail s.len)).h.toNats.flatMap (Spec.Sha256.bytesBE 4)

/-! ## The invariant -/

def toNats (l : List UInt8) : List Nat := l.map UInt8.toNat

/-- `s` has absorbed the bytes `m`: the full blocks of `m` are folded into the hash value, the
rest is in the buffer. -/
def Inv (s : Hs) (m : List UInt8) : Prop :=
  ∃ pre j, m = pre ++ s.buf.data.toList ∧ pre.length = 64 * j ∧ s.buf.size < 64 ∧ s.len = m.length ∧
    s.h = (Spec.Sha256.groups 64 j (toNats pre)).foldl compress h0

theorem groups_append (a b : List Nat) :
    ∀ (j f : Nat), a.length = 64 * j → j ≤ f →
      Spec.Sha256.groups 64 f (a ++ b) = Spec.Sha256.groups 64 j a ++ Spec.Sha256.groups 64 (f - j) b := by
  intro j
  induction j generalizing a with
  | zero =>
    intro f ha _
    have : a = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    simp [Spec.Sha256.groups]
  | succ j ih =>
    intro f ha hf
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    have hne : a ≠ [] := by intro h; subst h; simp at ha
    have hne2 : a ++ b ≠ [] := by simp [hne]
    have ht : (a ++ b).take 64 = a.take 64 := by
      rw [List.take_append_of_le_length (by omega)]
    have hd : (a ++ b).drop 64 = a.drop 64 ++ b := by
      rw [List.drop_append_of_le_length (by omega)]
    simp only [Spec.Sha256.groups, hne, hne2, ite_false, ht, hd]
    rw [ih (a.drop 64) f (by simp [ha]; omega) (by omega)]
    simp [Nat.add_sub_add_right]

theorem groups_nil (f : Nat) : Spec.Sha256.groups 64 f [] = [] := by
  cases f <;> simp [Spec.Sha256.groups]

theorem groups_block (b : List Nat) (hb : b.length = 64) (f : Nat) :
    Spec.Sha256.groups 64 (f + 1) b = [b] := by
  have hne : b ≠ [] := by intro h; subst h; simp at hb
  simp only [Spec.Sha256.groups, hne, ite_false]
  rw [List.take_of_length_le (by omega), List.drop_of_length_le (by omega), groups_nil]

theorem data_empty : (ByteArray.emptyWithCapacity 64).data.toList = [] := rfl

theorem inv_init : Inv init [] :=
  ⟨[], 0, rfl, rfl, by decide, rfl, by simp [Spec.Sha256.groups, init]⟩

theorem len_data (b : ByteArray) : b.data.toList.length = b.size := by rw [Array.length_toList]; rfl

theorem size_empty : (ByteArray.emptyWithCapacity 64).size = 0 := rfl

theorem inv_byte (s : Hs) (m : List UInt8) (b : UInt8) (hi : Inv s m) : Inv (byte s b) (m ++ [b]) := by
  obtain ⟨pre, j, hm, hl, hs, hn, hh⟩ := hi
  have hsz := len_data s.buf
  simp only [byte]
  split
  · next h64 =>
    rw [ByteArray.size_push] at h64
    refine ⟨pre ++ s.buf.data.toList ++ [b], j + 1, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hm, data_empty, List.append_nil]
    · rw [List.length_append, List.length_append, hl, hsz]; simp; omega
    · rw [size_empty]; omega
    · rw [hn, List.length_append]; rfl
    · rw [compressB_eq _ _ (by rw [ByteArray.size_push]; omega)]
      simp only [ByteArray.data_push, Array.toList_push, toNats, List.map_append,
        List.append_assoc]
      rw [groups_append (pre.map UInt8.toNat) _ j (j + 1) (by rw [List.length_map, hl]) (by omega)]
      rw [show j + 1 - j = 0 + 1 by omega, groups_block _ (by simp; omega)]
      rw [List.foldl_append, hh]; rfl
  · next h64 =>
    rw [ByteArray.size_push] at h64
    refine ⟨pre, j, ?_, hl, ?_, ?_, hh⟩
    · rw [hm, ByteArray.data_push, Array.toList_push, List.append_assoc]
    · rw [ByteArray.size_push]; omega
    · rw [hn, List.length_append]; rfl

theorem inv_absorb (l : List UInt8) : ∀ (s : Hs) (m : List UInt8), Inv s m → Inv (absorb s l) (m ++ l) := by
  induction l with
  | nil => intro s m h; simpa [absorb] using h
  | cons b l ih =>
    intro s m h
    have := ih (byte s b) (m ++ [b]) (inv_byte s m b h)
    simpa [absorb] using this

theorem pad_eq (m : List UInt8) : toNats (m ++ padTail m.length) = Spec.Sha256.pad (toNats m) := by
  simp only [toNats, padTail, Spec.Sha256.pad, List.map_append, List.map_cons, List.map_replicate,
    List.map_map, List.length_map, List.append_assoc, List.cons_append, List.nil_append]
  congr 3
  conv => rhs; rw [← List.map_id (Spec.Sha256.bytesBE 8 _)]
  apply List.map_congr_left
  intro x hx
  simp only [Spec.Sha256.bytesBE, List.mem_map] at hx
  obtain ⟨i, _, rfl⟩ := hx
  simp [Function.comp, UInt8.toNat_ofNat']

theorem padTail_length (n : Nat) : (padTail n).length = 9 + (119 - n % 64) % 64 := by
  simp [padTail, Spec.Sha256.bytesBE]; omega

theorem finish_eq (s : Hs) (m : List UInt8) (hi : Inv s m) :
    finish s = Impl.Sha256.digest (toNats m) := by
  have hlen : s.len = m.length := by obtain ⟨_, _, _, _, _, h, _⟩ := hi; exact h
  unfold finish
  rw [hlen]
  obtain ⟨pre, j, hm, hl, hs, _, hh⟩ := inv_absorb (padTail m.length) s m hi
  have hp := pad_eq m
  have hplen : (m.length + (padTail m.length).length) % 64 = 0 := by
    rw [padTail_length]; omega
  have hbuf : (absorb s (padTail m.length)).buf.data.toList = [] := by
    have h1 := congrArg List.length hm
    have := len_data (absorb s (padTail m.length)).buf
    simp only [List.length_append] at h1
    apply List.eq_nil_of_length_eq_zero
    omega
  rw [hbuf, List.append_nil] at hm
  unfold Impl.Sha256.digest
  rw [hh, ← hp, hm]
  have hl' : (toNats pre).length = 64 * j := by simp [toNats, hl]
  have := groups_append (toNats pre) [] j (toNats pre).length hl' (by omega)
  rw [List.append_nil, groups_nil, List.append_nil] at this
  simp only []
  rw [this]

/-! ## Characters: their UTF-8 bytes -/

def utf8U (c : Char) : List UInt8 := (Spec.Sha256.utf8 c).map UInt8.ofNat

/-- `absorb s (utf8U c)`, the bytes pushed one by one. -/
def chr (s : Hs) (c : Char) : Hs :=
  if c.toNat < 0x80 then byte s (UInt8.ofNat c.toNat)
  else if c.toNat < 0x800 then byte (byte s (UInt8.ofNat (0xC0 + c.toNat / 64))) (UInt8.ofNat (0x80 + c.toNat % 64))
  else if c.toNat < 0x10000 then
    byte (byte (byte s (UInt8.ofNat (0xE0 + c.toNat / 4096))) (UInt8.ofNat (0x80 + c.toNat / 64 % 64)))
      (UInt8.ofNat (0x80 + c.toNat % 64))
  else
    byte (byte (byte (byte s (UInt8.ofNat (0xF0 + c.toNat / 262144))) (UInt8.ofNat (0x80 + c.toNat / 4096 % 64)))
      (UInt8.ofNat (0x80 + c.toNat / 64 % 64))) (UInt8.ofNat (0x80 + c.toNat % 64))

theorem chr_eq (s : Hs) (c : Char) : chr s c = absorb s (utf8U c) := by
  simp only [chr, utf8U, Spec.Sha256.utf8]
  split <;> (try split) <;> (try split) <;> simp_all [absorb]

theorem utf8U_toNats (c : Char) : toNats (utf8U c) = Spec.Sha256.utf8 c := by
  unfold toNats utf8U
  rw [List.map_map]
  conv => rhs; rw [← List.map_id (Spec.Sha256.utf8 c)]
  apply List.map_congr_left
  intro x hx
  simp [UInt8.toNat_ofNat']
  exact utf8_bytes c x hx

/-- Characters absorbed by their UTF-8 bytes. -/
def chars (s : Hs) (cs : List Char) : Hs := cs.foldl chr s

theorem chars_eq (s : Hs) (cs : List Char) : chars s cs = absorb s (cs.flatMap utf8U) := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih =>
    simp only [chars, List.foldl_cons, List.flatMap_cons] at ih ⊢
    rw [ih, chr_eq, absorb_append]

theorem chars_append (s : Hs) (a b : List Char) : chars s (a ++ b) = chars (chars s a) b := by
  simp [chars, List.foldl_append]

theorem chars_cons (s : Hs) (c : Char) (b : List Char) : chars s (c :: b) = chars (chr s c) b := rfl

theorem chars_nil (s : Hs) : chars s [] = s := rfl

/-- The hash of a text, from its characters fed in. -/
def hex (s : Hs) : String := Spec.Sha256.hex (finish s)

theorem hex_chars (cs : List Char) : hex (chars init cs) = Spec.Sha256.ofChars cs := by
  have hi := inv_absorb (cs.flatMap utf8U) init [] inv_init
  rw [List.nil_append] at hi
  have ht : toNats (cs.flatMap utf8U) = cs.flatMap Spec.Sha256.utf8 := by
    clear hi
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      rw [List.flatMap_cons, List.flatMap_cons, ← ih, ← utf8U_toNats c]
      simp [toNats]
  rw [hex, chars_eq, finish_eq _ _ hi, ht, ← Impl.Sha256.ofChars_eq]
  rfl

/-! ## The digest pieces fed in -/

def dNat (s : Hs) (n : Nat) : Hs := chr (chars s (Impl.Num.toDigits10 n)) ';'

theorem dNat_eq (s : Hs) (n : Nat) : dNat s n = chars s (Spec.Digest.nat n) := by
  simp [dNat, Spec.Digest.nat, chars_append, chars_cons, chars_nil, Impl.Num.toDigits10_eq]

def dStr (s : Hs) (x : String) : Hs := chars (dNat s x.length) x.toList

theorem dStr_eq (s : Hs) (x : String) : dStr s x = chars s (Spec.Digest.str x) := by
  simp [dStr, Spec.Digest.str, chars_append, dNat_eq]

def dBool (s : Hs) (b : Bool) : Hs := chr s (if b then 't' else 'f')

theorem dBool_eq (s : Hs) (b : Bool) : dBool s b = chars s (Spec.Digest.bool b) := rfl

def dInt (s : Hs) (z : Int) : Hs := dNat (chr s (if z < 0 then '-' else '+')) z.natAbs

theorem dInt_eq (s : Hs) (z : Int) : dInt s z = chars s (Spec.Digest.int z) := by
  simp [dInt, Spec.Digest.int, chars_cons, dNat_eq]

def dList {α : Type} (f : Hs → α → Hs) (s : Hs) (l : List α) : Hs := l.foldl f (dNat s l.length)

theorem dList_eq {α : Type} (f : Hs → α → Hs) (g : α → List Char) (hf : ∀ s x, f s x = chars s (g x))
    (s : Hs) (l : List α) : dList f s l = chars s (Spec.Digest.list g l) := by
  simp only [dList, Spec.Digest.list, chars_append, dNat_eq]
  generalize chars s (Spec.Digest.nat l.length) = t
  induction l generalizing t with
  | nil => rfl
  | cons x l ih => simp [List.foldl_cons, List.flatMap_cons, chars_append, hf, ih]

mutual
def dJson0 (s : Hs) : Spec.Json → Hs
  | .null => chr s 'z'
  | .bool b => dBool (chr s 'b') b
  | .num m e => dNat (dInt (chr s 'n') m) e
  | .numLit x => dStr (chr s 'l') x
  | .str x => dStr (chr s 's') x
  | .arr is => dItems0 (chr s 'a') is
  | .obj ms => dMembers0 (chr s 'o') ms
def dItems0 (s : Hs) : Spec.Json.Items → Hs
  | .nil => chr s ']'
  | .cons h t => dItems0 (dJson0 (chr s ',') h) t
def dMembers0 (s : Hs) : Spec.Json.Members → Hs
  | .nil => chr s '}'
  | .cons k v t => dMembers0 (dJson0 (dStr (chr s ',') k) v) t
end

mutual
theorem dJson0_eq (s : Hs) : (j : Spec.Json) → dJson0 s j = chars s (Spec.Digest.json j)
  | .null => rfl
  | .bool b => by simp [dJson0, Spec.Digest.json, chars_cons, dBool_eq]
  | .num m e => by simp [dJson0, Spec.Digest.json, chars_cons, chars_append, dInt_eq, dNat_eq]
  | .numLit x => by simp [dJson0, Spec.Digest.json, chars_cons, dStr_eq]
  | .str x => by simp [dJson0, Spec.Digest.json, chars_cons, dStr_eq]
  | .arr is => by simp [dJson0, Spec.Digest.json, chars_cons, dItems0_eq]
  | .obj ms => by simp [dJson0, Spec.Digest.json, chars_cons, dMembers0_eq]
theorem dItems0_eq (s : Hs) : (is : Spec.Json.Items) → dItems0 s is = chars s (Spec.Digest.items is)
  | .nil => rfl
  | .cons h t => by simp [dItems0, Spec.Digest.items, chars_cons, chars_append, dJson0_eq, dItems0_eq]
theorem dMembers0_eq (s : Hs) : (ms : Spec.Json.Members) → dMembers0 s ms = chars s (Spec.Digest.members ms)
  | .nil => rfl
  | .cons k v t => by
    simp [dMembers0, Spec.Digest.members, chars_cons, chars_append, dStr_eq, dJson0_eq, dMembers0_eq]
end

/-! The digest of a JSON value without a recursion that grows with its depth:
`dJson0` descends into an array or an object with a call that is not a tail call; `dRun` keeps
what is still to digest on a list (`DT`), and every call is a tail call. A string is read in place
(`dStrI`). -/

/-- A digest still to make: a value, the rest of an array, the rest of an object. -/
inductive DT where
  | j (v : Spec.Json)
  | is (t : Spec.Json.Items)
  | ms (t : Spec.Json.Members)

noncomputable def DT.size : DT → Nat
  | .j v => sizeOf v
  | .is t => sizeOf t
  | .ms t => sizeOf t

noncomputable def DT.sizes : List DT → Nat
  | [] => 0
  | t :: ts => t.size + DT.sizes ts

/-- `dStr`, the characters read in place from the string. -/
def dStrI (s : Hs) (x : String) : Hs := x.foldl chr (dNat s x.length)

theorem dStrI_eq (s : Hs) (x : String) : dStrI s x = dStr s x := by
  simp only [dStrI, dStr, String.foldl_eq_foldl_toList, chars]

def dRun (s : Hs) : List DT → Hs
  | [] => s
  | .j .null :: K => dRun (chr s 'z') K
  | .j (.bool b) :: K => dRun (dBool (chr s 'b') b) K
  | .j (.num m e) :: K => dRun (dNat (dInt (chr s 'n') m) e) K
  | .j (.numLit x) :: K => dRun (dStrI (chr s 'l') x) K
  | .j (.str x) :: K => dRun (dStrI (chr s 's') x) K
  | .j (.arr is) :: K => dRun (chr s 'a') (.is is :: K)
  | .j (.obj ms) :: K => dRun (chr s 'o') (.ms ms :: K)
  | .is .nil :: K => dRun (chr s ']') K
  | .is (.cons h t) :: K => dRun (chr s ',') (.j h :: .is t :: K)
  | .ms .nil :: K => dRun (chr s '}') K
  | .ms (.cons k v t) :: K => dRun (dStrI (chr s ',') k) (.j v :: .ms t :: K)
termination_by K => DT.sizes K
decreasing_by
  all_goals simp only [DT.sizes, DT.size, Spec.Json.arr.sizeOf_spec, Spec.Json.obj.sizeOf_spec,
    Spec.Json.Items.cons.sizeOf_spec, Spec.Json.Members.cons.sizeOf_spec, Spec.Json.null.sizeOf_spec,
    Spec.Json.bool.sizeOf_spec, Spec.Json.num.sizeOf_spec, Spec.Json.str.sizeOf_spec,
    Spec.Json.numLit.sizeOf_spec, Spec.Json.Items.nil.sizeOf_spec, Spec.Json.Members.nil.sizeOf_spec]
  all_goals omega

/-- What a pending digest does to the state. -/
def DT.dig (s : Hs) : DT → Hs
  | .j v => dJson0 s v
  | .is t => dItems0 s t
  | .ms t => dMembers0 s t

theorem dRun_eq (s : Hs) (K : List DT) : dRun s K = K.foldl DT.dig s := by
  fun_induction dRun s K <;> simp_all [DT.dig, dJson0, dItems0, dMembers0, dStrI_eq]

def dJson (s : Hs) (j : Spec.Json) : Hs := dRun s [.j j]
def dItems (s : Hs) (is : Spec.Json.Items) : Hs := dRun s [.is is]
def dMembers (s : Hs) (ms : Spec.Json.Members) : Hs := dRun s [.ms ms]

theorem dJson_eq (s : Hs) (j : Spec.Json) : dJson s j = chars s (Spec.Digest.json j) := by
  rw [dJson, dRun_eq]; simp [DT.dig, dJson0_eq]

theorem dItems_eq (s : Hs) (is : Spec.Json.Items) : dItems s is = chars s (Spec.Digest.items is) := by
  rw [dItems, dRun_eq]; simp [DT.dig, dItems0_eq]

theorem dMembers_eq (s : Hs) (ms : Spec.Json.Members) :
    dMembers s ms = chars s (Spec.Digest.members ms) := by
  rw [dMembers, dRun_eq]; simp [DT.dig, dMembers0_eq]

def dMedia (s : Hs) : Spec.Media → Hs
  | .url m u => dStr (dStr (chr s 'u') m) u
  | .inline m d => dStr (dStr (chr s 'i') m) d

theorem dMedia_eq (s : Hs) (x : Spec.Media) : dMedia s x = chars s (Spec.Digest.media x) := by
  cases x <;> simp [dMedia, Spec.Digest.media, chars_cons, chars_append, dStr_eq]

def dOpt (s : Hs) : Option String → Hs
  | some x => dStr (chr s '+') x
  | none => chr s '-'

theorem dOpt_eq (s : Hs) (o : Option String) : dOpt s o = chars s (Spec.Digest.opt o) := by
  cases o <;> simp [dOpt, Spec.Digest.opt, chars_cons, chars_nil, dStr_eq]

def dResultItem (s : Hs) : Spec.ResultItem → Hs
  | .text x => dStr (chr s 'T') x
  | .image i => dMedia (chr s 'I') i
  | .json v => dJson (chr s 'J') v

theorem dResultItem_eq (s : Hs) (x : Spec.ResultItem) :
    dResultItem s x = chars s (Spec.Digest.resultItem x) := by
  cases x <;> simp [dResultItem, Spec.Digest.resultItem, chars_cons, dStr_eq, dMedia_eq, dJson_eq]

def dCommon (s : Hs) : Spec.Common → Hs
  | .text x => dStr (chr s 'T') x
  | .image i => dMedia (chr s 'I') i
  | .file m n => dOpt (dMedia (chr s 'F') m) n
  | .toolCall id n a => dMembers (dStr (dStr (chr s 'C') id) n) a
  | .toolResult id cs e => dBool (dList dResultItem (dStr (chr s 'R') id) cs) e
  | .reasoning x => dStr (chr s 'H') x
  | .artifact => chr s 'A'

theorem dCommon_eq (s : Hs) (x : Spec.Common) : dCommon s x = chars s (Spec.Digest.common x) := by
  cases x <;> simp [dCommon, Spec.Digest.common, chars_cons, chars_append, chars_nil, dStr_eq,
    dMedia_eq, dOpt_eq, dMembers_eq, dBool_eq, dList_eq dResultItem Spec.Digest.resultItem dResultItem_eq]

def dSealed (s : Hs) : Option Spec.Sealed → Hs
  | none => chr s '-'
  | some x => dStr (chr s '+') x.payload

theorem dSealed_eq (s : Hs) (o : Option Spec.Sealed) : dSealed s o = chars s (Spec.Digest.sealed o) := by
  cases o <;> simp [dSealed, Spec.Digest.sealed, chars_cons, chars_nil, dStr_eq]

def dPart (s : Hs) (p : Spec.Part) : Hs := dSealed (dCommon s p.common) p.sealed

theorem dPart_eq (s : Hs) (p : Spec.Part) : dPart s p = chars s (Spec.Digest.part p) := by
  simp [dPart, Spec.Digest.part, chars_append, dCommon_eq, dSealed_eq]

def dRole (s : Hs) : Spec.Role → Hs
  | .user => chr s 'U'
  | .assistant => chr s 'M'
  | .system none => chr (chr s 'S') '-'
  | .system (some .nextUserMessage) => chr (chr s 'S') 'n'

theorem dRole_eq (s : Hs) (r : Spec.Role) : dRole s r = chars s (Spec.Digest.role r) := by
  rcases r with _ | _ | _ | ⟨⟨⟩⟩ <;> rfl

def dTurn (s : Hs) (t : Spec.Turn) : Hs := dList dPart (dRole s t.role) t.parts

theorem dTurn_eq (s : Hs) (t : Spec.Turn) : dTurn s t = chars s (Spec.Digest.turn t) := by
  simp [dTurn, Spec.Digest.turn, chars_append, dRole_eq, dList_eq dPart Spec.Digest.part dPart_eq]

def dTool (s : Hs) (t : Spec.Tool) : Hs :=
  let s := chars s ((t.strict.map Spec.Digest.bool).getD [])
  dJson (dStr (dStr s t.name) t.description) t.inputSchema

theorem dTool_eq (s : Hs) (t : Spec.Tool) : dTool s t = chars s (Spec.Digest.tool t) := by
  simp [dTool, Spec.Digest.tool, chars_append, dStr_eq, dJson_eq]

/-- The two counted lists are common to both formats. -/
def header (s : Hs) (c : Spec.Conversation) : Hs := dList dTool (dList dPart s c.system) c.tools

theorem header_eq (s : Hs) (c : Spec.Conversation) :
    header s c = chars s (Spec.Digest.list Spec.Digest.part c.system ++ Spec.Digest.list Spec.Digest.tool c.tools) := by
  simp [header, chars_append, dList_eq dPart Spec.Digest.part dPart_eq, dList_eq dTool Spec.Digest.tool dTool_eq]

/-- Append a frame. A system turn can share its fixed-size commitment across many prefixes. -/
def appendFrame (feed : Hs → Spec.Turn → Hs) (t : Spec.Turn) (commit : Thunk String) (s : Hs) : Hs :=
  match t.role with
  | .system _ => dStr (chr s 'S') commit.get
  | _ => feed s t

def frameWith (feed : Hs → Spec.Turn → Hs) (t : Spec.Turn) (s : Hs) : Hs :=
  appendFrame feed t (Thunk.mk fun _ => hex (feed init t)) s

def dFrame (s : Hs) (t : Spec.Turn) : Hs := frameWith dTurn t s

theorem dFrame_eq (s : Hs) (t : Spec.Turn) : dFrame s t = chars s (Spec.Digest.frame t) := by
  cases hr : t.role <;>
    simp only [dFrame, frameWith, appendFrame, Thunk.get, Spec.Digest.frame, hr, dStr_eq,
      dTurn_eq, hex_chars, chars_cons]

theorem frames_eq (s : Hs) (ts : List Spec.Turn) :
    ts.foldl dFrame s = chars s (ts.flatMap Spec.Digest.frame) := by
  induction ts generalizing s with
  | nil => rfl
  | cons t ts ih => rw [List.foldl_cons, ih, dFrame_eq, List.flatMap_cons, chars_append]

/-- The state after the version, system prompt and tools: shared by every prefix. -/
def head (c : Spec.Conversation) : Hs := header (chars init Spec.Digest.version) c

/-- Terminate and finalize a snapshot, not the state used to extend the history. -/
def close (s : Hs) : String := "v2:" ++ hex (chr s '.')

theorem close_eq (c : Spec.Conversation) (ts : List Spec.Turn) :
    close (ts.foldl dFrame (head c)) = Spec.prefixHash { c with turns := ts } ts.length := by
  have dot (s : Hs) : chr s '.' = chars s ['.'] := rfl
  simp only [close, dot, frames_eq, head, header_eq, ← chars_append, hex_chars, Spec.prefixHash,
    Spec.prefixDigest, List.take_length, List.append_assoc]

/-- `Spec.prefixHash c k` from the shared header. -/
def hashFrom (c : Spec.Conversation) (hd : Hs) (k : Nat) : String :=
  close ((c.turns.take k).foldl dFrame hd)

def hashDigest (c : Spec.Conversation) (k : Nat) : String := hashFrom c (head c) k

theorem hashDigest_eq (c : Spec.Conversation) (k : Nat) : hashDigest c k = Spec.prefixHash c k := by
  simp only [hashDigest, hashFrom, close_eq, Spec.prefixHash, Spec.prefixDigest, List.take_length]

theorem hashFrom_eq (c : Spec.Conversation) (k : Nat) : hashFrom c (head c) k = Spec.prefixHash c k :=
  hashDigest_eq c k

end Impl.Seal
