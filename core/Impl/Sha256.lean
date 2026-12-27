import Spec.Sha256
/-
Impl.Sha256: SHA-256 on UInt32 words. The rounds work on a state of eight UInt32 values, the
message schedule is an Array of 64 UInt32 words, and every word operation (add, rotr, not, xor,
and, shift) is the UInt32 machine operation.

Contract (`ofChars_eq`): `Impl.Sha256.ofChars cs = Spec.Sha256.ofChars cs` for every text. It is
proved step by step: each UInt32 operation is the Nat operation of the specification mod 2^32, so
a round, the schedule, a compression and the digest give the same numbers.
-/
namespace Impl.Sha256

open Spec.Sha256 (mod32)

/-- The eight working variables. -/
structure St where
  a : UInt32
  b : UInt32
  c : UInt32
  d : UInt32
  e : UInt32
  f : UInt32
  g : UInt32
  h : UInt32

def St.toNats (s : St) : List Nat :=
  [s.a.toNat, s.b.toNat, s.c.toNat, s.d.toNat, s.e.toNat, s.f.toNat, s.g.toNat, s.h.toNat]

@[inline] def rotr (x : UInt32) (n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))

@[inline] def round (v : St) (k w : UInt32) : St :=
  let s1 := rotr v.e 6 ^^^ rotr v.e 11 ^^^ rotr v.e 25
  let ch := (v.e &&& v.f) ^^^ (~~~v.e &&& v.g)
  let t1 := v.h + s1 + ch + k + w
  let s0 := rotr v.a 2 ^^^ rotr v.a 13 ^^^ rotr v.a 22
  let maj := (v.a &&& v.b) ^^^ (v.a &&& v.c) ^^^ (v.b &&& v.c)
  ⟨t1 + (s0 + maj), v.a, v.b, v.c, v.d + t1, v.e, v.f, v.g⟩

@[inline] def next (w : Array UInt32) : UInt32 :=
  let n := w.size
  let x15 := w.getD (n - 15) 0
  let x2 := w.getD (n - 2) 0
  let s0 := rotr x15 7 ^^^ rotr x15 18 ^^^ (x15 >>> 3)
  let s1 := rotr x2 17 ^^^ rotr x2 19 ^^^ (x2 >>> 10)
  w.getD (n - 16) 0 + s0 + w.getD (n - 7) 0 + s1

def schedule (w : Array UInt32) : Nat → Array UInt32
  | 0 => w
  | f + 1 => schedule (w.push (next w)) f

def kw : List UInt32 := Spec.Sha256.k.map UInt32.ofNat

def h0 : St :=
  ⟨0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19⟩

def rounds : List UInt32 → List UInt32 → St → St
  | k :: ks, w :: ws, v => rounds ks ws (round v k w)
  | _, _, v => v

def words (block : List Nat) : Array UInt32 :=
  ((Spec.Sha256.groups 4 16 block).map fun g => UInt32.ofNat (Spec.Sha256.word g)).toArray

def compress (hv : St) (block : List Nat) : St :=
  let w := schedule (words block) 48
  let v := rounds kw w.toList hv
  ⟨hv.a + v.a, hv.b + v.b, hv.c + v.c, hv.d + v.d, hv.e + v.e, hv.f + v.f, hv.g + v.g, hv.h + v.h⟩

def digest (m : List Nat) : List Nat :=
  let p := Spec.Sha256.pad m
  ((Spec.Sha256.groups 64 p.length p).foldl compress h0).toNats.flatMap (Spec.Sha256.bytesBE 4)

def ofChars (cs : List Char) : String :=
  Spec.Sha256.hex (digest (cs.flatMap Spec.Sha256.utf8))

/-! ## Each word operation is the specification's, mod 2^32 -/

theorem mod32_eq : mod32 = 2 ^ 32 := rfl

theorem toNat_add (a b : UInt32) : (a + b).toNat = Spec.Sha256.add a.toNat b.toNat := by
  simp [Spec.Sha256.add, mod32_eq]

theorem toNat_not (a : UInt32) : (~~~a).toNat = Spec.Sha256.notw a.toNat := by
  simp [Spec.Sha256.notw, mod32_eq, UInt32.size]

theorem toNat_rotr (x n : UInt32) (h0 : 0 < n.toNat) (h : n.toNat < 32) :
    (rotr x n).toNat = Spec.Sha256.rotr x.toNat n.toNat := by
  have h2 : (32 - n).toNat = 32 - n.toNat := by
    rw [UInt32.toNat_sub_of_le] <;> simp [UInt32.le_iff_toNat_le] <;> omega
  simp only [rotr, UInt32.toNat_or, UInt32.toNat_shiftRight, UInt32.toNat_shiftLeft, h2,
    Spec.Sha256.rotr, mod32_eq]
  rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega : 32 - n.toNat < 32)]

theorem toNat_rotr' (x n : UInt32) (m : Nat) (hm : n.toNat = m) (h0 : 0 < m) (h : m < 32) :
    (rotr x n).toNat = Spec.Sha256.rotr x.toNat m := by
  subst hm; exact toNat_rotr x n h0 h

/-! ## A round, the schedule, a compression, the digest -/
theorem round_eq (v : St) (k w : UInt32) :
    Spec.Sha256.round v.toNats (k.toNat, w.toNat) = (round v k w).toNats := by
  simp only [Spec.Sha256.round, St.toNats, round, List.getD_cons_zero, List.getD_cons_succ,
    toNat_add, toNat_not, UInt32.toNat_xor, UInt32.toNat_and,
    toNat_rotr' _ 6 6 rfl (by decide) (by decide), toNat_rotr' _ 11 11 rfl (by decide) (by decide),
    toNat_rotr' _ 25 25 rfl (by decide) (by decide), toNat_rotr' _ 2 2 rfl (by decide) (by decide),
    toNat_rotr' _ 13 13 rfl (by decide) (by decide), toNat_rotr' _ 22 22 rfl (by decide) (by decide)]

theorem getD_toNat (a : Array UInt32) (i : Nat) :
    (a.getD i 0).toNat = (a.toList.map UInt32.toNat).getD i 0 := by
  simp only [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, List.getElem?_map,
    Array.getElem?_toList]
  cases a[i]? <;> rfl

theorem next_eq (a : Array UInt32) :
    (next a).toNat =
      (let w := a.toList.map UInt32.toNat
       let n := w.length
       let x15 := w.getD (n - 15) 0
       let x2 := w.getD (n - 2) 0
       let s0 := Spec.Sha256.rotr x15 7 ^^^ Spec.Sha256.rotr x15 18 ^^^ (x15 >>> 3)
       let s1 := Spec.Sha256.rotr x2 17 ^^^ Spec.Sha256.rotr x2 19 ^^^ (x2 >>> 10)
       Spec.Sha256.add (Spec.Sha256.add (Spec.Sha256.add (w.getD (n - 16) 0) s0) (w.getD (n - 7) 0)) s1) := by
  simp only [next, toNat_add, UInt32.toNat_xor, UInt32.toNat_shiftRight, getD_toNat,
    List.length_map, Array.length_toList,
    toNat_rotr' _ 7 7 rfl (by decide) (by decide), toNat_rotr' _ 18 18 rfl (by decide) (by decide),
    toNat_rotr' _ 17 17 rfl (by decide) (by decide), toNat_rotr' _ 19 19 rfl (by decide) (by decide)]
  rfl

theorem schedule_eq (f : Nat) (a : Array UInt32) :
    (schedule a f).toList.map UInt32.toNat = Spec.Sha256.schedule (a.toList.map UInt32.toNat) f := by
  induction f generalizing a with
  | zero => rfl
  | succ f ih =>
    rw [schedule, ih, Spec.Sha256.schedule, Array.toList_push, List.map_append, List.map_cons, List.map_nil, next_eq]

theorem rounds_eq (ks ws : List UInt32) (v : St) :
    ((ks.map UInt32.toNat).zip (ws.map UInt32.toNat)).foldl Spec.Sha256.round v.toNats =
      (rounds ks ws v).toNats := by
  induction ks generalizing ws v with
  | nil => rfl
  | cons k ks ih =>
    cases ws with
    | nil => rfl
    | cons w ws =>
      simp only [List.map_cons, List.zip_cons_cons, List.foldl_cons, rounds]
      rw [← ih, round_eq]

theorem kw_eq : kw.map UInt32.toNat = Spec.Sha256.k := by decide

theorem h0_eq : h0.toNats = Spec.Sha256.h0 := by decide

/-! Bounds: the bytes are bytes, so a word of at most four of them is a 32-bit word. -/

def Bytes (l : List Nat) : Prop := ∀ x ∈ l, x < 256

theorem word_lt (g : List Nat) (hb : Bytes g) (acc : Nat) :
    g.foldl (fun acc x => acc * 256 + x) acc < (acc + 1) * 256 ^ g.length := by
  induction g generalizing acc with
  | nil => simp
  | cons x g ih =>
    simp only [List.foldl_cons, List.length_cons]
    have hx : x < 256 := hb x (by simp)
    have := ih (fun y hy => hb y (by simp [hy])) (acc * 256 + x)
    calc _ < (acc * 256 + x + 1) * 256 ^ g.length := this
      _ ≤ ((acc + 1) * 256) * 256 ^ g.length := Nat.mul_le_mul_right _ (by omega)
      _ = (acc + 1) * 256 ^ (g.length + 1) := by rw [Nat.pow_succ]; simp only [Nat.mul_assoc, Nat.mul_comm 256]

theorem word_lt32 (g : List Nat) (hb : Bytes g) (hl : g.length ≤ 4) :
    Spec.Sha256.word g < 2 ^ 32 := by
  have h := word_lt g hb 0
  have : 256 ^ g.length ≤ 256 ^ 4 := Nat.pow_le_pow_right (by decide) hl
  simp only [Spec.Sha256.word]
  omega

theorem groups_spec (n f : Nat) (l : List Nat) (hb : Bytes l) :
    ∀ g ∈ Spec.Sha256.groups n f l, Bytes g ∧ g.length ≤ n := by
  induction f generalizing l with
  | zero => simp [Spec.Sha256.groups]
  | succ f ih =>
    intro g hg
    simp only [Spec.Sha256.groups] at hg
    split at hg
    · simp at hg
    · simp only [List.mem_cons] at hg
      rcases hg with rfl | hg
      · exact ⟨fun x hx => hb x (List.mem_of_mem_take hx), List.length_take_le _ _⟩
      · exact ih _ (fun x hx => hb x (List.mem_of_mem_drop hx)) g hg

theorem words_eq (block : List Nat) (hb : Bytes block) :
    (words block).toList.map UInt32.toNat = (Spec.Sha256.groups 4 16 block).map Spec.Sha256.word := by
  simp only [words, List.map_map]
  apply List.map_congr_left
  intro g hg
  have := groups_spec 4 16 block hb g hg
  simp only [Function.comp, UInt32.toNat_ofNat']
  exact Nat.mod_eq_of_lt (word_lt32 g this.1 this.2)

theorem compress_eq (hv : St) (block : List Nat) (hb : Bytes block) :
    Spec.Sha256.compress hv.toNats block = (compress hv block).toNats := by
  simp only [Spec.Sha256.compress]
  rw [← words_eq block hb, ← schedule_eq, ← kw_eq, rounds_eq]
  simp [St.toNats, compress, Spec.Sha256.add, mod32_eq]

/-! ## Bytes and the digest -/

theorem utf8_bytes (c : Char) : Bytes (Spec.Sha256.utf8 c) := by
  have hc : c.toNat < 0x110000 := by
    have := c.valid
    simp only [Char.toNat, UInt32.isValidChar, Nat.isValidChar] at this ⊢
    omega
  intro x hx
  simp only [Spec.Sha256.utf8] at hx
  split at hx
  · simp at hx; omega
  · split at hx
    · simp at hx; omega
    · split at hx
      · simp at hx; omega
      · simp at hx; omega

theorem flat_bytes (cs : List Char) : Bytes (cs.flatMap Spec.Sha256.utf8) := by
  intro x hx
  simp only [List.mem_flatMap] at hx
  obtain ⟨c, _, hx⟩ := hx
  exact utf8_bytes c x hx

theorem pad_bytes (m : List Nat) (hm : Bytes m) : Bytes (Spec.Sha256.pad m) := by
  intro x hx
  simp only [Spec.Sha256.pad, Spec.Sha256.bytesBE, List.mem_append, List.mem_cons,
    List.mem_replicate, List.mem_map] at hx
  rcases hx with ((hx | hx) | hx) | hx
  · exact hm x hx
  · simp at hx; omega
  · omega
  · obtain ⟨i, _, rfl⟩ := hx; exact Nat.mod_lt _ (by decide)

theorem fold_eq (bs : List (List Nat)) (hb : ∀ b ∈ bs, Bytes b) (v : St) :
    bs.foldl Spec.Sha256.compress v.toNats = (bs.foldl compress v).toNats := by
  induction bs generalizing v with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.foldl_cons]
    rw [compress_eq v b (hb b (by simp)), ih (fun b' h => hb b' (by simp [h]))]

theorem digest_eq (m : List Nat) (hm : Bytes m) : digest m = Spec.Sha256.digest m := by
  simp only [digest, Spec.Sha256.digest]
  rw [← h0_eq, fold_eq]
  intro b hb
  exact (groups_spec 64 _ _ (pad_bytes m hm) b hb).1

theorem ofChars_eq (cs : List Char) : ofChars cs = Spec.Sha256.ofChars cs := by
  simp only [ofChars, Spec.Sha256.ofChars, digest_eq _ (flat_bytes cs)]
end Impl.Sha256
