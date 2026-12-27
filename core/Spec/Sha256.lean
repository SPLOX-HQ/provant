/-
SHA-256 (FIPS 180-4, https://csrc.nist.gov/pubs/fips/180-4/upd1/final), the fixed-size hash a seal's
prefix binding is. It is a trusted primitive: that it is collision-resistant is assumed, not proved
(docs/SPEC.md, "Trusted"). It is written here as the standard says, over natural numbers (bytes
0..255, words 0..2^32-1), so that it can be evaluated by the kernel.
-/
namespace Spec.Sha256

def mod32 : Nat := 4294967296

def add (a b : Nat) : Nat := (a + b) % mod32

def rotr (x n : Nat) : Nat := (x >>> n) ||| ((x <<< (32 - n)) % mod32)

def notw (x : Nat) : Nat := mod32 - 1 - x

/-- The round constants. -/
def k : List Nat :=
  [0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
   0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
   0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
   0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
   0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
   0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
   0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
   0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

/-- The initial hash value. -/
def h0 : List Nat :=
  [0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]

/-- `n` as `len` bytes, most significant first. -/
def bytesBE (len n : Nat) : List Nat :=
  (List.range len).reverse.map fun i => (n >>> (8 * i)) % 256

/-- The message padded: a 1 bit, zeros, its length in bits as 8 bytes; a multiple of 64 bytes. -/
def pad (m : List Nat) : List Nat :=
  m ++ [0x80] ++ List.replicate ((119 - m.length % 64) % 64) 0 ++ bytesBE 8 (8 * m.length)

/-- Bytes in groups of `n`; `fuel` bounds the groups. -/
def groups (n : Nat) : (fuel : Nat) → List Nat → List (List Nat)
  | 0, _ => []
  | f + 1, l => if l = [] then [] else l.take n :: groups n f (l.drop n)

def word (b : List Nat) : Nat := b.foldl (fun acc x => acc * 256 + x) 0

/-- The message schedule: the 16 words of the block, extended to 64. -/
def schedule (w : List Nat) : (fuel : Nat) → List Nat
  | 0 => w
  | f + 1 =>
    let n := w.length
    let x15 := w.getD (n - 15) 0
    let x2 := w.getD (n - 2) 0
    let s0 := rotr x15 7 ^^^ rotr x15 18 ^^^ (x15 >>> 3)
    let s1 := rotr x2 17 ^^^ rotr x2 19 ^^^ (x2 >>> 10)
    schedule (w ++ [add (add (add (w.getD (n - 16) 0) s0) (w.getD (n - 7) 0)) s1]) f

/-- One round on the working variables `[a, b, c, d, e, f, g, h]`. -/
def round (v : List Nat) (kw : Nat × Nat) : List Nat :=
  let a := v.getD 0 0; let b := v.getD 1 0; let c := v.getD 2 0; let d := v.getD 3 0
  let e := v.getD 4 0; let f := v.getD 5 0; let g := v.getD 6 0; let h := v.getD 7 0
  let s1 := rotr e 6 ^^^ rotr e 11 ^^^ rotr e 25
  let ch := (e &&& f) ^^^ (notw e &&& g)
  let t1 := add (add (add (add h s1) ch) kw.1) kw.2
  let s0 := rotr a 2 ^^^ rotr a 13 ^^^ rotr a 22
  let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
  [add t1 (add s0 maj), a, b, c, add d t1, e, f, g]

/-- The hash value after one 64-byte block. -/
def compress (hv : List Nat) (block : List Nat) : List Nat :=
  let w := schedule ((groups 4 16 block).map word) 48
  let v := (k.zip w).foldl round hv
  (hv.zip v).map fun (x, y) => add x y

/-- SHA-256 of a byte string: 32 bytes. -/
def digest (m : List Nat) : List Nat :=
  let p := pad m
  ((groups 64 p.length p).foldl compress h0).flatMap (bytesBE 4)

def hexDigit (n : Nat) : Char := "0123456789abcdef".toList.getD n '0'

/-- Bytes as lowercase hex, two characters each. -/
def hex (bs : List Nat) : String := String.ofList (bs.flatMap fun b => [hexDigit (b / 16), hexDigit (b % 16)])

/-- The UTF-8 bytes of a character (RFC 3629). -/
def utf8 (c : Char) : List Nat :=
  let n := c.toNat
  if n < 0x80 then [n]
  else if n < 0x800 then [0xC0 + n / 64, 0x80 + n % 64]
  else if n < 0x10000 then [0xE0 + n / 4096, 0x80 + n / 64 % 64, 0x80 + n % 64]
  else [0xF0 + n / 262144, 0x80 + n / 4096 % 64, 0x80 + n / 64 % 64, 0x80 + n % 64]

/-- SHA-256 of the UTF-8 encoding of a text, as 64 lowercase hex characters. -/
def ofChars (cs : List Char) : String := hex (digest (cs.flatMap utf8))

end Spec.Sha256
