/-!
# Layer 0 — SHA-256 in pure Lean

A dependency-free FIPS 180-4 SHA-256 so content-addressed unit identifiers can
be recomputed inside Lean and compared byte-for-byte with the offline ingester
(`scripts/ingest.py`, Python `hashlib`).  The round constants are the first 32
bits of the fractional parts of the cube roots of the first 64 primes; the
initial state uses the square roots of the first 8 primes.

Correctness is checked at build time against the FIPS test vectors with
`#guard_msgs`, which fails the build on any mismatch.  These are compiled
evaluations, not kernel proofs; no axiom is added to the environment.

Layer: **L0**.
-/

namespace Scripture.Core.Corpus.SHA256

/-- Round constants `K₀ … K₆₃`. -/
def K : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

/-- Initial hash state `H⁽⁰⁾`. -/
def H0 : Array UInt32 := #[
  0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]

theorem K_size : K.size = 64 := by decide
theorem H0_size : H0.size = 8 := by decide

@[inline] def rotr (x : UInt32) (n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))

/-- Message padding: append `0x80`, zero bytes to 56 mod 64, then the 64-bit
big-endian bit length. -/
def pad (msg : ByteArray) : ByteArray := Id.run do
  let bitLen : UInt64 := (msg.size * 8).toUInt64
  let mut m := msg.push 0x80
  while m.size % 64 != 56 do
    m := m.push 0
  for i in [0:8] do
    m := m.push ((bitLen >>> ((7 - i) * 8).toUInt64).toUInt8)
  return m

/-- Read a big-endian 32-bit word at byte offset `i`. -/
@[inline] def word (b : ByteArray) (i : Nat) : UInt32 :=
  (b.get! i).toUInt32 <<< 24 ||| (b.get! (i+1)).toUInt32 <<< 16 |||
  (b.get! (i+2)).toUInt32 <<< 8 ||| (b.get! (i+3)).toUInt32

/-- Process one 64-byte block starting at offset `off`. -/
def compress (h : Array UInt32) (b : ByteArray) (off : Nat) : Array UInt32 := Id.run do
  let mut w : Array UInt32 := Array.replicate 64 0
  for t in [0:16] do
    w := w.set! t (word b (off + 4 * t))
  for t in [16:64] do
    let s0 := rotr w[t-15]! 7 ^^^ rotr w[t-15]! 18 ^^^ (w[t-15]! >>> 3)
    let s1 := rotr w[t-2]! 17 ^^^ rotr w[t-2]! 19 ^^^ (w[t-2]! >>> 10)
    w := w.set! t (w[t-16]! + s0 + w[t-7]! + s1)
  let mut a := h[0]!
  let mut bb := h[1]!
  let mut c := h[2]!
  let mut d := h[3]!
  let mut e := h[4]!
  let mut f := h[5]!
  let mut g := h[6]!
  let mut hh := h[7]!
  for t in [0:64] do
    let S1 := rotr e 6 ^^^ rotr e 11 ^^^ rotr e 25
    let ch := (e &&& f) ^^^ ((~~~ e) &&& g)
    let t1 := hh + S1 + ch + K[t]! + w[t]!
    let S0 := rotr a 2 ^^^ rotr a 13 ^^^ rotr a 22
    let maj := (a &&& bb) ^^^ (a &&& c) ^^^ (bb &&& c)
    let t2 := S0 + maj
    hh := g
    g := f
    f := e
    e := d + t1
    d := c
    c := bb
    bb := a
    a := t1 + t2
  return #[h[0]! + a, h[1]! + bb, h[2]! + c, h[3]! + d,
           h[4]! + e, h[5]! + f, h[6]! + g, h[7]! + hh]

/-- SHA-256 digest as 32 bytes. -/
def hash (msg : ByteArray) : ByteArray := Id.run do
  let m := pad msg
  let mut h := H0
  for blk in [0:m.size / 64] do
    h := compress h m (64 * blk)
  let mut out := ByteArray.empty
  for x in h do
    out := out.push (x >>> 24).toUInt8
    out := out.push (x >>> 16).toUInt8
    out := out.push (x >>> 8).toUInt8
    out := out.push x.toUInt8
  return out

private def hexDigit (n : UInt8) : Char :=
  if n < 10 then Char.ofNat (48 + n.toNat) else Char.ofNat (87 + n.toNat)

/-- Lower-case hexadecimal rendering. -/
def toHex (b : ByteArray) : String :=
  b.foldl (fun s x => (s.push (hexDigit (x >>> 4))).push (hexDigit (x &&& 0x0f))) ""

/-- Hex digest of a string's UTF-8 encoding. -/
def hexDigest (s : String) : String := toHex (hash s.toUTF8)

/-- The deterministic 64-bit unit identifier: first eight digest bytes, big-endian. -/
def uid64 (s : String) : UInt64 := Id.run do
  let d := hash s.toUTF8
  let mut x : UInt64 := 0
  for i in [0:8] do
    x := (x <<< 8) ||| (d.get! i).toUInt64
  return x

/-! ## FIPS 180-4 test vectors (build fails on mismatch) -/

/-- info: "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855" -/
#guard_msgs in #eval hexDigest ""

/-- info: "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad" -/
#guard_msgs in #eval hexDigest "abc"

/-- info: "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1" -/
#guard_msgs in #eval hexDigest "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"

end Scripture.Core.Corpus.SHA256
