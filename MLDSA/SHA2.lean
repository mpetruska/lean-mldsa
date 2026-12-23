/-!
# SHA-2 (FIPS 180-4)

ML-DSA itself uses only SHAKE. HashML-DSA may pre-hash the message with any
approved hash function, so the six functions of the SHA-2 family are here as well.

FIPS 180-4 describes one algorithm for two word sizes: 32 bits (SHA-224 and
SHA-256) and 64 bits (SHA-384, SHA-512, SHA-512/224 and SHA-512/256). `Family` holds
what depends on the word size, and everything else is shared. Function names
follow RFC 6234 (`bsig0` is the standard's `Σ₀`, `ssig0` its `σ₀`, ...).

As in `MLDSA.Keccak`, the constants are computed from their definitions rather than
typed in: they are bits of the fractional parts of square and cube roots of primes.
-/

namespace MLDSA.SHA2

/-! ## Constants (FIPS 180-4, §4.2 and §5.3) -/

/-- The largest `r` with `r ^ k ≤ x`, found bit by bit from the top. -/
def iroot (k x : Nat) : Nat := Id.run do
  let mut r := 0
  for i in (List.range (x.log2 / k + 1)).reverse do
    if (r + 2 ^ i) ^ k ≤ x then r := r + 2 ^ i
  return r

/-- The first 80 primes, by trial division. -/
def primes : Array Nat :=
  ((List.range 410).filter fun m => m ≥ 2 && (List.range' 2 (m - 2)).all (m % · != 0)).toArray.extract 0 80

/-- The first `w` bits of the fractional part of the `k`-th root of `p`:
`⌊frac(p^(1/k)) · 2^w⌋ = ⌊(p · 2^(k·w))^(1/k)⌋ mod 2^w`. -/
def rootBits (k w p : Nat) : Nat := iroot k (p * 2 ^ (k * w)) % 2 ^ w

/-! ## The two word sizes -/

/-- What distinguishes the 32-bit from the 64-bit half of the SHA-2 family. -/
structure Family (W : Type) where
  /-- Bytes in a word. A block is 16 words, and the padding ends in a 2-word length. -/
  wordBytes : Nat
  ofNat     : Nat → W
  toNat     : W → Nat
  /-- The round constants, one for each round. -/
  K         : Array W
  bsig0     : W → W
  bsig1     : W → W
  ssig0     : W → W
  ssig1     : W → W

def rotr32 (x n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))
def rotr64 (x n : UInt64) : UInt64 := (x >>> n) ||| (x <<< (64 - n))

/-- SHA-224 and SHA-256: 32-bit words, 64 rounds (§4.1.2 and §4.2.2). -/
def words32 : Family UInt32 where
  wordBytes := 4
  ofNat     := Nat.toUInt32
  toNat     := UInt32.toNat
  K         := (primes.extract 0 64).map fun p => (rootBits 3 32 p).toUInt32
  bsig0 x   := rotr32 x 2 ^^^ rotr32 x 13 ^^^ rotr32 x 22
  bsig1 x   := rotr32 x 6 ^^^ rotr32 x 11 ^^^ rotr32 x 25
  ssig0 x   := rotr32 x 7 ^^^ rotr32 x 18 ^^^ (x >>> 3)
  ssig1 x   := rotr32 x 17 ^^^ rotr32 x 19 ^^^ (x >>> 10)

/-- SHA-384, SHA-512 and SHA-512/t: 64-bit words, 80 rounds (§4.1.3 and §4.2.3). -/
def words64 : Family UInt64 where
  wordBytes := 8
  ofNat     := Nat.toUInt64
  toNat     := UInt64.toNat
  K         := primes.map fun p => (rootBits 3 64 p).toUInt64
  bsig0 x   := rotr64 x 28 ^^^ rotr64 x 34 ^^^ rotr64 x 39
  bsig1 x   := rotr64 x 14 ^^^ rotr64 x 18 ^^^ rotr64 x 41
  ssig0 x   := rotr64 x 1 ^^^ rotr64 x 8 ^^^ (x >>> 7)
  ssig1 x   := rotr64 x 19 ^^^ rotr64 x 61 ^^^ (x >>> 6)

/-! ## The algorithm (FIPS 180-4, §5 and §6) -/

section
variable {W : Type} [Inhabited W] [Add W] [AndOp W] [XorOp W] [Complement W]

def ch (x y z : W) : W := (x &&& y) ^^^ (~~~x &&& z)
def maj (x y z : W) : W := (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

/-- Padding (§5.1): append `0x80`, zeros, and the message length in bits as a
two-word big-endian integer, to a multiple of 16 words. -/
def pad (wordBytes : Nat) (msg : ByteArray) : ByteArray := Id.run do
  let mut b := msg.push 0x80
  while b.size % (16 * wordBytes) != 14 * wordBytes do
    b := b.push 0
  for i in (List.range (2 * wordBytes)).reverse do
    b := b.push (8 * msg.size / 256 ^ i).toUInt8
  return b

/-- The big-endian word at byte offset `off`. -/
def word (f : Family W) (b : ByteArray) (off : Nat) : W :=
  f.ofNat ((List.range f.wordBytes).foldl (fun acc i => 256 * acc + b[off + i]!.toNat) 0)

/-- Process the block of `msg` at byte offset `off` (§6.2.2 and §6.4.2). -/
@[specialize] def compress (f : Family W) (H : Array W) (msg : ByteArray) (off : Nat) : Array W := Id.run do
  let mut w : Array W := #[]                              -- 1: the message schedule
  for t in [0:16] do
    w := w.push (word f msg (off + f.wordBytes * t))
  for t in [16:f.K.size] do
    w := w.push (f.ssig1 w[t - 2]! + w[t - 7]! + f.ssig0 w[t - 15]! + w[t - 16]!)
  let mut (a, b, c, d) := (H[0]!, H[1]!, H[2]!, H[3]!)    -- 2: the working variables
  let mut (e, f', g, h) := (H[4]!, H[5]!, H[6]!, H[7]!)
  for t in [0:f.K.size] do                                -- 3: the rounds
    let T₁ := h + f.bsig1 e + ch e f' g + f.K[t]! + w[t]!
    let T₂ := f.bsig0 a + maj a b c
    (e, f', g, h) := (d + T₁, e, f', g)
    (a, b, c, d) := (T₁ + T₂, a, b, c)
  return Array.zipWith (· + ·) H #[a, b, c, d, e, f', g, h]   -- 4: the next hash value

/-- Hash `msg` starting from the initial value `H0`, keeping the first `len` bytes. -/
@[specialize] def hash (f : Family W) (H0 : Array W) (len : Nat) (msg : ByteArray) : ByteArray := Id.run do
  let b := pad f.wordBytes msg
  let blockBytes := 16 * f.wordBytes
  let mut H := H0
  for i in [0:b.size / blockBytes] do
    H := compress f H b (blockBytes * i)
  let mut out := ByteArray.empty
  for x in H do
    for i in (List.range f.wordBytes).reverse do
      out := out.push (f.toNat x / 256 ^ i).toUInt8
  return out.extract 0 len

end

/-! ## Initial hash values (FIPS 180-4, §5.3) -/

/-- SHA-256: 32 bits of the square roots of the first 8 primes. -/
def iv256 : Array UInt32 := (primes.extract 0 8).map fun p => (rootBits 2 32 p).toUInt32

/-- SHA-512: 64 bits of the square roots of the first 8 primes. -/
def iv512 : Array UInt64 := (primes.extract 0 8).map fun p => (rootBits 2 64 p).toUInt64

/-- SHA-384: 64 bits of the square roots of the 9th to 16th primes. -/
def iv384 : Array UInt64 := (primes.extract 8 16).map fun p => (rootBits 2 64 p).toUInt64

/-- SHA-224: the *second* 32 bits of the square roots of the 9th to 16th primes,
i.e. the low halves of the words of SHA-384's initial value. -/
def iv224 : Array UInt32 := iv384.map UInt64.toUInt32

/-- SHA-512/t (§5.3.6): the SHA-512 hash of the string `"SHA-512/t"`, computed from
an initial value whose words are XORed with `a5a5a5a5a5a5a5a5`. -/
def iv512t (t : Nat) : Array UInt64 :=
  let digest := hash words64 (iv512.map (· ^^^ 0xa5a5a5a5a5a5a5a5)) 64 s!"SHA-512/{t}".toUTF8
  (Array.range 8).map fun i => word words64 digest (8 * i)

def iv512_224 : Array UInt64 := iv512t 224
def iv512_256 : Array UInt64 := iv512t 256

/-! ## The six functions -/

/-- `SHA-224(m)`, 28 bytes. -/
def sha224 : ByteArray → ByteArray := hash words32 iv224 28

/-- `SHA-256(m)`, 32 bytes. -/
def sha256 : ByteArray → ByteArray := hash words32 iv256 32

/-- `SHA-384(m)`, 48 bytes. -/
def sha384 : ByteArray → ByteArray := hash words64 iv384 48

/-- `SHA-512(m)`, 64 bytes. -/
def sha512 : ByteArray → ByteArray := hash words64 iv512 64

/-- `SHA-512/224(m)`, 28 bytes. -/
def sha512_224 : ByteArray → ByteArray := hash words64 iv512_224 28

/-- `SHA-512/256(m)`, 32 bytes. -/
def sha512_256 : ByteArray → ByteArray := hash words64 iv512_256 32

end MLDSA.SHA2
