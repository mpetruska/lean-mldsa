/-!
# SHA-3 and SHAKE (FIPS 202)

A straightforward implementation of the Keccak-f[1600] permutation and the
sponge construction, giving SHAKE128 and SHAKE256, which ML-DSA is built on, and
SHA3-224, SHA3-256, SHA3-384 and SHA3-512, which HashML-DSA can pre-hash with.
This is the Keccak of the sibling project lean-mlkem, with two more functions.

The 1600-bit state is stored as 25 lanes of 64 bits; lane `(x, y)` lives at
index `x + 5·y`, and bit `z` of a lane is bit `z` of the `UInt64`
(FIPS 202, §3.1.2 with the usual little-endian byte order).

The rotation offsets of `ρ` and the round constants of `ι` are *computed*
from their definitions in FIPS 202 (Algorithms 2 and 5) rather than copied
from a table.
-/

namespace MLDSA.Keccak

/-- The Keccak state: 25 lanes of 64 bits. -/
abbrev State := Array UInt64

/-- Index of lane `(x, y)` in the state array. -/
@[inline] def idx (x y : Nat) : Nat := x + 5 * y

/-- Rotate a 64-bit lane left by `r` bits. -/
@[inline] def rotl (a : UInt64) (r : Nat) : UInt64 :=
  let r := r % 64
  (a <<< r.toUInt64) ||| (a >>> (64 - r).toUInt64)

/-- The all-zero state. -/
def State.zero : State := Array.replicate 25 0

/-! ## The five step mappings (FIPS 202, §3.2) -/

/-- θ (FIPS 202, Algorithm 1): XOR each bit with the parities of two nearby columns. -/
def theta (A : State) : State := Id.run do
  -- C[x] = A[x,0] ⊕ A[x,1] ⊕ A[x,2] ⊕ A[x,3] ⊕ A[x,4]
  let mut C : Array UInt64 := Array.replicate 5 0
  for x in [0:5] do
    C := C.set! x (A[idx x 0]! ^^^ A[idx x 1]! ^^^ A[idx x 2]! ^^^ A[idx x 3]! ^^^ A[idx x 4]!)
  -- D[x] = C[x-1] ⊕ rot(C[x+1], 1)
  let mut D : Array UInt64 := Array.replicate 5 0
  for x in [0:5] do
    D := D.set! x (C[(x + 4) % 5]! ^^^ rotl C[(x + 1) % 5]! 1)
  -- A'[x,y] = A[x,y] ⊕ D[x]
  let mut A' := A
  for x in [0:5] do
    for y in [0:5] do
      A' := A'.set! (idx x y) (A[idx x y]! ^^^ D[x]!)
  return A'

/-- The rotation offsets of ρ, computed as in FIPS 202, Algorithm 2:
starting from `(x, y) = (1, 0)`, lane number `t` is rotated by `(t+1)(t+2)/2`
and the position advances by `(x, y) ← (y, (2x + 3y) mod 5)`. -/
def rhoOffsets : Array Nat := Id.run do
  let mut off := Array.replicate 25 0
  let mut x := 1
  let mut y := 0
  for t in [0:24] do
    off := off.set! (idx x y) (((t + 1) * (t + 2) / 2) % 64)
    (x, y) := (y, (2 * x + 3 * y) % 5)
  return off

/-- ρ (FIPS 202, Algorithm 2): rotate each lane by its offset. -/
def rho (A : State) : State := Id.run do
  let mut A' := A
  for i in [0:25] do
    A' := A'.set! i (rotl A[i]! rhoOffsets[i]!)
  return A'

/-- π (FIPS 202, Algorithm 3): `A'[x, y] = A[(x + 3y) mod 5, x]`. -/
def pi (A : State) : State := Id.run do
  let mut A' := A
  for x in [0:5] do
    for y in [0:5] do
      A' := A'.set! (idx x y) A[idx ((x + 3 * y) % 5) x]!
  return A'

/-- χ (FIPS 202, Algorithm 4): `A'[x,y] = A[x,y] ⊕ (¬A[x+1,y] ∧ A[x+2,y])`. -/
def chi (A : State) : State := Id.run do
  let mut A' := A
  for x in [0:5] do
    for y in [0:5] do
      A' := A'.set! (idx x y)
        (A[idx x y]! ^^^ ((~~~ A[idx ((x + 1) % 5) y]!) &&& A[idx ((x + 2) % 5) y]!))
  return A'

/-- The bit `rc(t)` produced by the degree-8 LFSR of FIPS 202, Algorithm 5. -/
def rc (t : Nat) : Bool := Id.run do
  if t % 255 = 0 then return true
  -- R = 10000000, as an array of bits R[0..7]
  let mut R : Array Bool := #[true, false, false, false, false, false, false, false]
  for _ in [1:t % 255 + 1] do
    R := #[false] ++ R                 -- R = 0 ‖ R  (9 bits)
    R := R.set! 0 (R[0]! ^^ R[8]!)
    R := R.set! 4 (R[4]! ^^ R[8]!)
    R := R.set! 5 (R[5]! ^^ R[8]!)
    R := R.set! 6 (R[6]! ^^ R[8]!)
    R := R.extract 0 8                 -- R = Trunc₈(R)
  return R[0]!

/-- The round constant `RC` for round `ir` (FIPS 202, Algorithm 6, steps 2–3):
bit `2^j − 1` of the lane is `rc(j + 7·ir)` for `j = 0, …, 6`. -/
def roundConstant (ir : Nat) : UInt64 := Id.run do
  let mut RC : UInt64 := 0
  for j in [0:7] do
    if rc (j + 7 * ir) then
      RC := RC ||| ((1 : UInt64) <<< (2 ^ j - 1).toUInt64)
  return RC

/-- The 24 round constants of Keccak-f[1600]. -/
def roundConstants : Array UInt64 := (Array.range 24).map roundConstant

/-- ι (FIPS 202, Algorithm 6): XOR the round constant into lane `(0, 0)`. -/
def iota (A : State) (ir : Nat) : State :=
  A.set! 0 (A[0]! ^^^ roundConstants[ir]!)

/-- Keccak-p[1600, 24] = Keccak-f[1600] (FIPS 202, Algorithm 7). -/
def keccakF (A : State) : State := Id.run do
  let mut A := A
  for ir in [0:24] do
    A := iota (chi (pi (rho (theta A)))) ir
  return A

/-! ## The sponge construction (FIPS 202, §4 and §5.1)

The sponge processes input one byte at a time. Byte `i` of the rate portion
of the state is byte `i % 8` (little-endian) of lane `i / 8`. -/

/-- XOR a byte into position `i` of the state. -/
def xorByte (A : State) (i : Nat) (b : UInt8) : State :=
  A.set! (i / 8) (A[i / 8]! ^^^ (b.toUInt64 <<< (8 * (i % 8)).toUInt64))

/-- Read the byte at position `i` of the state. -/
def getByte (A : State) (i : Nat) : UInt8 :=
  (A[i / 8]! >>> (8 * (i % 8)).toUInt64).toUInt8

/-- An incremental sponge: absorb any number of times, then squeeze any number
of times. This is the `Init` / `Absorb` / `Squeeze` interface of FIPS 204, §3.7. -/
structure Sponge where
  /-- The 1600-bit Keccak state. -/
  state     : State
  /-- The rate `r` in bytes (e.g. 136 for SHA3-256 and SHAKE256, 168 for SHAKE128). -/
  rate      : Nat
  /-- Domain-separation suffix together with the first bit of `pad10*1`:
  `0x06` for SHA3 (suffix `01`), `0x1F` for SHAKE (suffix `1111`). -/
  suffix    : UInt8
  /-- Current byte position inside the rate block. -/
  pos       : Nat
  /-- Have we finished absorbing (padded) and started squeezing? -/
  squeezing : Bool

namespace Sponge

/-- A fresh sponge with the given rate (bytes) and domain-separation suffix. -/
def init (rate : Nat) (suffix : UInt8) : Sponge :=
  { state := State.zero
  , rate
  , suffix
  , pos := 0
  , squeezing := false
  }

/-- Absorb one byte; when a full block of `rate` bytes has been absorbed, permute. -/
def absorbByte (s : Sponge) (b : UInt8) : Sponge :=
  let state := xorByte s.state s.pos b
  if s.pos + 1 = s.rate then
    { s with state := keccakF state, pos := 0 }
  else
    { s with state, pos := s.pos + 1 }

/-- Absorb a byte string. Must not be called after squeezing has started. -/
def absorb (s : Sponge) (data : ByteArray) : Sponge :=
  data.foldl absorbByte s

/-- Apply the padding `suffix ‖ 10*1` and switch to the squeezing phase. -/
def finalize (s : Sponge) : Sponge :=
  let state := xorByte s.state s.pos s.suffix
  let state := xorByte state (s.rate - 1) 0x80
  { s with state := keccakF state, pos := 0, squeezing := true }

/-- Squeeze `len` output bytes, returning the updated sponge so that further
bytes can be squeezed later. -/
def squeeze (s : Sponge) (len : Nat) : Sponge × ByteArray := Id.run do
  let mut s := if s.squeezing then s else s.finalize
  let mut out := ByteArray.emptyWithCapacity len
  for _ in [0:len] do
    if s.pos = s.rate then
      s := { s with state := keccakF s.state, pos := 0 }
    out := out.push (getByte s.state s.pos)
    s := { s with pos := s.pos + 1 }
  return (s, out)

end Sponge

/-! ## The SHA-3 functions (FIPS 202, §6) -/

/-- SHA3-224: rate 144 bytes, 28-byte digest. -/
def sha3_224 (m : ByteArray) : ByteArray :=
  ((Sponge.init 144 0x06).absorb m |>.squeeze 28).2

/-- SHA3-256: rate 136 bytes, 32-byte digest. -/
def sha3_256 (m : ByteArray) : ByteArray :=
  ((Sponge.init 136 0x06).absorb m |>.squeeze 32).2

/-- SHA3-384: rate 104 bytes, 48-byte digest. -/
def sha3_384 (m : ByteArray) : ByteArray :=
  ((Sponge.init 104 0x06).absorb m |>.squeeze 48).2

/-- SHA3-512: rate 72 bytes, 64-byte digest. -/
def sha3_512 (m : ByteArray) : ByteArray :=
  ((Sponge.init 72 0x06).absorb m |>.squeeze 64).2

/-- SHAKE128 with `len` bytes of output: rate 168 bytes. -/
def shake128 (m : ByteArray) (len : Nat) : ByteArray :=
  ((Sponge.init 168 0x1F).absorb m |>.squeeze len).2

/-- SHAKE256 with `len` bytes of output: rate 136 bytes. -/
def shake256 (m : ByteArray) (len : Nat) : ByteArray :=
  ((Sponge.init 136 0x1F).absorb m |>.squeeze len).2

end MLDSA.Keccak
