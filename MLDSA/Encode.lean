import MLDSA.Poly

/-!
# Conversion between data types (FIPS 204, §7.1)

* `integerToBits`, `bitsToInteger`, `integerToBytes` - Algorithms 9 to 11.
* `bitsToBytes`, `bytesToBits` - Algorithms 12 and 13.
* `simpleBitPack`, `bitPack`, `simpleBitUnpack`, `bitUnpack` - Algorithms 16 to 19:
  polynomials whose coefficients are in a known range, as byte strings.
* `hintBitPack`, `hintBitUnpack` - Algorithms 20 and 21: the hint `h`.

(Algorithms 14 and 15 turn random bytes into coefficients; they are in `MLDSA.Sample`.)

Bit strings are `Array Bool`. `ByteArray.extract a b` is the slice of bytes
`a, …, b − 1`, and `++` is concatenation `‖`.
-/

namespace MLDSA

/-! ## Integers, bits and bytes -/

/-- **Algorithm 9** `IntegerToBits(x, α)`: the `α` low-order bits of `x`,
least significant first. -/
def integerToBits (x α : Nat) : Array Bool := Id.run do
  let mut x' := x                                         -- 1: x' ← x
  let mut y := Array.replicate α false
  for i in [0:α] do                                       -- 2: for i from 0 to α − 1 do
    y := y.set! i (x' % 2 == 1)                           -- 3:   y[i] ← x' mod 2
    x' := x' / 2                                          -- 4:   x' ← ⌊x'/2⌋
  return y                                                -- 6: return y

/-- **Algorithm 10** `BitsToInteger(y, α)`: the integer whose `α` bits are `y`,
least significant first. -/
def bitsToInteger (y : Array Bool) (α : Nat) : Nat := Id.run do
  let mut x := 0                                          -- 1: x ← 0
  for i in [1:α + 1] do                                   -- 2: for i from 1 to α do
    x := 2 * x + (if y[α - i]! then 1 else 0)             -- 3:   x ← 2x + y[α − i]
  return x                                                -- 5: return x

/-- **Algorithm 11** `IntegerToBytes(x, α)`: the `α` low-order bytes of `x`,
least significant first. -/
def integerToBytes (x α : Nat) : ByteArray := Id.run do
  let mut x' := x                                         -- 1: x' ← x
  let mut y := ByteArray.empty
  for _ in [0:α] do                                       -- 2: for i from 0 to α − 1 do
    y := y.push (x' % 256).toUInt8                        -- 3:   y[i] ← x' mod 256
    x' := x' / 256                                        -- 4:   x' ← ⌊x'/256⌋
  return y                                                -- 6: return y

/-- **Algorithm 12** `BitsToBytes(y)`: pack a bit string of length `α` into `⌈α/8⌉`
bytes, least significant bit first. -/
def bitsToBytes (y : Array Bool) : ByteArray := Id.run do
  let α := y.size
  let mut z := Array.replicate ((α + 7) / 8) 0            -- 1: z ← 0^⌈α/8⌉
  for i in [0:α] do                                       -- 2: for i from 0 to α − 1 do
    let bit := if y[i]! then 1 else 0
    z := z.set! (i / 8) (z[i / 8]! + bit * 2 ^ (i % 8))   -- 3:   z[⌊i/8⌋] ← z[⌊i/8⌋] + y[i]·2^(i mod 8)
  return ByteArray.mk (z.map Nat.toUInt8)                 -- 5: return z

/-- **Algorithm 13** `BytesToBits(z)`: unpack `α` bytes into `8α` bits,
least significant bit first. -/
def bytesToBits (z : ByteArray) : Array Bool := Id.run do
  let mut z' := z.data.map UInt8.toNat                    -- 1: z' ← z
  let mut y := Array.replicate (8 * z.size) false
  for i in [0:z.size] do                                  -- 2: for i from 0 to α − 1 do
    for j in [0:8] do                                     -- 3:   for j from 0 to 7 do
      y := y.set! (8 * i + j) (z'[i]! % 2 == 1)           -- 4:     y[8i + j] ← z'[i] mod 2
      z' := z'.set! i (z'[i]! / 2)                        -- 5:     z'[i] ← ⌊z'[i]/2⌋
  return y                                                -- 8: return y

/-! ## Polynomials with coefficients in a range -/

/-- **Algorithm 16** `SimpleBitPack(w, b)`: encode a polynomial with coefficients in
`[0, b]` into `32·bitlen b` bytes. -/
def simpleBitPack (w : Poly) (b : Nat) : ByteArray := Id.run do
  let mut z : Array Bool := #[]                           -- 1: z ← ()
  for i in [0:256] do                                     -- 2: for i from 0 to 255 do
    z := z ++ integerToBits w[i]!.val (bitlen b)          -- 3:   z ← z ‖ IntegerToBits(wᵢ, bitlen b)
  return bitsToBytes z                                    -- 5: return BitsToBytes(z)

/-- **Algorithm 17** `BitPack(w, a, b)`: encode a polynomial with coefficients in
`[−a, b]` into `32·bitlen(a + b)` bytes. (`b − wᵢ` is in `[0, a + b]`, so it can be
computed in `Z_q`.) -/
def bitPack (w : Poly) (a b : Nat) : ByteArray := Id.run do
  let mut z : Array Bool := #[]                           -- 1: z ← ()
  for i in [0:256] do                                     -- 2: for i from 0 to 255 do
    let x := (Zq.ofNat b - w[i]!).val
    z := z ++ integerToBits x (bitlen (a + b))            -- 3:   z ← z ‖ IntegerToBits(b − wᵢ, bitlen(a + b))
  return bitsToBytes z                                    -- 5: return BitsToBytes(z)

/-- **Algorithm 18** `SimpleBitUnpack(v, b)`: the inverse of `SimpleBitPack`. The
coefficients are in `[0, 2^(bitlen b) − 1]`, which is `[0, b]` if `b + 1` is a power of 2. -/
def simpleBitUnpack (v : ByteArray) (b : Nat) : Poly := Id.run do
  let c := bitlen b                                       -- 1: c ← bitlen b
  let z := bytesToBits v                                  -- 2: z ← BytesToBits(v)
  let mut w := Poly.zero
  for i in [0:256] do                                     -- 3: for i from 0 to 255 do
    let x := bitsToInteger (z.extract (i * c) (i * c + c)) c
    w := w.set! i (Zq.ofNat x)                            -- 4:   wᵢ ← BitsToInteger((z[ic], …, z[ic + c − 1]), c)
  return w                                                -- 6: return w

/-- **Algorithm 19** `BitUnpack(v, a, b)`: the inverse of `BitPack`. The coefficients are
in `[b − 2^c + 1, b]` with `c = bitlen(a + b)`, which is `[−a, b]` if `a + b + 1` is a
power of 2. -/
def bitUnpack (v : ByteArray) (a b : Nat) : Poly := Id.run do
  let c := bitlen (a + b)                                 -- 1: c ← bitlen(a + b)
  let z := bytesToBits v                                  -- 2: z ← BytesToBits(v)
  let mut w := Poly.zero
  for i in [0:256] do                                     -- 3: for i from 0 to 255 do
    let x := bitsToInteger (z.extract (i * c) (i * c + c)) c
    w := w.set! i (Zq.ofInt (b - x))                      -- 4:   wᵢ ← b − BitsToInteger((z[ic], …, z[ic + c − 1]), c)
  return w                                                -- 6: return w

/-! ## The hint

At most `ω` of the `256k` bits of the hint are 1. Its encoding has `ω + k` bytes:
first the positions of the ones, polynomial by polynomial, padded with zeros to `ω`
bytes, then for each polynomial the number of positions used up to its end. -/

/-- **Algorithm 20** `HintBitPack(h)`: encode a hint with at most `ω` ones into
`ω + k` bytes. -/
def hintBitPack (p : ParamSet) (h : Array HintPoly) : ByteArray := Id.run do
  let mut y := Array.replicate (p.ω + p.k) (0 : UInt8)    -- 1: y ← 0^(ω+k)
  let mut index := 0                                      -- 2: Index ← 0
  for i in [0:p.k] do                                     -- 3: for i from 0 to k − 1 do
    for j in [0:256] do                                   -- 4:   for j from 0 to 255 do
      if h[i]![j]! then                                   -- 5:     if h[i]ⱼ ≠ 0 then
        y := y.set! index j.toUInt8                       -- 6:       y[Index] ← j
        index := index + 1                                -- 7:       Index ← Index + 1
    y := y.set! (p.ω + i) index.toUInt8                   -- 10:  y[ω + i] ← Index
  return ByteArray.mk y                                   -- 12: return y

/-- **Algorithm 21** `HintBitUnpack(y)`: the inverse of `HintBitPack`, or `none` (the
standard's `⊥`) if `y` is malformed.

Every hint has exactly one encoding: the counts may not decrease or exceed `ω`, the
positions within a polynomial must increase strictly, and unused bytes must be zero.
Without these checks, a valid signature could be altered into another valid one. -/
def hintBitUnpack (p : ParamSet) (y : ByteArray) : Option (Array HintPoly) := do
  let mut h : Array HintPoly := Array.replicate p.k (Vector.replicate 256 false)
                                                          -- 1: h ← 0^k
  let mut index := 0                                      -- 2: Index ← 0
  for i in [0:p.k] do                                     -- 3: for i from 0 to k − 1 do
    let stop := y[p.ω + i]!.toNat
    if stop < index ∨ stop > p.ω then none                -- 4:   if y[ω + i] < Index or y[ω + i] > ω then return ⊥
    let first := index                                    -- 6:   First ← Index
    while index < stop do                                 -- 7:   while Index < y[ω + i] do
      if index > first then                               -- 8:     if Index > First then
        if y[index - 1]! ≥ y[index]! then none            -- 9:       if y[Index − 1] ≥ y[Index] then return ⊥
      h := h.modify i (·.set! y[index]!.toNat true)       -- 12:    h[i]_y[Index] ← 1
      index := index + 1                                  -- 13:    Index ← Index + 1
  for i in [index:p.ω] do                                 -- 16: for i from Index to ω − 1 do
    if y[i]! ≠ 0 then none                                -- 17:  if y[i] ≠ 0 then return ⊥
  return h                                                -- 20: return h

end MLDSA
