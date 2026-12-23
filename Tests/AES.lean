/-!
# AES-256 encryption (FIPS 197), for the tests

Only the tests need AES: NIST's known-answer files for the round-3 submissions
were generated with a random-number generator built on AES-256 (see
`Tests.NistDRBG`). Only encryption of a single block with a 256-bit key is
implemented (`Nk = 8` key words, `Nr = 14` rounds).

The state is 16 bytes in column order: byte `r + 4c` is row `r` of column `c`.
The S-box is computed from its definition (§5.1.1): the inverse in `GF(2⁸)`,
followed by an affine map over `GF(2)`.
-/

namespace Tests.AES

/-- Multiplication by `x` in `GF(2⁸) = GF(2)[x]/(x⁸ + x⁴ + x³ + x + 1)` (§4.2). -/
def xtime (b : UInt8) : UInt8 := (b <<< 1) ^^^ (if b &&& 0x80 != 0 then 0x1b else 0)

/-- Multiplication in `GF(2⁸)`: add `a · xⁱ` for each bit `i` of `b`. -/
def mul (a b : UInt8) : UInt8 := Id.run do
  let mut acc : UInt8 := 0
  let mut x := a
  for i in [0:8] do
    if (b >>> i.toUInt8) &&& 1 == 1 then acc := acc ^^^ x
    x := xtime x
  return acc

/-- The multiplicative inverse in `GF(2⁸)`, `b⁻¹ = b²⁵⁴` (and `0 ↦ 0`). -/
def inv (b : UInt8) : UInt8 := Id.run do
  let mut r : UInt8 := 1
  for _ in [0:254] do r := mul r b
  return r

/-- Rotate a byte left by `n` bits. -/
def rotl8 (b : UInt8) (n : UInt8) : UInt8 := (b <<< n) ||| (b >>> (8 - n))

/-- `SBox(b)`: the inverse followed by the affine map
`b'ᵢ = bᵢ ⊕ bᵢ₊₄ ⊕ bᵢ₊₅ ⊕ bᵢ₊₆ ⊕ bᵢ₊₇ ⊕ cᵢ` with `c = 0x63` (eq. 5.1). -/
def sboxEntry (b : UInt8) : UInt8 :=
  let b := inv b
  b ^^^ rotl8 b 1 ^^^ rotl8 b 2 ^^^ rotl8 b 3 ^^^ rotl8 b 4 ^^^ 0x63

/-- The S-box as a table. -/
def sbox : Array UInt8 := (Array.range 256).map fun i => sboxEntry i.toUInt8

/-- `KeyExpansion` (§5.2) for a 32-byte key: the 60 round-key words `w[i]`, as
240 bytes. -/
def keyExpansion (key : ByteArray) : ByteArray := Id.run do
  let mut w := key
  let mut rcon : UInt8 := 1                               -- Rcon[i/Nk] = x^(i/Nk − 1)
  for i in [8:60] do
    let mut temp := w.extract (4 * (i - 1)) (4 * i)
    if i % 8 == 0 then
      -- SubWord(RotWord(temp)) ⊕ Rcon[i/Nk]
      temp := ByteArray.mk #[sbox[temp[1]!.toNat]! ^^^ rcon, sbox[temp[2]!.toNat]!,
                             sbox[temp[3]!.toNat]!, sbox[temp[0]!.toNat]!]
      rcon := xtime rcon
    else if i % 8 == 4 then
      temp := ByteArray.mk (temp.data.map fun b => sbox[b.toNat]!)  -- SubWord(temp)
    for j in [0:4] do
      w := w.push (w[4 * (i - 8) + j]! ^^^ temp[j]!)       -- w[i] = w[i − Nk] ⊕ temp
  return w

def addRoundKey (s : Array UInt8) (w : ByteArray) (round : Nat) : Array UInt8 :=
  (Array.range 16).map fun i => s[i]! ^^^ w[16 * round + i]!

def subBytes (s : Array UInt8) : Array UInt8 := s.map fun b => sbox[b.toNat]!

/-- `ShiftRows` (§5.1.2): row `r` is rotated left by `r` columns. -/
def shiftRows (s : Array UInt8) : Array UInt8 :=
  (Array.range 16).map fun i => let (r, c) := (i % 4, i / 4); s[r + 4 * ((c + r) % 4)]!

/-- `MixColumns` (§5.1.3): each column is multiplied by `{03}x³ + {01}x² + {01}x + {02}`. -/
def mixColumns (s : Array UInt8) : Array UInt8 := Id.run do
  let mut out := s
  for c in [0:4] do
    let a := fun r => s[r + 4 * c]!
    out := out.set! (4 * c)     (mul 2 (a 0) ^^^ mul 3 (a 1) ^^^ a 2 ^^^ a 3)
    out := out.set! (4 * c + 1) (a 0 ^^^ mul 2 (a 1) ^^^ mul 3 (a 2) ^^^ a 3)
    out := out.set! (4 * c + 2) (a 0 ^^^ a 1 ^^^ mul 2 (a 2) ^^^ mul 3 (a 3))
    out := out.set! (4 * c + 3) (mul 3 (a 0) ^^^ a 1 ^^^ a 2 ^^^ mul 2 (a 3))
  return out

/-- `Cipher` (§5.1): encrypt one 16-byte block with a 32-byte key. -/
def encryptBlock (key block : ByteArray) : ByteArray := Id.run do
  let w := keyExpansion key
  let mut s := addRoundKey block.data w 0
  for round in [1:14] do
    s := addRoundKey (mixColumns (shiftRows (subBytes s))) w round
  s := addRoundKey (shiftRows (subBytes s)) w 14
  return ByteArray.mk s

end Tests.AES
