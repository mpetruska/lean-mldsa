import Tests.Harness

/-! # Tests for data conversion and for the encodings of keys and signatures (FIPS 204, §7.1 and §7.2) -/

namespace Tests

open MLDSA

/-- A hint whose ones are at the given `(polynomial, coefficient)` positions. -/
def hintAt (p : ParamSet) (ones : List (Nat × Nat)) : Array HintPoly :=
  ones.foldl (fun h (i, j) => h.modify i (·.set! j true)) (Array.replicate p.k (Vector.replicate 256 false))

def encodeTests : TestM Unit := suite "Data conversion and encoding (§7.1, §7.2)" do
  -- Algorithms 9 to 13.
  check "IntegerToBits is least-significant-bit first" (integerToBits 6 4 == #[false, true, true, false])
  check "IntegerToBits drops the higher bits" (integerToBits 0x16 4 == #[false, true, true, false])
  checkBytes "IntegerToBytes is least-significant-byte first" (integerToBytes 0x010203 4) (ByteArray.mk #[3, 2, 1, 0])
  check "BitsToInteger ∘ IntegerToBits = id"
    ((List.range 1000).all fun x => bitsToInteger (integerToBits x 10) 10 == x)
  let B := testBytes "bits" 100
  checkBytes "BitsToBytes ∘ BytesToBits = id" (bitsToBytes (bytesToBits B)) B
  checkBytes "BitsToBytes rounds the length up" (bitsToBytes (Array.replicate 9 true)) (ByteArray.mk #[0xFF, 0x01])

  -- Algorithms 16 to 19, for every range that ML-DSA uses.
  for b in [t₁Max, 43, 15] do
    let w := testPolyIn s!"simple{b}" 0 b
    let v := simpleBitPack w b
    check s!"SimpleBitPack(w, {b}) has 32·bitlen({b}) bytes" (v.size == 32 * bitlen b)
    check s!"SimpleBitUnpack ∘ SimpleBitPack = id  [b = {b}]" (simpleBitUnpack v b == w)
  for (a, b) in [(2, 2), (4, 4), (2 ^ 12 - 1, 2 ^ 12), (2 ^ 17 - 1, 2 ^ 17), (2 ^ 19 - 1, 2 ^ 19)] do
    let w := ((testPolyIn s!"pack{a},{b}" a b).set 0 (Zq.ofInt (-a))).set 1 (Zq.ofNat b)
    let v := bitPack w a b
    check s!"BitPack(w, {a}, {b}) has 32·bitlen({a + b}) bytes" (v.size == 32 * bitlen (a + b))
    check s!"BitUnpack ∘ BitPack = id  [a = {a}, b = {b}]" (bitUnpack v a b == w)
  -- For a = b = η, three-bit values above 2η decode to less than −η.
  check "BitUnpack(malformed, 2, 2) leaves [−2, 2]"
    ((bitUnpack (ByteArray.mk (Array.replicate 96 0xFF)) 2 2)[0]!.centered == -5)

  -- Algorithms 20 and 21.
  for p in allParamSets do
    let ω := p.ω
    let hint := hintAt p [(0, 0), (0, 7), (0, 255), (2, 3), (p.k - 1, 9)]
    let y := hintBitPack p hint
    let rejected (y : ByteArray) : Bool := (hintBitUnpack p y).isNone
    check s!"HintBitPack gives ω + k bytes  [{p.name}]" (y.size == ω + p.k)
    checkBytes s!"HintBitPack stores positions, then counts  [{p.name}]"
      (y.extract 0 6 ++ y.extract ω (ω + 3)) (ByteArray.mk #[0, 7, 255, 3, 9, 0, 3, 3, 4])
    check s!"HintBitUnpack ∘ HintBitPack = id  [{p.name}]" (hintBitUnpack p y == some hint)
    let full := hintAt p ((List.range ω).map fun i => (i % p.k, i))
    check s!"HintBitUnpack ∘ HintBitPack = id with ω ones  [{p.name}]"
      (hintWeight full == ω && hintBitUnpack p (hintBitPack p full) == some full)
    check s!"HintBitUnpack ∘ HintBitPack = id with no ones  [{p.name}]"
      (hintBitUnpack p (hintBitPack p (hintAt p [])) == some (hintAt p []))
    check s!"swapped positions are rejected  [{p.name}]" (rejected ((y.set! 0 7).set! 1 0))
    check s!"a repeated position is rejected  [{p.name}]" (rejected (y.set! 1 0))
    check s!"nonzero unused bytes are rejected  [{p.name}]" (rejected (y.set! (ω - 1) 1))
    check s!"decreasing counts are rejected  [{p.name}]" (rejected (y.set! (ω + 1) 2))
    -- The last count is ω + 1, so the first count would be read as a position. All
    -- positions still increase within each polynomial, so only the limit ω is violated.
    let positions := (List.range (ω - 1)).map Nat.toUInt8 ++ [0]
    let counts := List.replicate (p.k - 1) (ω - 1).toUInt8 ++ [(ω + 1).toUInt8]
    check s!"a count above ω is rejected  [{p.name}]"
      (rejected (ByteArray.mk (positions ++ counts).toArray))

  -- Algorithms 22 to 28.
  for p in allParamSets do
    let vec (label : String) (len a b : Nat) : Array Poly :=
      (Array.range len).map fun i => testPolyIn s!"{label}{i}" a b
    let ρ := testBytes "rho" 32
    let t₁ := vec "t1" p.k 0 t₁Max
    let pk := pkEncode ρ t₁
    check s!"|pkEncode| = {p.pkLen}  [{p.name}]" (pk.size == p.pkLen)
    check s!"pkDecode ∘ pkEncode = id  [{p.name}]" (pkDecode p pk == (ρ, t₁))
    let key : PrivateKey :=
      { ρ, K := testBytes "K" 32, tr := testBytes "tr" 64
        s₁ := vec "s1" p.ℓ p.η p.η, s₂ := vec "s2" p.k p.η p.η, t₀ := vec "t0" p.k (2 ^ 12 - 1) (2 ^ 12) }
    let sk := skEncode p key
    check s!"|skEncode| = {p.skLen}  [{p.name}]" (sk.size == p.skLen)
    check s!"skDecode ∘ skEncode = id  [{p.name}]" (skDecode p sk == key)
    let cTilde := testBytes "c" p.cTildeLen
    let z := vec "z" p.ℓ (p.γ₁ - 1) p.γ₁
    let h := hintAt p [(1, 1), (1, 2), (3, 0)]
    let σ := sigEncode p cTilde z h
    check s!"|sigEncode| = {p.sigLen}  [{p.name}]" (σ.size == p.sigLen)
    check s!"sigDecode ∘ sigEncode = id  [{p.name}]" (sigDecode p σ == (cTilde, z, some h))
    let m := (q - 1) / (2 * p.γ₂)
    check s!"|w1Encode| = 32k·bitlen({m - 1})  [{p.name}]"
      ((w1Encode p (vec "w1" p.k 0 (m - 1))).size == 32 * p.k * bitlen (m - 1))

end Tests
