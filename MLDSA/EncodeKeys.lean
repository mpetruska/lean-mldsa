import MLDSA.Encode

/-!
# Encodings of keys and signatures (FIPS 204, §7.2)

* `pkEncode`, `pkDecode`   - Algorithms 22 and 23
* `skEncode`, `skDecode`   - Algorithms 24 and 25
* `sigEncode`, `sigDecode` - Algorithms 26 and 27
* `w1Encode`               - Algorithm 28

The decoding functions assume an input of the right length; `MLDSA.DSA` checks it.
-/

namespace MLDSA

/-- Apply `f` to each entry of a vector and concatenate the results. -/
def concatMap (v : Array Poly) (f : Poly → ByteArray) : ByteArray :=
  v.foldl (fun acc w => acc ++ f w) ByteArray.empty

/-- Cut `count` consecutive pieces of `len` bytes out of `b`, starting at `start`. -/
def pieces (b : ByteArray) (start len count : Nat) : Array ByteArray :=
  (Array.range count).map fun i => b.extract (start + len * i) (start + len * (i + 1))

/-- The largest coefficient of `t₁`: `2^(bitlen(q−1) − d) − 1 = 1023`. -/
def t₁Max : Nat := 2 ^ (bitlen (q - 1) - d) - 1

/-- **Algorithm 22** `pkEncode(ρ, t₁)`. -/
def pkEncode (ρ : ByteArray) (t₁ : Array Poly) : ByteArray :=
  ρ ++ concatMap t₁ (simpleBitPack · t₁Max)               -- 1–4: pk ← ρ ‖ SimpleBitPack(t₁[i], 2^(bitlen(q−1)−d) − 1) …

/-- **Algorithm 23** `pkDecode(pk)`: returns `(ρ, t₁)`. Every byte string of the right
length decodes to coefficients in the correct range. -/
def pkDecode (p : ParamSet) (pk : ByteArray) : ByteArray × Array Poly :=
  let ρ  := pk.extract 0 32                               -- 1: (ρ, z₀, …, z_{k−1}) ← pk
  let z  := pieces pk 32 (32 * (bitlen (q - 1) - d)) p.k
  let t₁ := z.map (simpleBitUnpack · t₁Max)               -- 2–4: t₁[i] ← SimpleBitUnpack(zᵢ, 2^(bitlen(q−1)−d) − 1)
  (ρ, t₁)                                                 -- 5: return (ρ, t₁)

/-- The parts of a decoded private key. -/
structure PrivateKey where
  /-- The public seed of the matrix `A`. -/
  ρ  : ByteArray
  /-- The private seed used in signing. -/
  K  : ByteArray
  /-- The hash `H(pk, 64)` of the public key. -/
  tr : ByteArray
  s₁ : Array Poly
  s₂ : Array Poly
  /-- The low-order bits of `t = A·s₁ + s₂`. -/
  t₀ : Array Poly
  deriving BEq

/-- **Algorithm 24** `skEncode(ρ, K, tr, s₁, s₂, t₀)`. -/
def skEncode (p : ParamSet) (key : PrivateKey) : ByteArray :=
  key.ρ ++ key.K ++ key.tr                                                -- 1: sk ← ρ ‖ K ‖ tr
    ++ concatMap key.s₁ (bitPack · p.η p.η)                               -- 2–4: sk ← sk ‖ BitPack(s₁[i], η, η)
    ++ concatMap key.s₂ (bitPack · p.η p.η)                               -- 5–7: sk ← sk ‖ BitPack(s₂[i], η, η)
    ++ concatMap key.t₀ (bitPack · (2 ^ (d - 1) - 1) (2 ^ (d - 1)))       -- 8–10: sk ← sk ‖ BitPack(t₀[i], 2^(d−1) − 1, 2^(d−1))

/-- **Algorithm 25** `skDecode(sk)`. A malformed `sk` can give coefficients of `s₁` and
`s₂` outside `[−η, η]`, so the standard allows only private keys from trusted sources. -/
def skDecode (p : ParamSet) (sk : ByteArray) : PrivateKey :=
  let start := 64 + p.trLen                                               -- where `y₀` starts: 128 in ML-DSA
  let sLen  := 32 * bitlen (2 * p.η)
  let y := pieces sk start sLen p.ℓ                                       -- 1: (ρ, K, tr, y₀, …, z₀, …, w₀, …) ← sk
  let z := pieces sk (start + sLen * p.ℓ) sLen p.k
  let w := pieces sk (start + sLen * (p.ℓ + p.k)) (32 * d) p.k
  { ρ  := sk.extract 0 32
    K  := sk.extract 32 64
    tr := sk.extract 64 start
    s₁ := y.map (bitUnpack · p.η p.η)                                     -- 2–4: s₁[i] ← BitUnpack(yᵢ, η, η)
    s₂ := z.map (bitUnpack · p.η p.η)                                     -- 5–7: s₂[i] ← BitUnpack(zᵢ, η, η)
    t₀ := w.map (bitUnpack · (2 ^ (d - 1) - 1) (2 ^ (d - 1))) }           -- 8–10: t₀[i] ← BitUnpack(wᵢ, 2^(d−1) − 1, 2^(d−1))

/-- **Algorithm 26** `sigEncode(c̃, z, h)`. -/
def sigEncode (p : ParamSet) (cTilde : ByteArray) (z : Array Poly) (h : Array HintPoly) : ByteArray :=
  cTilde                                                  -- 1: σ ← c̃
    ++ concatMap z (bitPack · (p.γ₁ - 1) p.γ₁)            -- 2–4: σ ← σ ‖ BitPack(z[i], γ₁ − 1, γ₁)
    ++ hintBitPack p h                                    -- 5: σ ← σ ‖ HintBitPack(h)

/-- **Algorithm 27** `sigDecode(σ)`: returns `(c̃, z, h)`, where `h` is `none` (the
standard's `⊥`) if the hint is malformed. -/
def sigDecode (p : ParamSet) (σ : ByteArray) : ByteArray × Array Poly × Option (Array HintPoly) :=
  let zLen   := 32 * (1 + bitlen (p.γ₁ - 1))              -- 1: (c̃, x₀, …, x_{ℓ−1}, y) ← σ
  let cTilde := σ.extract 0 p.cTildeLen
  let x      := pieces σ p.cTildeLen zLen p.ℓ
  let y      := σ.extract (p.cTildeLen + zLen * p.ℓ) (p.cTildeLen + zLen * p.ℓ + p.ω + p.k)
  let z      := x.map (bitUnpack · (p.γ₁ - 1) p.γ₁)       -- 2–4: z[i] ← BitUnpack(xᵢ, γ₁ − 1, γ₁)
  let h      := hintBitUnpack p y                         -- 5: h ← HintBitUnpack(y)
  (cTilde, z, h)                                          -- 6: return (c̃, z, h)

/-- **Algorithm 28** `w1Encode(w₁)`: encode the commitment as input for `H`. -/
def w1Encode (p : ParamSet) (w₁ : Array Poly) : ByteArray :=
  concatMap w₁ (simpleBitPack · ((q - 1) / (2 * p.γ₂) - 1))   -- 1–4: w̃₁ ← w̃₁ ‖ SimpleBitPack(w₁[i], (q−1)/2γ₂ − 1)

end MLDSA
