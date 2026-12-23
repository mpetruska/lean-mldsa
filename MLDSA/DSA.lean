import MLDSA.EncodeKeys
import MLDSA.Montgomery
import MLDSA.Round
import MLDSA.Sample

/-!
# ML-DSA (FIPS 204, §5 and §6)

A signature scheme of the Fiat–Shamir-with-aborts type. The signer commits to
`w = A·y` for a random mask `y`, derives the challenge `c` by hashing the message and the
high bits of `w`, and answers with `z = y + c·s₁`. An answer that could leak
something about the private key is thrown away, and the signer starts again.

Deterministic internal algorithms (§6), useful for testing:
* `keyGenInternal` - Algorithm 6
* `signInternal`   - Algorithm 7
* `verifyInternal` - Algorithm 8

The public interface (§5), with randomness and input checking:
* `keyGen` - Algorithm 1
* `sign`   - Algorithm 2 (`signDeterministic` is its optional deterministic variant)
* `verify` - Algorithm 3

Signing and verification use the message only through its *representative* `μ`, a
64-byte hash. FIPS 204 allows `μ` to be computed in a different cryptographic
module ("external μ"). `signMu` and `verifyMu` start from `μ`, and `messageRep` computes it.

`fastNTT`, `vecNTT` and `vecNTTInverse` are the NTT of Algorithms 41 and 42, computed with an
optional optimization that can be switched off (see `MLDSA.Montgomery`).

`signWithSeed` and `verifyMu` also serve round-3 Dilithium (`MLDSA.Dilithium`), whose signing
loop and verification are the same.

Messages are byte strings here, while the standard allows any number of bits.
`HashML-DSA` (Algorithms 4 and 5) is in `MLDSA.HashDSA`.
-/

namespace MLDSA

/-! ## Internal algorithms (FIPS 204, §6) -/

/-- **Algorithm 6** `ML-DSA.KeyGen_internal(ξ)`: from a 32-byte seed, derive the public
key `pk` and the private key `sk`. -/
def keyGenInternal (p : ParamSet) (ξ : ByteArray) : ByteArray × ByteArray :=
  let seed := H (ξ ++ integerToBytes p.k 1 ++ integerToBytes p.ℓ 1) 128
  let ρ  := seed.extract 0 32                                       -- 1: (ρ, ρ', K) ← H(ξ ‖ IntegerToBytes(k, 1) ‖
  let ρ' := seed.extract 32 96                                      --      IntegerToBytes(ℓ, 1), 128)
  let K  := seed.extract 96 128
  let AHat     := expandA p ρ                                       -- 3: Â ← ExpandA(ρ)
  let (s₁, s₂) := expandS p ρ'                                      -- 4: (s₁, s₂) ← ExpandS(ρ')
  let t        := vecAdd (vecNTTInverse (matrixVectorNTT AHat (vecNTT s₁))) s₂
                                                                    -- 5: t ← NTT⁻¹(Â ∘ NTT(s₁)) + s₂
  let (t₁, t₀) := vecPower2Round t                                  -- 6: (t₁, t₀) ← Power2Round(t)
  let pk := pkEncode ρ t₁                                           -- 8: pk ← pkEncode(ρ, t₁)
  let tr := H pk 64                                                 -- 9: tr ← H(pk, 64)
  let sk := skEncode p { ρ, K, tr, s₁, s₂, t₀ }                     -- 10: sk ← skEncode(ρ, K, tr, s₁, s₂, t₀)
  (pk, sk)                                                          -- 11: return (pk, sk)

/-- The message representative `μ = H(tr ‖ M', 64)` (Algorithm 7, line 6, and
Algorithm 8, line 7), where `tr = H(pk, 64)`. -/
def messageRep (tr M' : ByteArray) : ByteArray := H (tr ++ M') 64

/-- **Algorithm 7**, lines 2–5 and 8–34: sign the message with representative `μ`,
deriving the masks `y` from the 64-byte seed `ρ''`. -/
def signWithSeed (p : ParamSet) (key : PrivateKey) (μ ρ'' : ByteArray) : ByteArray := Id.run do
  let s₁Hat := vecNTT key.s₁                                        -- 2: ŝ₁ ← NTT(s₁)
  let s₂Hat := vecNTT key.s₂                                        -- 3: ŝ₂ ← NTT(s₂)
  let t₀Hat := vecNTT key.t₀                                        -- 4: t̂₀ ← NTT(t₀)
  let AHat  := expandA p key.ρ                                      -- 5: Â ← ExpandA(ρ)
  let mut κ := 0                                                    -- 8: κ ← 0
  let mut cTilde := ByteArray.empty
  let mut zh : Option (Array Poly × Array HintPoly) := none         -- 9: (z, h) ← ⊥
  while zh.isNone do                                                -- 10: while (z, h) = ⊥ do
    let y    := expandMask p ρ'' κ                                  -- 11:   y ← ExpandMask(ρ'', κ)
    let w    := vecNTTInverse (matrixVectorNTT AHat (vecNTT y))     -- 12:   w ← NTT⁻¹(Â ∘ NTT(y))
    let w₁   := vecHighBits p.γ₂ w                                  -- 13:   w₁ ← HighBits(w)
    cTilde   := H (μ ++ w1Encode p w₁) p.cTildeLen                  -- 15:   c̃ ← H(μ ‖ w1Encode(w₁), λ/4)
    let c    := sampleInBall p cTilde                               -- 16:   c ← SampleInBall(c̃)
    let cHat := fastNTT c                                           -- 17:   ĉ ← NTT(c)
    let cs₁  := vecNTTInverse (scalarVectorNTT cHat s₁Hat)          -- 18:   ⟨⟨c·s₁⟩⟩ ← NTT⁻¹(ĉ ∘ ŝ₁)
    let cs₂  := vecNTTInverse (scalarVectorNTT cHat s₂Hat)          -- 19:   ⟨⟨c·s₂⟩⟩ ← NTT⁻¹(ĉ ∘ ŝ₂)
    let z    := vecAdd y cs₁                                        -- 20:   z ← y + ⟨⟨c·s₁⟩⟩
    let r₀   := vecLowBits p.γ₂ (vecSub w cs₂)                      -- 21:   r₀ ← LowBits(w − ⟨⟨c·s₂⟩⟩)
    if vecNorm z < p.γ₁ - p.β ∧ vecNorm r₀ < p.γ₂ - p.β then        -- 23–24: unless ‖z‖∞ ≥ γ₁ − β or ‖r₀‖∞ ≥ γ₂ − β
      let ct₀ := vecNTTInverse (scalarVectorNTT cHat t₀Hat)         -- 25:     ⟨⟨c·t₀⟩⟩ ← NTT⁻¹(ĉ ∘ t̂₀)
      let h   := vecMakeHint p.γ₂ (ct₀.map (- ·)) (vecAdd (vecSub w cs₂) ct₀)
                                                                    -- 26:     h ← MakeHint(−⟨⟨c·t₀⟩⟩, w − ⟨⟨c·s₂⟩⟩ + ⟨⟨c·t₀⟩⟩)
      if vecNorm ct₀ < p.γ₂ ∧ hintWeight h ≤ p.ω then               -- 28:     unless ‖⟨⟨c·t₀⟩⟩‖∞ ≥ γ₂ or h has more than ω ones
        zh := some (z, h)
    κ := κ + p.ℓ                                                    -- 31:   κ ← κ + ℓ
  let some (z, h) := zh | return ByteArray.empty                    -- (always `some` after the loop)
  return sigEncode p cTilde z h                                     -- 33–34: return sigEncode(c̃, z mod± q, h)

/-- **Algorithm 7** without line 6: sign the message with representative `μ`. -/
def signMu (p : ParamSet) (sk μ rnd : ByteArray) : ByteArray :=
  let key := skDecode p sk                                          -- 1: (ρ, K, tr, s₁, s₂, t₀) ← skDecode(sk)
  let ρ'' := H (key.K ++ rnd ++ μ) 64                               -- 7: ρ'' ← H(K ‖ rnd ‖ μ, 64)
  signWithSeed p key μ ρ''                                          -- 2–5, 8–34

/-- **Algorithm 7** `ML-DSA.Sign_internal(sk, M', rnd)`: sign the formatted message `M'`,
with 32 bytes `rnd` of randomness or zeros. -/
def signInternal (p : ParamSet) (sk M' rnd : ByteArray) : ByteArray :=
  let tr := sk.extract 64 128
  let μ  := messageRep tr M'                                        -- 6: μ ← H(tr ‖ M', 64)
  signMu p sk μ rnd                                                 -- the other lines

/-- **Algorithm 8** without lines 6 and 7: verify a signature of the message with
representative `μ`. A public key or signature of the wrong length is never valid (§6.3). -/
def verifyMu (p : ParamSet) (pk μ σ : ByteArray) : Bool := Id.run do
  if pk.size ≠ p.pkLen ∨ σ.size ≠ p.sigLen then return false
  let (ρ, t₁) := pkDecode p pk                                      -- 1: (ρ, t₁) ← pkDecode(pk)
  let (cTilde, z, h?) := sigDecode p σ                              -- 2: (c̃, z, h) ← sigDecode(σ)
  let some h := h? | return false                                   -- 3: if h = ⊥ then return false
  let AHat := expandA p ρ                                           -- 5: Â ← ExpandA(ρ)
  let c    := sampleInBall p cTilde                                 -- 8: c ← SampleInBall(c̃)
  let t₁2d := t₁.map fun f => f.map (· * Zq.ofNat (2 ^ d))
  let w'Approx := vecNTTInverse (vecSub                             -- 9: w'_Approx ← NTT⁻¹(Â ∘ NTT(z) −
    (matrixVectorNTT AHat (vecNTT z))                               --      NTT(c) ∘ NTT(t₁·2^d))
    (scalarVectorNTT (fastNTT c) (vecNTT t₁2d)))
  let w₁'  := vecUseHint p.γ₂ h w'Approx                            -- 10: w₁' ← UseHint(h, w'_Approx)
  let cTilde' := H (μ ++ w1Encode p w₁') p.cTildeLen                -- 12: c̃' ← H(μ ‖ w1Encode(w₁'), λ/4)
  return vecNorm z < p.γ₁ - p.β && cTilde == cTilde'                -- 13: return [[‖z‖∞ < γ₁ − β]] and [[c̃ = c̃']]

/-- **Algorithm 8** `ML-DSA.Verify_internal(pk, M', σ)`: verify a signature `σ` of the
formatted message `M'`. -/
def verifyInternal (p : ParamSet) (pk M' σ : ByteArray) : Bool :=
  let tr := H pk 64                                                 -- 6: tr ← H(pk, 64)
  let μ  := messageRep tr M'                                        -- 7: μ ← H(tr ‖ M', 64)
  verifyMu p pk μ σ                                                 -- the other lines

/-! ## Input checking -/

/-- Fail unless `b` has length `len`. -/
def checkLength (what : String) (b : ByteArray) (len : Nat) : Except String Unit :=
  if b.size == len then pure () else throw s!"{what} has length {b.size}, expected {len}"

/-- The checks before signing: the lengths of the private key and of `rnd`, and the
limit of 255 bytes on the context string (Algorithms 2 and 4, line 1). -/
def checkSignInputs (p : ParamSet) (sk ctx rnd : ByteArray) : Except String Unit := do
  checkLength "private key" sk p.skLen
  checkLength "rnd" rnd 32
  if ctx.size > 255 then
    throw s!"context string has length {ctx.size}, at most 255 is allowed"

/-! ## Public interface (FIPS 204, §5) -/

/-- Draw `n` random bytes from the operating system's CSPRNG. -/
def randomBytes (n : Nat) : IO ByteArray := do
  let b ← IO.getRandomBytes n.toUSize
  if b.size != n then
    throw (IO.userError "random bit generation failed")
  return b

/-- The 32 zero bytes used as `rnd` by the deterministic variant of signing. -/
def zeroRnd : ByteArray := ByteArray.mk (Array.replicate 32 0)

/-- The formatted message of "pure" ML-DSA (Algorithm 2, line 10, and Algorithm 3,
line 5): `M' = 0 ‖ |ctx| ‖ ctx ‖ M`. The leading 0 separates it from HashML-DSA. -/
def formatMessage (M ctx : ByteArray) : ByteArray :=
  integerToBytes 0 1 ++ integerToBytes ctx.size 1 ++ ctx ++ M

/-- **Algorithm 1** `ML-DSA.KeyGen()`: generate a fresh key pair `(pk, sk)`. -/
def keyGen (p : ParamSet) : IO (ByteArray × ByteArray) := do
  let ξ ← randomBytes 32                                  -- 1–4: ξ ←$ B^32, or return ⊥
  return keyGenInternal p ξ                               -- 5: return ML-DSA.KeyGen_internal(ξ)

/-- **Algorithm 2** with `rnd` as an explicit argument. -/
def signDerand (p : ParamSet) (sk M ctx rnd : ByteArray) : Except String ByteArray := do
  checkSignInputs p sk ctx rnd                            -- 1–3: if |ctx| > 255 then return ⊥
  let M' := formatMessage M ctx                           -- 10: M' ← 0 ‖ |ctx| ‖ ctx ‖ M
  return signInternal p sk M' rnd                         -- 11–12: return ML-DSA.Sign_internal(sk, M', rnd)

/-- **Algorithm 2** `ML-DSA.Sign(sk, M, ctx)`: sign `M`, in the default "hedged" variant. -/
def sign (p : ParamSet) (sk M : ByteArray) (ctx : ByteArray := ByteArray.empty) : IO ByteArray := do
  let rnd ← randomBytes 32                                -- 5–8: rnd ←$ B^32, or return ⊥
  IO.ofExcept (signDerand p sk M ctx rnd)

/-- **Algorithm 2**, the optional deterministic variant: `rnd` is 32 zero bytes. -/
def signDeterministic (p : ParamSet) (sk M : ByteArray) (ctx : ByteArray := ByteArray.empty) :
    Except String ByteArray :=
  signDerand p sk M ctx zeroRnd

/-- **Algorithm 3** `ML-DSA.Verify(pk, M, σ, ctx)`: whether `σ` is a valid signature of `M`.
For a context string that is too long, the result is `false`, as NIST's errata to
FIPS 204 say (the standard itself says `⊥`). -/
def verify (p : ParamSet) (pk M σ : ByteArray) (ctx : ByteArray := ByteArray.empty) : Bool :=
  if ctx.size > 255 then false                            -- 1–3: if |ctx| > 255 then return false
  else verifyInternal p pk (formatMessage M ctx) σ        -- 5–6: return ML-DSA.Verify_internal(pk, M', σ)

end MLDSA
