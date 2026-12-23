import Tests.Harness

/-! # Behavioural tests for ML-DSA (FIPS 204, §5 and §6) -/

namespace Tests

open MLDSA

/-- What one pass through the loop of Algorithm 7 computes. -/
structure Attempt where
  cTilde : ByteArray
  z      : Array Poly
  r₀     : Array Poly
  ct₀    : Array Poly
  h      : Array HintPoly

/-- The first pass through the loop of `signMu`, without the checks that may reject it. -/
def firstAttempt (p : ParamSet) (sk μ rnd : ByteArray) : Attempt :=
  let key    := skDecode p sk
  let y      := expandMask p (H (key.K ++ rnd ++ μ) 64) 0
  let w      := vecNTTInverse (matrixVectorNTT (expandA p key.ρ) (vecNTT y))
  let cTilde := H (μ ++ w1Encode p (vecHighBits p.γ₂ w)) p.cTildeLen
  let cHat   := ntt (sampleInBall p cTilde)
  let times (v : Array Poly) := vecNTTInverse (scalarVectorNTT cHat (vecNTT v))
  let r      := vecSub w (times key.s₂)
  let ct₀    := times key.t₀
  { cTilde, ct₀
    z  := vecAdd y (times key.s₁)
    r₀ := vecLowBits p.γ₂ r
    h  := vecMakeHint p.γ₂ (ct₀.map (- ·)) (vecAdd r ct₀) }

/-- Values of `n` for which the randomness `testBytes "rnd n" 32` makes the first attempt
at the signature in `rejectionTests` land exactly on one side of a limit of Algorithm 7,
while it meets all other conditions. They were found by a search. -/
structure BoundaryCases where
  /-- `‖z‖∞ = γ₁ − β − 1` (allowed) and `‖z‖∞ = γ₁ − β` (not allowed). -/
  z  : Nat × Nat
  /-- `‖r₀‖∞ = γ₂ − β − 1` (allowed) and `‖r₀‖∞ = γ₂ − β` (not allowed). -/
  r₀ : Nat × Nat
  /-- `ω` ones in the hint (allowed) and `ω + 1` ones (not allowed). -/
  h  : Nat × Nat

def boundaryCases : List (ParamSet × BoundaryCases) := [
  (mldsa44, { z := (134, 80),    r₀ := (32, 18),    h := (570, 318) }),
  (mldsa65, { z := (2305, 1725), r₀ := (951, 1685), h := (710, 252) }),
  (mldsa87, { z := (3623, 973),  r₀ := (48, 125),   h := (98, 2276) })]

/-- The exact limits of rejection sampling (Algorithm 7, lines 23 and 28, and Algorithm 8,
line 13). Random tests and NIST's vectors rarely come this close to them. The remaining
condition, `‖c·t₀‖∞ < γ₂`, is not tested: see `Facts.ct₀_bound`. -/
def rejectionTests : TestM Unit := suite "The limits of rejection sampling (§6.2, §6.3)" do
  for (p, cases) in boundaryCases do
    let (pk, sk) := keyGenInternal p (testBytes s!"ξ {p.name}" 32)
    let μ := messageRep (H pk 64) (formatMessage "message".toUTF8 ByteArray.empty)
    let limits : List (String × (Attempt → Nat) × Nat × (Nat × Nat)) := [
      ("‖z‖∞",         fun a => vecNorm a.z,   p.γ₁ - p.β, cases.z),
      ("‖r₀‖∞",        fun a => vecNorm a.r₀,  p.γ₂ - p.β, cases.r₀),
      ("weight of h",  fun a => hintWeight a.h, p.ω + 1,   cases.h)]
    for (what, value, limit, allowed, refused) in limits do
      let rnd := testBytes s!"rnd {allowed}" 32
      let a := firstAttempt p sk μ rnd
      let σ := signMu p sk μ rnd
      check s!"{what} = {limit - 1}: the signer takes the first attempt  [{p.name}]"
        (value a == limit - 1 && σ == sigEncode p a.cTilde a.z a.h)
      check s!"{what} = {limit - 1}: the signature is valid  [{p.name}]" (verifyMu p pk μ σ)
      let rnd := testBytes s!"rnd {refused}" 32
      let a := firstAttempt p sk μ rnd
      let σ := signMu p sk μ rnd
      check s!"{what} = {limit}: the signer tries again  [{p.name}]"
        (value a == limit && σ.extract 0 p.cTildeLen != a.cTilde)
      check s!"{what} = {limit}: the final signature is valid  [{p.name}]" (verifyMu p pk μ σ)
    -- The commitment hash of this attempt is correct, so only the verifier's own check
    -- of ‖z‖∞ can reject it.
    let a := firstAttempt p sk μ (testBytes s!"rnd {cases.z.2}" 32)
    check s!"Verify rejects ‖z‖∞ = γ₁ − β  [{p.name}]" (!verifyMu p pk μ (sigEncode p a.cTilde a.z a.h))

def dsaTests : TestM Unit := suite "ML-DSA (§5, §6)" do
  for p in allParamSets do
    let (pk, sk) := keyGenInternal p (testBytes s!"ξ {p.name}" 32)
    let (otherPk, _) := keyGenInternal p (testBytes s!"other ξ {p.name}" 32)

    -- Key generation: sizes, and the relations between the parts of the keys.
    let key := skDecode p sk
    let (ρ, t₁) := pkDecode p pk
    let t := vecAdd (vecNTTInverse (matrixVectorNTT (expandA p ρ) (vecNTT key.s₁))) key.s₂
    check s!"|pk| and |sk|  [{p.name}]" (pk.size == p.pkLen && sk.size == p.skLen)
    check s!"both keys have the same ρ  [{p.name}]" (ρ == key.ρ)
    checkBytes s!"tr = H(pk, 64)  [{p.name}]" key.tr (H pk 64)
    check s!"t₁·2^d + t₀ = A·s₁ + s₂  [{p.name}]"
      (vecAdd (t₁.map fun f => f.map (· * Zq.ofNat (2 ^ d))) key.t₀ == t)

    for t in [0:5] do
      let tag := s!"{p.name} #{t}"
      let M   := testBytes s!"M {tag}" (100 * t)              -- including the empty message
      let ctx := testBytes s!"ctx {tag}" (if t == 4 then 255 else 10 * t)
      let rnd := testBytes s!"rnd {tag}" 32
      match signDerand p sk M ctx rnd, signDeterministic p sk M ctx with
      | .ok σ, .ok σ₀ =>
        check s!"|σ|  [{tag}]" (σ.size == p.sigLen)
        check s!"the hedged signature is valid  [{tag}]" (verify p pk M σ ctx)
        check s!"the deterministic signature is valid  [{tag}]" (verify p pk M σ₀ ctx)
        check s!"they are different  [{tag}]" (σ != σ₀)

        -- The part of the signer that needs no private key can run elsewhere ("external μ").
        let μ := messageRep (H pk 64) (formatMessage M ctx)
        checkBytes s!"signing μ gives the same signature  [{tag}]" (signMu p sk μ rnd) σ
        check s!"σ is valid for μ  [{tag}]" (verifyMu p pk μ σ)

        -- Any change makes the signature invalid.
        for (part, pos) in [("c̃", 0), ("c̃, last byte", p.cTildeLen - 1), ("z", p.cTildeLen + 5),
            ("z, last byte", p.sigLen - p.ω - p.k - 1), ("h, positions", p.sigLen - p.ω - p.k),
            ("h, counts", p.sigLen - 1)] do
          check s!"a change in {part} is detected  [{tag}]" (!verify p pk M (flipByte σ pos) ctx)
        check s!"another message is rejected  [{tag}]" (!verify p pk (M.push 0) σ ctx)
        check s!"another context is rejected  [{tag}]" (!verify p pk M σ ((ctx.extract 0 254).push 0))
        check s!"another public key is rejected  [{tag}]" (!verify p otherPk M σ ctx)
        check s!"a change in ρ is detected  [{tag}]" (!verify p (flipByte pk 0) M σ ctx)
        check s!"a change in t₁ is detected  [{tag}]" (!verify p (flipByte pk 40) M σ ctx)
        check s!"σ or pk of the wrong length is rejected  [{tag}]"
          (!verify p pk M (σ.push 0) ctx && !verify p pk M (σ.extract 0 (σ.size - 1)) ctx &&
           !verify p pk M ByteArray.empty ctx && !verify p (pk.push 0) M σ ctx &&
           !verify p (pk.extract 0 (pk.size - 1)) M σ ctx)
      | _, _ => check s!"signing succeeds  [{tag}]" false

    -- A signature has only one encoding of its hint: neither a swap of two positions
    -- nor a nonzero unused byte may give a second valid signature.
    let M := "message".toUTF8
    let σ := signInternal p sk (formatMessage M ByteArray.empty) zeroRnd
    let hintStart := p.sigLen - p.ω - p.k
    let first := σ[hintStart + p.ω]!.toNat                    -- the number of ones in h[0]
    let total := σ[p.sigLen - 1]!.toNat                       -- the number of ones in h
    check s!"σ is valid, and its hint suits this test  [{p.name}]"
      (verify p pk M σ && first ≥ 2 && total < p.ω)
    let swapped := (σ.set! hintStart σ[hintStart + 1]!).set! (hintStart + 1) σ[hintStart]!
    check s!"a signature with a reordered hint is rejected  [{p.name}]" (!verify p pk M swapped)
    check s!"a signature with a padded hint is rejected  [{p.name}]"
      (!verify p pk M (σ.set! (hintStart + p.ω - 1) 1))

    -- Input checking. The length 256 of the context string would be encoded as 0, so
    -- `verifyInternal` accepts this signature, and only the check in `verify` rejects it.
    let isError : Except String ByteArray → Bool := fun r => r matches .error _
    let ctx := testBytes "long" 256
    let σ := signInternal p sk (formatMessage M ctx) zeroRnd
    check s!"Sign refuses a context of 256 bytes  [{p.name}]" (isError (signDeterministic p sk M ctx))
    check s!"Verify returns false for a context of 256 bytes  [{p.name}]"
      (verifyInternal p pk (formatMessage M ctx) σ && !verify p pk M σ ctx)
    check s!"Sign refuses a private key of the wrong length  [{p.name}]"
      (isError (signDeterministic p (sk.push 0) M) && isError (signDeterministic p (sk.extract 0 100) M))
    check s!"Sign refuses rnd of the wrong length  [{p.name}]"
      (isError (signDerand p sk M ByteArray.empty (testBytes "rnd" 31)))

    -- The randomized public interface (Algorithms 1 to 3).
    let (pk, sk) ← keyGen p
    let σ₁ ← sign p sk M
    let σ₂ ← sign p sk M
    check s!"signatures with fresh keys and randomness are valid  [{p.name}]"
      (verify p pk M σ₁ && verify p pk M σ₂)
    check s!"signing twice gives different signatures  [{p.name}]" (σ₁ != σ₂)
    let failed ← (do let _ ← sign p sk M ctx; pure false : IO Bool).catchExceptions fun _ => pure true
    check s!"the randomized Sign refuses a long context too  [{p.name}]" failed

end Tests
