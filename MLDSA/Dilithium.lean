import MLDSA.DSA

/-!
# CRYSTALS-Dilithium, round 3: versions 3.0 and 3.1

The signature scheme that FIPS 204 later standardized as ML-DSA. There are **two versions
of round 3, and they are not compatible**. Both call their parameter sets Dilithium2,
Dilithium3 and Dilithium5, so the names here always include the version:

* **Version 3.0** (1 October 2020), `dilithium2_v30`, `dilithium3_v30`, `dilithium5_v30`: the
  submission in NIST's round-3 package.
  https://csrc.nist.gov/CSRC/media/Projects/post-quantum-cryptography/documents/round-3/submissions/Dilithium-Round3.zip
* **Version 3.1** (8 February 2021), `dilithium2_v31`, `dilithium3_v31`, `dilithium5_v31`: the
  authors' last revision, from which ML-DSA is derived (FIPS 204, Appendix D).
  https://pq-crystals.org/dilithium/data/dilithium-specification-round3-20210208.pdf

For anything new, ML-DSA is the one to use. All three share the lattice arithmetic, the
sampling, the rounding, the encodings and the signing loop. They differ in what is hashed, and
in the length of the hashes and seeds, so the same seed gives different keys in each, and
none accepts a signature of another:

| | Dilithium 3.0 | Dilithium 3.1 | ML-DSA |
|---|---|---|---|
| key generation expands | `ζ` | `ζ` | `ξ ‖ k ‖ ℓ` |
| seed of `s₁` and `s₂` | 32 bytes (called `ς`) | 64 bytes (`ρ'`) | 64 bytes (`ρ'`) |
| `s₁` and `s₂` are sampled with | SHAKE128 | SHAKE256 | SHAKE256 |
| `tr`, the hash of the public key | 48 bytes | 32 bytes | 64 bytes |
| the message in `μ` | `M` | `M` | `0 ‖ len(ctx) ‖ ctx ‖ M`, or a pre-hash of `M` |
| `μ`, the hash of `tr` and the message | 48 bytes | 64 bytes | 64 bytes |
| seed of the masks `y` | `H(K ‖ μ)` or random, 48 bytes | `H(K ‖ μ)` or random, 64 bytes | `H(K ‖ rnd ‖ μ)`, 64 bytes |
| `c̃`, the hash of the commitment | 32 bytes | 32 bytes | 32, 48 or 64 bytes |

The longer `μ` of version 3.1 corrects a security flaw: collisions of a 48-byte hash are too
easy to find for NIST's security level 5 (FIPS 204, Appendix D.1).

`H` is SHAKE256. The line numbers below are those of Figure 4 in the specification of version
3.1. In version 3.0, lines 3 and 4 are swapped, and the 48-byte hashes are called `CRH`.

The text of version 3.0 disagrees with its own reference code and known-answer files on three
points. The code is followed here:

* `s₁` and `s₂` are sampled with SHAKE128 (the text says SHAKE-256 "throughout");
* `y` is `γ₁` minus the number sampled (the text says that number minus `γ₁ − 1`);
* a signature is `c̃ ‖ z ‖ h` (the text lists `z`, `h`, `c̃`).

Not included: the variants "Dilithium-AES", which expand seeds with AES-256 instead of SHAKE.
-/

namespace MLDSA.Dilithium

/-! ## Versions and parameter sets -/

/-- The two versions of round 3. -/
inductive Version where
  /-- Version 3.0, in NIST's round-3 package. -/
  | v30
  /-- Version 3.1, the last one, from which ML-DSA is derived. -/
  | v31
  deriving Repr, BEq, DecidableEq, Inhabited

namespace Version

/-- The version number as text. -/
def number : Version → String
  | v30 => "3.0"
  | v31 => "3.1"

/-- Byte length of the seed of `s₁` and `s₂`. -/
def secretSeedLen : Version → Nat
  | v30 => 32
  | v31 => 64

/-- The function that expands this seed: SHAKE128 (`G`) or SHAKE256 (`H`). -/
def secretXOF : Version → Keccak.Sponge
  | v30 => G.init
  | v31 => H.init

/-- Byte length of `tr`, the hash of the public key. -/
def trLen : Version → Nat
  | v30 => 48
  | v31 => 32

/-- Byte length of the message representative `μ`, and of the seed `ρ'` of the masks. -/
def μLen : Version → Nat
  | v30 => 48
  | v31 => 64

end Version

/-- A Dilithium parameter set: the same numbers as for ML-DSA, and the version. This is a
type of its own, so that Lean rejects a Dilithium parameter set where one of ML-DSA is
expected, and the other way round. -/
structure ParamSet extends MLDSA.ParamSet where
  version : Version
  deriving Repr, BEq, Inhabited

/-- (Within this file, the functions shared with ML-DSA take the numbers of `p`.) -/
local instance : Coe ParamSet MLDSA.ParamSet := ⟨ParamSet.toParamSet⟩

/-- Dilithium at a NIST security level, with the numbers (Table 2) of the ML-DSA parameter
set `p`. The hash `c̃` always has 32 bytes, that is, `λ = 128`. -/
def paramSet (level : Nat) (p : MLDSA.ParamSet) (version : Version) : ParamSet :=
  { p with name := s!"Dilithium{level}-v{version.number}", lam := 128, trLen := version.trLen, version }

/-- Dilithium2, version 3.0: the numbers of ML-DSA-44. -/
def dilithium2_v30 : ParamSet := paramSet 2 mldsa44 .v30

/-- Dilithium3, version 3.0: the numbers of ML-DSA-65. -/
def dilithium3_v30 : ParamSet := paramSet 3 mldsa65 .v30

/-- Dilithium5, version 3.0: the numbers of ML-DSA-87. -/
def dilithium5_v30 : ParamSet := paramSet 5 mldsa87 .v30

/-- Dilithium2, version 3.1: the numbers of ML-DSA-44. -/
def dilithium2_v31 : ParamSet := paramSet 2 mldsa44 .v31

/-- Dilithium3, version 3.1: the numbers of ML-DSA-65. -/
def dilithium3_v31 : ParamSet := paramSet 3 mldsa65 .v31

/-- Dilithium5, version 3.1: the numbers of ML-DSA-87. -/
def dilithium5_v31 : ParamSet := paramSet 5 mldsa87 .v31

/-- All parameter sets of both versions. -/
def allParamSets : List ParamSet :=
  [dilithium2_v30, dilithium3_v30, dilithium5_v30, dilithium2_v31, dilithium3_v31, dilithium5_v31]

/-- Look a parameter set up by its full name, for example `Dilithium3-v3.1`, ignoring case.
There is no default version: `Dilithium3` alone is not found. -/
def ofString? (s : String) : Option ParamSet :=
  allParamSets.find? fun p => p.name.toLower == s.toLower

/-! ## The algorithms of Figure 4 -/

/-- **Gen**, with its randomness given explicitly: from the 32-byte seed `ζ`, derive the
public key `pk` and the secret key `sk`. -/
def keyGenInternal (p : ParamSet) (ζ : ByteArray) : ByteArray × ByteArray :=
                                                                    -- 01: ζ ← {0,1}^256  (given)
  let n    := p.version.secretSeedLen
  let seed := H ζ (32 + n + 32)                                     -- 02: (ρ, ρ', K) := H(ζ)
  let ρ  := seed.extract 0 32
  let ρ' := seed.extract 32 (32 + n)
  let K  := seed.extract (32 + n) (32 + n + 32)
  let AHat     := expandA p ρ                                       -- 03: Â := ExpandA(ρ)
  let (s₁, s₂) := expandS p ρ' p.version.secretXOF                  -- 04: (s₁, s₂) := ExpandS(ρ')
  let t        := vecAdd (vecNTTInverse (matrixVectorNTT AHat (vecNTT s₁))) s₂
                                                                    -- 05: t := NTT⁻¹(Â · NTT(s₁)) + s₂
  let (t₁, t₀) := vecPower2Round t                                  -- 06: (t₁, t₀) := Power2Round(t, d)
  let pk := pkEncode ρ t₁
  let tr := H pk p.trLen                                            -- 07: tr := H(ρ ‖ t₁)
  let sk := skEncode p { ρ, K, tr, s₁, s₂, t₀ }
  (pk, sk)                                                          -- 08: return (pk, sk)

/-- The message representative `μ` (lines 10 and 28), where `tr` is the hash of the public key. -/
def messageRep (p : ParamSet) (tr M : ByteArray) : ByteArray := H (tr ++ M) p.version.μLen

/-- **Sign**, with its randomness given explicitly: for randomized signing, `ρ'` is random
(48 bytes in version 3.0, 64 in version 3.1). Without it, signing is deterministic. -/
def signInternal (p : ParamSet) (sk M : ByteArray) (ρ' : Option ByteArray := none) : ByteArray :=
  let key := skDecode p sk
  let μ   := messageRep p key.tr M                                  -- 10: μ := H(tr ‖ M)
  let ρ'  := ρ'.getD (H (key.K ++ μ) p.version.μLen)                -- 12: ρ' := H(K ‖ μ), or ρ' random
  signWithSeed p key μ ρ'                                           -- 09, 11, 13–26: as in ML-DSA

/-- **Verify**: whether `σ` is a valid signature of `M`. A public key or signature of the
wrong length is never valid. -/
def verify (p : ParamSet) (pk M σ : ByteArray) : Bool :=
  let μ := messageRep p (H pk p.trLen) M                            -- 28: μ := H(H(ρ ‖ t₁) ‖ M)
  verifyMu p pk μ σ                                                 -- 27, 29–31: as in ML-DSA

/-! ## Public interface

Dilithium itself defines no input checks. Only the lengths are checked here. -/

/-- **Gen** with fresh randomness: a key pair `(pk, sk)`. -/
def keyGen (p : ParamSet) : IO (ByteArray × ByteArray) := do
  return keyGenInternal p (← randomBytes 32)

/-- **Sign**, randomized, with the random bytes `ρ'` as an explicit argument (48 bytes in
version 3.0, 64 in version 3.1). -/
def signDerand (p : ParamSet) (sk M ρ' : ByteArray) : Except String ByteArray := do
  checkLength "secret key" sk p.skLen
  checkLength "ρ'" ρ' p.version.μLen
  return signInternal p sk M (some ρ')

/-- **Sign**, randomized. -/
def sign (p : ParamSet) (sk M : ByteArray) : IO ByteArray := do
  IO.ofExcept (signDerand p sk M (← randomBytes p.version.μLen))

/-- **Sign**, deterministic: the variant that the specification presents first. -/
def signDeterministic (p : ParamSet) (sk M : ByteArray) : Except String ByteArray := do
  checkLength "secret key" sk p.skLen
  return signInternal p sk M

end MLDSA.Dilithium
