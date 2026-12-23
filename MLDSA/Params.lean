/-!
# ML-DSA parameters (FIPS 204, §4)

The global constants `q = 8380417` and `d = 13`, and the three approved
parameter sets ML-DSA-44, ML-DSA-65 and ML-DSA-87 (FIPS 204, Table 1).
-/

namespace MLDSA

/-- The prime modulus `q = 8380417 = 2^23 − 2^13 + 1`. -/
def q : Nat := 8380417

/-- The number of low-order bits dropped from each coefficient of `t` in the public key. -/
def d : Nat := 13

/-- `bitlen a`: the number of digits in the base-2 representation of a positive
integer `a` (FIPS 204, §2.3), e.g. `bitlen 32 = 6` and `bitlen 31 = 5`. -/
def bitlen (a : Nat) : Nat := if a = 0 then 0 else a.log2 + 1

/-- An ML-DSA parameter set (FIPS 204, Table 1).

* `τ`  : the number of `±1` coefficients in the challenge polynomial `c`,
* `lam` : `λ`, the collision strength of the commitment hash `c̃` in bits
  (`λ` itself is a reserved word in Lean),
* `γ₁` : the coefficient range of the mask `y`,
* `γ₂` : the low-order rounding range,
* `k`, `ℓ` : the dimensions of the matrix `A`,
* `η`  : the coefficient range of the private key,
* `ω`  : the maximum number of ones in the hint `h`,
* `trLen` : the byte length of `tr`, the hash of the public key. It is 64 throughout
  FIPS 204, and a parameter here only because round-3 Dilithium uses 48 or 32. -/
structure ParamSet where
  name : String
  τ    : Nat
  lam  : Nat
  γ₁   : Nat
  γ₂   : Nat
  k    : Nat
  ℓ    : Nat
  η    : Nat
  ω    : Nat
  trLen : Nat := 64
  deriving Repr, BEq, Inhabited

/-- ML-DSA-44 (security category 2). -/
def mldsa44 : ParamSet :=
  { name := "ML-DSA-44", τ := 39, lam := 128, γ₁ := 2 ^ 17, γ₂ := (q - 1) / 88, k := 4, ℓ := 4, η := 2, ω := 80 }

/-- ML-DSA-65 (security category 3). -/
def mldsa65 : ParamSet :=
  { name := "ML-DSA-65", τ := 49, lam := 192, γ₁ := 2 ^ 19, γ₂ := (q - 1) / 32, k := 6, ℓ := 5, η := 4, ω := 55 }

/-- ML-DSA-87 (security category 5). -/
def mldsa87 : ParamSet :=
  { name := "ML-DSA-87", τ := 60, lam := 256, γ₁ := 2 ^ 19, γ₂ := (q - 1) / 32, k := 8, ℓ := 7, η := 2, ω := 75 }

/-- All approved parameter sets. -/
def allParamSets : List ParamSet := [mldsa44, mldsa65, mldsa87]

namespace ParamSet

/-- `β = τ·η`, the largest possible coefficient of `c·s₁` and `c·s₂`. -/
def β (p : ParamSet) : Nat := p.τ * p.η

/-- Byte length of the commitment hash `c̃`: `λ/4`. -/
def cTildeLen (p : ParamSet) : Nat := p.lam / 4

/-- Byte length of a public key: `32 + 32k·(bitlen(q−1) − d)` (FIPS 204, Table 2). -/
def pkLen (p : ParamSet) : Nat := 32 + 32 * p.k * (bitlen (q - 1) - d)

/-- Byte length of a private key: `32 + 32 + 64 + 32·((ℓ+k)·bitlen(2η) + d·k)`. -/
def skLen (p : ParamSet) : Nat := 32 + 32 + p.trLen + 32 * ((p.ℓ + p.k) * bitlen (2 * p.η) + d * p.k)

/-- Byte length of a signature: `λ/4 + ℓ·32·(1 + bitlen(γ₁−1)) + ω + k`. -/
def sigLen (p : ParamSet) : Nat := p.cTildeLen + p.ℓ * 32 * (1 + bitlen (p.γ₁ - 1)) + p.ω + p.k

/-- Look a parameter set up by its number (`44`, `65` or `87`) or by its full name,
ignoring case. -/
def ofString? (s : String) : Option ParamSet :=
  allParamSets.find? fun p => p.name.toLower == s.toLower || p.name == s!"ML-DSA-{s}"

end ParamSet

end MLDSA
