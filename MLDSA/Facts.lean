import MLDSA.Params
import MLDSA.Field
import MLDSA.NTT
import MLDSA.EncodeKeys
import MLDSA.Dilithium

/-!
# Compile-time facts

Small facts about the constants, checked by Lean's kernel when this file is
compiled (`decide` evaluates the statement inside the kernel; no compiled code is
trusted). They document *why* the constants in FIPS 204 are what they are. If any
of them failed, the build would fail.
-/

namespace MLDSA.Facts

/-! ## The modulus -/

/-- `q` has a special form, which makes it fast to reduce by. -/
theorem q_form : q = 2 ^ 23 - 2 ^ 13 + 1 := by decide

/-- `q = 8380417` has no divisor `m` with `2 ≤ m ≤ 2894` (and `2895² > q`), so it is prime.
(`+kernel` skips the elaborator's own, slower evaluation of the same statement.) -/
theorem q_prime : ∀ m ∈ List.range' 2 2893, q % m ≠ 0 := by decide +kernel

theorem sqrt_bound : 2895 * 2895 > q := by decide

/-- `q − 1 = 2^13 · 1023`: `Z_q*` contains 512-th roots of unity, so `X^256 + 1` splits
into linear factors. -/
theorem q_sub_one : q - 1 = 2 ^ 13 * 1023 := by decide

/-- An element of `Z_q` has 23 bits, of which the public key keeps the top 10. -/
theorem q_bits : bitlen (q - 1) = 23 ∧ bitlen (q - 1) - d = 10 ∧ t₁Max = 1023 := by decide

/-! ## The root of unity `ζ = 1753` -/

-- `1753 ^ 256` is above the elaborator's default limit of 2^256 for evaluating powers.
set_option exponentiation.threshold 512 in
/-- `ζ^256 = −1`, so `ζ` has order exactly 512: it is a primitive 512-th root of unity. -/
theorem zeta_pow_256 : (1753 : Nat) ^ 256 % q = q - 1 := by decide

/-- `8347681 = 256⁻¹ mod q`, the scaling constant of `NTT⁻¹` (Algorithm 42, line 21). -/
theorem inv256_spec : 256 * 8347681 % q = 1 := by decide

/-- `BitRev₈` spot checks. -/
theorem bitRev8_values : bitRev8 1 = 128 ∧ bitRev8 2 = 64 ∧ bitRev8 3 = 192 ∧ bitRev8 255 = 255 := by decide +kernel

/-- The first zetas of FIPS 204, Appendix B: `ζ^BitRev₈(m) mod q` for `m = 1, 2, 3`. -/
theorem zetas_appendixB : (1753 : Nat) ^ 128 % q = 4808194 ∧ (1753 : Nat) ^ 64 % q = 3765607 ∧ (1753 : Nat) ^ 192 % q = 3761513 := by decide

/-! ## The parameter sets (FIPS 204, §4) -/

/-- `γ₁` is a power of 2, so `BitUnpack` maps every byte string to a `z` or `y` in range. -/
theorem γ₁_power_of_two : ∀ p ∈ allParamSets, p.γ₁ = 2 ^ bitlen (p.γ₁ - 1) := by decide

/-- `2γ₂` divides `q − 1`, as `Decompose` needs. -/
theorem γ₂_divides : ∀ p ∈ allParamSets, (q - 1) % (2 * p.γ₂) = 0 := by decide

/-- The number of values of `HighBits`, `(q−1)/2γ₂`: 44 for ML-DSA-44, else 16. -/
theorem highBits_values : allParamSets.map (fun p => (q - 1) / (2 * p.γ₂)) = [44, 16, 16] := by decide

/-- `β = τ·η`, as stated in Table 1. -/
theorem β_values : allParamSets.map ParamSet.β = [78, 196, 120] := by decide

/-- `‖c·t₀‖∞ ≤ τ·2^(d−1)` is always less than `γ₂` for ML-DSA-65 and ML-DSA-87, so for
them the check of `‖c·t₀‖∞` in Algorithm 7, line 28, never fails. For ML-DSA-44 it can. -/
theorem ct₀_bound : allParamSets.map (fun p => decide (p.τ * 2 ^ (d - 1) < p.γ₂)) = [false, true, true] := by decide

/-- `τ ≤ 64`, so the 8 bytes of signs drawn by `SampleInBall` are enough. -/
theorem τ_bound : ∀ p ∈ allParamSets, p.τ ≤ 64 := by decide

/-- `ω ≤ 255`, so every count in the encoding of a hint fits into a byte. -/
theorem ω_bound : ∀ p ∈ allParamSets, p.ω ≤ 255 := by decide

/-! ## Key and signature sizes (FIPS 204, Table 2) -/

theorem sizes_44 : mldsa44.skLen = 2560 ∧ mldsa44.pkLen = 1312 ∧ mldsa44.sigLen = 2420 := by decide

theorem sizes_65 : mldsa65.skLen = 4032 ∧ mldsa65.pkLen = 1952 ∧ mldsa65.sigLen = 3309 := by decide

theorem sizes_87 : mldsa87.skLen = 4896 ∧ mldsa87.pkLen = 2592 ∧ mldsa87.sigLen = 4627 := by decide

/-! ## The same for round-3 Dilithium

Only the private key has another length in the two versions, because of `tr`. -/

/-- `(|sk|, |pk|, |signature|)` for Dilithium2, 3 and 5 in version 3.0, then in version 3.1. -/
theorem sizes_dilithium : Dilithium.allParamSets.map (fun p => (p.skLen, p.pkLen, p.sigLen)) =
    [(2544, 1312, 2420), (4016, 1952, 3293), (4880, 2592, 4595),
     (2528, 1312, 2420), (4000, 1952, 3293), (4864, 2592, 4595)] := by decide

end MLDSA.Facts
