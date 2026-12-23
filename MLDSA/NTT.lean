import MLDSA.Encode

/-!
# The Number-Theoretic Transform (FIPS 204, §7.5 and §7.6)

`ζ = 1753` is a primitive 512-th root of unity modulo `q`, so `X^256 + 1` splits into
256 linear factors `X − ζ^(2·BitRev₈(j)+1)`. The NTT of `w ∈ R_q` is the list of the
values of `w` at these 256 roots, and multiplication in `T_q` is simply
coefficient-wise. (In ML-KEM, `q` is too small for that, and factors of degree 2 remain.)

* `ntt`                 - Algorithm 41
* `nttInverse`          - Algorithm 42
* `bitRev8`             - Algorithm 43
* `Poly.add`            - Algorithm 44 (`AddNTT`, in `MLDSA.Poly`)
* `multiplyNTT`         - Algorithm 45
* `vecAdd`              - Algorithm 46 (`AddVectorNTT`, in `MLDSA.Poly`)
* `scalarVectorNTT`     - Algorithm 47
* `matrixVectorNTT`     - Algorithm 48

This file follows the standard's pseudocode. `MLDSA.Montgomery` has faster versions of `ntt`
and `nttInverse` with the same results, using the standard's optional Montgomery reduction
(Algorithm 49).
-/

namespace MLDSA

/-- `ζ = 1753`, a primitive 512-th root of unity in `Z_q`. -/
def ζ : Zq := 1753

/-- **Algorithm 43** `BitRev₈(m)`: reverse the 8-bit binary representation of `m`. -/
def bitRev8 (m : Nat) : Nat := Id.run do
  let b := integerToBits m 8                              -- 1: b ← IntegerToBits(m, 8)
  let mut bRev := Array.replicate 8 false                 -- 2: b_rev ← (0, …, 0)
  for i in [0:8] do                                       -- 3: for i from 0 to 7 do
    bRev := bRev.set! i b[7 - i]!                         -- 4:   b_rev[i] ← b[7 − i]
  return bitsToInteger bRev 8                             -- 6–7: return BitsToInteger(b_rev, 8)

/-- The table `zetas[m] = ζ^BitRev₈(m) mod q` for `m = 0, …, 255` (FIPS 204, Appendix B,
which prints the unused entry `zetas[0]` as 0 rather than 1). -/
def zetas : Array Zq := (Array.range 256).map fun m => ζ ^ bitRev8 m

/-- **Algorithm 41** `NTT(w)`: computes `ŵ ∈ T_q` from `w ∈ R_q`. -/
def ntt (w : Poly) : Poly := Id.run do
  let mut wHat := w.toArray                               -- 1–3: ŵ[j] ← wⱼ
  let mut m := 0                                          -- 4: m ← 0
  let mut len := 128                                      -- 5: len ← 128
  while len ≥ 1 do                                        -- 6: while len ≥ 1 do
    let mut start := 0                                    -- 7:   start ← 0
    while start < 256 do                                  -- 8:   while start < 256 do
      m := m + 1                                          -- 9:     m ← m + 1
      let z := zetas[m]!                                  -- 10:    z ← zetas[m]
      for j in [start:start + len] do                     -- 11:    for j from start to start + len − 1 do
        let t := z * wHat[j + len]!                       -- 12:      t ← (z · ŵ[j + len]) mod q
        wHat := wHat.set! (j + len) (wHat[j]! - t)        -- 13:      ŵ[j + len] ← (ŵ[j] − t) mod q
        wHat := wHat.set! j (wHat[j]! + t)                -- 14:      ŵ[j] ← (ŵ[j] + t) mod q
      start := start + 2 * len                            -- 16:    start ← start + 2·len
    len := len / 2                                        -- 18:  len ← ⌊len/2⌋
  return Vector.ofFn fun j => wHat[j]!                    -- 20: return ŵ

/-- **Algorithm 42** `NTT⁻¹(ŵ)`: computes `w ∈ R_q` from `ŵ ∈ T_q`. -/
def nttInverse (wHat : Poly) : Poly := Id.run do
  let mut w := wHat.toArray                               -- 1–3: wⱼ ← ŵ[j]
  let mut m := 256                                        -- 4: m ← 256
  let mut len := 1                                        -- 5: len ← 1
  while len < 256 do                                      -- 6: while len < 256 do
    let mut start := 0                                    -- 7:   start ← 0
    while start < 256 do                                  -- 8:   while start < 256 do
      m := m - 1                                          -- 9:     m ← m − 1
      let z := -zetas[m]!                                 -- 10:    z ← −zetas[m]
      for j in [start:start + len] do                     -- 11:    for j from start to start + len − 1 do
        let t := w[j]!                                    -- 12:      t ← wⱼ
        w := w.set! j (t + w[j + len]!)                   -- 13:      wⱼ ← (t + wⱼ₊ₗₑₙ) mod q
        w := w.set! (j + len) (t - w[j + len]!)           -- 14:      wⱼ₊ₗₑₙ ← (t − wⱼ₊ₗₑₙ) mod q
        w := w.set! (j + len) (z * w[j + len]!)           -- 15:      wⱼ₊ₗₑₙ ← (z · wⱼ₊ₗₑₙ) mod q
      start := start + 2 * len                            -- 17:    start ← start + 2·len
    len := 2 * len                                        -- 19:  len ← 2·len
  let f : Zq := 8347681                                   -- 21: f ← 8347681 = 256⁻¹ mod q
  return Vector.ofFn fun j => f * w[j]!                   -- 22–25: return (f · wⱼ) mod q

/-! ## Linear algebra over `T_q` (FIPS 204, §7.6) -/

/-- **Algorithm 45** `MultiplyNTT(â, b̂)`: the product `â ∘ b̂` in `T_q`, i.e. the NTT
representation of the product `a · b` in `R_q`. -/
def multiplyNTT (aHat bHat : Poly) : Poly := Vector.ofFn fun i => aHat[i] * bHat[i]

/-- **Algorithm 47** `ScalarVectorNTT(ĉ, v̂)`: the product `ĉ ∘ v̂` of a scalar and a
vector over `T_q`. -/
def scalarVectorNTT (cHat : Poly) (vHat : Array Poly) : Array Poly := vHat.map (multiplyNTT cHat)

/-- **Algorithm 48** `MatrixVectorNTT(M̂, v̂)`: the product `M̂ ∘ v̂` of a matrix and a
vector over `T_q`. -/
def matrixVectorNTT (MHat : Array (Array Poly)) (vHat : Array Poly) : Array Poly := Id.run do
  let mut wHat := Array.replicate MHat.size Poly.zero     -- 1: ŵ ← 0^k
  for i in [0:MHat.size] do                               -- 2: for i from 0 to k − 1 do
    for j in [0:vHat.size] do                             -- 3:   for j from 0 to ℓ − 1 do
      let prod := multiplyNTT MHat[i]![j]! vHat[j]!
      wHat := wHat.set! i (wHat[i]! + prod)               -- 4:     ŵ[i] ← AddNTT(ŵ[i], MultiplyNTT(M̂[i,j], v̂[j]))
  return wHat                                             -- 7: return ŵ

end MLDSA
