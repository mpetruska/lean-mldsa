import MLDSA.Hash
import MLDSA.Encode

/-!
# Pseudorandom sampling (FIPS 204, §7.1 and §7.3)

* `coeffFromThreeBytes`, `coeffFromHalfByte` - Algorithms 14 and 15: one attempt at
  turning random bits into a coefficient.
* `sampleInBall`   - Algorithm 29: the challenge `c`, with exactly `τ` coefficients `±1`.
* `rejNTTPoly`     - Algorithm 30: a uniform element of `T_q`.
* `rejBoundedPoly` - Algorithm 31: a uniform polynomial with coefficients in `[−η, η]`.
* `expandA`        - Algorithm 32: the public matrix `Â`.
* `expandS`        - Algorithm 33: the secret vectors `s₁` and `s₂`.
* `expandMask`     - Algorithm 34: the mask `y`.

The rejection loops run until they succeed. FIPS 204, Appendix C, recommends that,
and otherwise allows only limits that are never reached in practice.
-/

namespace MLDSA

/-- **Algorithm 14** `CoeffFromThreeBytes(b₀, b₁, b₂)`: a uniform element of `Z_q`, or
`none` (the standard's `⊥`). -/
def coeffFromThreeBytes (b₀ b₁ b₂ : UInt8) : Option Zq :=
  let b₂' := b₂.toNat % 128                               -- 1–4: b₂' ← b₂ without its top bit
  let z := 2 ^ 16 * b₂' + 2 ^ 8 * b₁.toNat + b₀.toNat     -- 5: z ← 2^16·b₂' + 2^8·b₁ + b₀
  if z < q then some (Zq.ofNat z) else none               -- 6–8: if z < q then return z else return ⊥

/-- **Algorithm 15** `CoeffFromHalfByte(b)`: a uniform element of `[−η, η]` from
`b ∈ [0, 15]`, or `none`. -/
def coeffFromHalfByte (η b : Nat) : Option Zq :=
  if η = 2 ∧ b < 15 then some (Zq.ofInt (2 - b % 5))      -- 1: if η = 2 and b < 15 then return 2 − (b mod 5)
  else if η = 4 ∧ b < 9 then some (Zq.ofInt (4 - b))      -- 3: if η = 4 and b < 9 then return 4 − b
  else none                                               -- 4: else return ⊥

/-- **Algorithm 29** `SampleInBall(ρ)`: a polynomial with exactly `τ` coefficients `±1`,
the others 0, by a Fisher–Yates shuffle. -/
def sampleInBall (p : ParamSet) (ρ : ByteArray) : Poly := Id.run do
  let mut c := Poly.zero                                  -- 1: c ← 0
  let mut ctx := H.absorb H.init ρ                        -- 2–3: ctx ← H.Absorb(H.Init(), ρ)
  let (ctx', s) := H.squeeze ctx 8                        -- 4: (ctx, s) ← H.Squeeze(ctx, 8)
  ctx := ctx'
  let h := bytesToBits s                                  -- 5: h ← BytesToBits(s)
  for i in [256 - p.τ:256] do                             -- 6: for i from 256 − τ to 255 do
    let mut (ctx', j) := H.squeeze ctx 1                  -- 7:   (ctx, j) ← H.Squeeze(ctx, 1)
    while j[0]!.toNat > i do                              -- 8:   while j > i do
      (ctx', j) := H.squeeze ctx' 1                       -- 9:     (ctx, j) ← H.Squeeze(ctx, 1)
    ctx := ctx'
    c := c.set! i c[j[0]!.toNat]!                         -- 11:  cᵢ ← cⱼ
    c := c.set! j[0]!.toNat (if h[i + p.τ - 256]! then -1 else 1)
                                                          -- 12:  cⱼ ← (−1)^h[i + τ − 256]
  return c                                                -- 14: return c

/-- **Algorithm 30** `RejNTTPoly(ρ)`: a uniform element of `T_q` from a 34-byte seed,
by rejection sampling 23-bit values. -/
def rejNTTPoly (ρ : ByteArray) : Poly := Id.run do
  let mut aHat := Poly.zero
  let mut j := 0                                          -- 1: j ← 0
  let mut ctx := G.absorb G.init ρ                        -- 2–3: ctx ← G.Absorb(G.Init(), ρ)
  while j < 256 do                                        -- 4: while j < 256 do
    let (ctx', s) := G.squeeze ctx 3                      -- 5:   (ctx, s) ← G.Squeeze(ctx, 3)
    ctx := ctx'
    if let some a := coeffFromThreeBytes s[0]! s[1]! s[2]! then
      aHat := aHat.set! j a                               -- 6–7: â[j] ← CoeffFromThreeBytes(s[0], s[1], s[2]), if not ⊥
      j := j + 1                                          -- 8:     j ← j + 1
  return aHat                                             -- 11: return â

/-- **Algorithm 31** `RejBoundedPoly(ρ)`: a polynomial with uniform coefficients in
`[−η, η]` from a 66-byte seed, by rejection sampling 4-bit values. (ML-DSA always uses `H`
here. The function is an argument only because round-3 Dilithium 3.0 uses `G`.) -/
def rejBoundedPoly (η : Nat) (ρ : ByteArray) (xof : Keccak.Sponge := H.init) : Poly := Id.run do
  let mut a := Poly.zero
  let mut j := 0                                          -- 1: j ← 0
  let mut ctx := H.absorb xof ρ                           -- 2–3: ctx ← H.Absorb(H.Init(), ρ)
  while j < 256 do                                        -- 4: while j < 256 do
    let (ctx', s) := H.squeeze ctx 1                      -- 5:   z ← H.Squeeze(ctx, 1)
    ctx := ctx'
    let z  := s[0]!.toNat
    let z₀ := coeffFromHalfByte η (z % 16)                -- 6:   z₀ ← CoeffFromHalfByte(z mod 16)
    let z₁ := coeffFromHalfByte η (z / 16)                -- 7:   z₁ ← CoeffFromHalfByte(⌊z/16⌋)
    if let some x := z₀ then                              -- 8:   if z₀ ≠ ⊥ then
      a := a.set! j x                                     -- 9:     aⱼ ← z₀
      j := j + 1                                          -- 10:    j ← j + 1
    if let some x := z₁ then                              -- 12:  if z₁ ≠ ⊥ and j < 256 then
      if j < 256 then
        a := a.set! j x                                   -- 13:    aⱼ ← z₁
        j := j + 1                                        -- 14:    j ← j + 1
  return a                                                -- 17: return a

/-- **Algorithm 32** `ExpandA(ρ)`: the `k × ℓ` matrix `Â` over `T_q` from a 32-byte seed
(note the order of `s` and `r` in the seed of each entry). -/
def expandA (p : ParamSet) (ρ : ByteArray) : Array (Array Poly) :=
  (Array.range p.k).map fun r =>                          -- 1: for r from 0 to k − 1 do
    (Array.range p.ℓ).map fun s =>                        -- 2:   for s from 0 to ℓ − 1 do
      let ρ' := ρ ++ integerToBytes s 1 ++ integerToBytes r 1
                                                          -- 3:     ρ' ← ρ ‖ IntegerToBytes(s, 1) ‖ IntegerToBytes(r, 1)
      rejNTTPoly ρ'                                       -- 4:     Â[r, s] ← RejNTTPoly(ρ')

/-- **Algorithm 33** `ExpandS(ρ)`: the secret vectors `s₁` (of length `ℓ`) and `s₂` (of
length `k`) from a 64-byte seed. (For `xof`, see `rejBoundedPoly`.) -/
def expandS (p : ParamSet) (ρ : ByteArray) (xof : Keccak.Sponge := H.init) : Array Poly × Array Poly :=
  let s₁ := (Array.range p.ℓ).map fun r =>                -- 1–3: s₁[r] ← RejBoundedPoly(ρ ‖ IntegerToBytes(r, 2))
    rejBoundedPoly p.η (ρ ++ integerToBytes r 2) xof
  let s₂ := (Array.range p.k).map fun r =>                -- 4–6: s₂[r] ← RejBoundedPoly(ρ ‖ IntegerToBytes(r + ℓ, 2))
    rejBoundedPoly p.η (ρ ++ integerToBytes (r + p.ℓ) 2) xof
  (s₁, s₂)                                                -- 7: return (s₁, s₂)

/-- **Algorithm 34** `ExpandMask(ρ, μ)`: a vector of `ℓ` polynomials with coefficients in
`[−γ₁ + 1, γ₁]` from a 64-byte seed and a counter. (The standard names the counter `μ`
here; it is the `κ` of `ML-DSA.Sign_internal`, not the message representative.) -/
def expandMask (p : ParamSet) (ρ : ByteArray) (μ : Nat) : Array Poly :=
  let c := 1 + bitlen (p.γ₁ - 1)                          -- 1: c ← 1 + bitlen(γ₁ − 1)
  (Array.range p.ℓ).map fun r =>                          -- 2: for r from 0 to ℓ − 1 do
    let ρ' := ρ ++ integerToBytes (μ + r) 2               -- 3:   ρ' ← ρ ‖ IntegerToBytes(μ + r, 2)
    let v := H ρ' (32 * c)                                -- 4:   v ← H(ρ', 32c)
    bitUnpack v (p.γ₁ - 1) p.γ₁                           -- 5:   y[r] ← BitUnpack(v, γ₁ − 1, γ₁)

end MLDSA
