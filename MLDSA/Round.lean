import MLDSA.Poly

/-!
# High-order and low-order bits and hints (FIPS 204, §7.4)

* `power2Round` - Algorithm 35: splits `t` into the public `t₁` and the private `t₀`.
* `decompose`, `highBits`, `lowBits` - Algorithms 36 to 38: splits `w` around the
  nearest multiple of `2γ₂`.
* `makeHint`, `useHint` - Algorithms 39 and 40: one bit per coefficient that tells the
  verifier, who knows `r` only up to a small error `z`, the high bits of `r + z`.

The standard applies these functions to vectors of polynomials coefficient by
coefficient; those versions have the prefix `vec`. All but `power2Round` depend on
the parameter `γ₂`, which is an explicit argument here.
-/

namespace MLDSA

/-- **Algorithm 35** `Power2Round(r)`: integers `(r₁, r₀)` with `r ≡ r₁·2^d + r₀ (mod q)`
and `−2^(d−1) < r₀ ≤ 2^(d−1)`. -/
def power2Round (r : Zq) : Int × Int :=
  let rPlus : Int := r.val                                -- 1: r⁺ ← r mod q
  let r₀ := modPM rPlus (2 ^ d)                           -- 2: r₀ ← r⁺ mod± 2^d
  ((rPlus - r₀) / 2 ^ d, r₀)                              -- 3: return ((r⁺ − r₀)/2^d, r₀)

/-- **Algorithm 36** `Decompose(r)`: integers `(r₁, r₀)` with `r ≡ r₁·2γ₂ + r₀ (mod q)`
and `|r₀| ≤ γ₂`. Where rounding would give `r₁ = (q−1)/2γ₂`, the result wraps around to
`r₁ = 0`, since `q − 1 ≡ −1` is close to 0. -/
def decompose (γ₂ : Nat) (r : Zq) : Int × Int :=
  let rPlus : Int := r.val                                -- 1: r⁺ ← r mod q
  let r₀ := modPM rPlus (2 * γ₂)                          -- 2: r₀ ← r⁺ mod± 2γ₂
  if rPlus - r₀ = q - 1                                   -- 3: if r⁺ − r₀ = q − 1 then
    then (0, r₀ - 1)                                      -- 4–5: r₁ ← 0; r₀ ← r₀ − 1
    else ((rPlus - r₀) / (2 * γ₂), r₀)                    -- 6: else r₁ ← (r⁺ − r₀)/2γ₂
                                                          -- 8: return (r₁, r₀)

/-- **Algorithm 37** `HighBits(r)`: `r₁` from `Decompose(r)`. -/
def highBits (γ₂ : Nat) (r : Zq) : Int := (decompose γ₂ r).1

/-- **Algorithm 38** `LowBits(r)`: `r₀` from `Decompose(r)`. -/
def lowBits (γ₂ : Nat) (r : Zq) : Int := (decompose γ₂ r).2

/-- **Algorithm 39** `MakeHint(z, r)`: whether adding `z` to `r` alters the high bits of `r`. -/
def makeHint (γ₂ : Nat) (z r : Zq) : Bool :=
  let r₁ := highBits γ₂ r                                 -- 1: r₁ ← HighBits(r)
  let v₁ := highBits γ₂ (r + z)                           -- 2: v₁ ← HighBits(r + z)
  r₁ != v₁                                                -- 3: return [[r₁ ≠ v₁]]

/-- **Algorithm 40** `UseHint(h, r)`: the high bits of `r`, moved by the hint `h` to the
nearest neighbour. The result is in `[0, (q−1)/2γ₂ − 1]`: the standard's bound of
`(q−1)/2γ₂` is one too large, as its errata note. -/
def useHint (γ₂ : Nat) (h : Bool) (r : Zq) : Int :=
  let m : Int := (q - 1) / (2 * γ₂)                       -- 1: m ← (q − 1)/2γ₂
  let (r₁, r₀) := decompose γ₂ r                          -- 2: (r₁, r₀) ← Decompose(r)
  if h ∧ r₀ > 0 then (r₁ + 1) % m                         -- 3: if h = 1 and r₀ > 0 return (r₁ + 1) mod m
  else if h ∧ r₀ ≤ 0 then (r₁ - 1) % m                    -- 4: if h = 1 and r₀ ≤ 0 return (r₁ − 1) mod m
  else r₁                                                 -- 5: return r₁

/-! ## The same functions on vectors of polynomials -/

/-- `Power2Round(t)`: the two vectors `(t₁, t₀)`. -/
def vecPower2Round (t : Array Poly) : Array Poly × Array Poly :=
  (t.map fun f => Poly.ofInts (f.map fun r => (power2Round r).1),
   t.map fun f => Poly.ofInts (f.map fun r => (power2Round r).2))

/-- `HighBits(r)` for a vector `r`. -/
def vecHighBits (γ₂ : Nat) (r : Array Poly) : Array Poly :=
  r.map fun f => Poly.ofInts (f.map (highBits γ₂))

/-- `LowBits(r)` for a vector `r`. -/
def vecLowBits (γ₂ : Nat) (r : Array Poly) : Array Poly :=
  r.map fun f => Poly.ofInts (f.map (lowBits γ₂))

/-- `MakeHint(z, r)` for vectors `z` and `r`. -/
def vecMakeHint (γ₂ : Nat) (z r : Array Poly) : Array HintPoly :=
  Array.zipWith (fun f g => Vector.ofFn fun i => makeHint γ₂ f[i] g[i]) z r

/-- `UseHint(h, r)` for vectors `h` and `r`. -/
def vecUseHint (γ₂ : Nat) (h : Array HintPoly) (r : Array Poly) : Array Poly :=
  Array.zipWith (fun f g => Poly.ofInts (Vector.ofFn fun i => useHint γ₂ f[i] g[i])) h r

/-- The number of ones in a hint. -/
def hintWeight (h : Array HintPoly) : Nat :=
  h.foldl (fun acc f => acc + f.toArray.count true) 0

end MLDSA
