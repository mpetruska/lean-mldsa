import MLDSA.Field

/-!
# Polynomials (FIPS 204, §2.3 and §2.4)

FIPS 204 works in the rings `R = Z[X] / (X^256 + 1)` and `R_q = Z_q[X] / (X^256 + 1)`.
A polynomial `w = w₀ + w₁X + ⋯ + w₂₅₅X²⁵⁵` is stored as its vector of coefficients
in `Z_q`. That covers `R` as well, since ML-DSA only uses elements of `R` with
coefficients in `(−q/2, q/2)` (see `MLDSA.Field`). The same type is used for elements
of the NTT domain `T_q`, whose names carry a hat in FIPS 204 (`ŵ`) and end in `Hat`
here.

A *vector* of polynomials is an `Array Poly`, and the `k × ℓ` matrix `Â` is an
`Array (Array Poly)` stored row by row.
-/

namespace MLDSA

/-- An element of `R_q` (or `R`, or `T_q`): 256 coefficients in `Z_q`. -/
abbrev Poly := Vector Zq 256

/-- An element of `R_2`: a polynomial whose coefficients are bits. The hint `h` is a
vector of `k` of them. -/
abbrev HintPoly := Vector Bool 256

namespace Poly

/-- The zero polynomial. -/
def zero : Poly := Vector.replicate 256 0

/-- Coefficient-wise addition. In `T_q`, this is **Algorithm 44** `AddNTT(â, b̂)`. -/
def add (f g : Poly) : Poly := Vector.ofFn fun i => f[i] + g[i]

/-- Coefficient-wise subtraction. -/
def sub (f g : Poly) : Poly := Vector.ofFn fun i => f[i] - g[i]

/-- Coefficient-wise negation. -/
def neg (f : Poly) : Poly := f.map (- ·)

instance : Add Poly := ⟨add⟩
instance : Sub Poly := ⟨sub⟩
instance : Neg Poly := ⟨neg⟩

/-- Schoolbook multiplication in `R_q = Z_q[X] / (X^256 + 1)`, using `X^256 = −1`.
This is *not* used by ML-DSA itself (which multiplies in the NTT domain); it
serves as a reference against which the NTT-based multiplication is tested. -/
def mulSchoolbook (f g : Poly) : Poly := Id.run do
  let mut h : Array Zq := Array.replicate 256 0
  for i in [0:256] do
    for j in [0:256] do
      let prod := f[i]! * g[j]!
      if i + j < 256
        then h := h.set! (i + j) (h[i + j]! + prod)
        else h := h.set! (i + j - 256) (h[i + j - 256]! - prod)   -- X^256 = −1
  return Vector.ofFn fun i => h[i]!

/-- The polynomial with the given integer coefficients, reduced modulo `q`. -/
def ofInts (w : Vector Int 256) : Poly := w.map Zq.ofInt

/-- `‖w‖∞ = max ‖wᵢ‖∞`, the largest absolute value of a coefficient `mod± q`. -/
def norm (w : Poly) : Nat := w.foldl (fun acc a => max acc a.norm) 0

end Poly

/-! ## Vectors of polynomials -/

/-- The sum of two vectors. In `T_q`, this is **Algorithm 46** `AddVectorNTT(v̂, ŵ)`. -/
def vecAdd (v w : Array Poly) : Array Poly := Array.zipWith (· + ·) v w

/-- The difference of two vectors. -/
def vecSub (v w : Array Poly) : Array Poly := Array.zipWith (· - ·) v w

/-- `‖v‖∞ = max ‖v[i]‖∞`. -/
def vecNorm (v : Array Poly) : Nat := v.foldl (fun acc w => max acc w.norm) 0

end MLDSA
