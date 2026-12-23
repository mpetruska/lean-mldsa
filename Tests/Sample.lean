import Tests.Harness

/-! # Tests for pseudorandom sampling (FIPS 204, §7.1 and §7.3) -/

namespace Tests

open MLDSA

/-- Whether all coefficients of `w` are in `[−a, b]`. -/
def inRange (w : Poly) (a b : Nat) : Bool := w.toArray.all fun x => -(a : Int) ≤ x.centered && x.centered ≤ b

def sampleTests : TestM Unit := suite "Pseudorandom sampling (§7.1, §7.3)" do
  -- Algorithm 14, around q − 1 = 0x7FE000.
  check "CoeffFromThreeBytes accepts q − 1" (coeffFromThreeBytes 0x00 0xE0 0x7F == some (Zq.ofInt (-1)))
  check "CoeffFromThreeBytes rejects q" (coeffFromThreeBytes 0x01 0xE0 0x7F == none)
  check "CoeffFromThreeBytes ignores the top bit"
    (coeffFromThreeBytes 0x00 0xE0 0xFF == some (Zq.ofInt (-1)) && coeffFromThreeBytes 1 2 0x83 == some (Zq.ofNat 0x030201))

  -- Algorithm 15: every accepted value occurs equally often, for all 16 inputs.
  for (η, times) in [(2, 3), (4, 1)] do
    let values := (List.range 16).filterMap (coeffFromHalfByte η)
    check s!"CoeffFromHalfByte is uniform on [−{η}, {η}]"
      (values.length == times * (2 * η + 1) &&
        (List.range (2 * η + 1)).all fun i => values.count (Zq.ofInt (i - η)) == times)

  for p in allParamSets do
    let seed := testBytes s!"seed {p.name}" 64
    for t in [0:10] do
      let c := sampleInBall p (testBytes s!"ball{t}" p.cTildeLen)
      check s!"SampleInBall: τ coefficients are ±1, the others 0  [{p.name} #{t}]"
        (inRange c 1 1 && c.toArray.count 0 == 256 - p.τ)
    let (s₁, s₂) := expandS p seed
    check s!"ExpandS gives ℓ and k polynomials  [{p.name}]" (s₁.size == p.ℓ && s₂.size == p.k)
    check s!"ExpandS: coefficients are in [−η, η], and all values occur  [{p.name}]"
      ((s₁ ++ s₂).all fun s => inRange s p.η p.η &&
        (List.range (2 * p.η + 1)).all fun i => s.contains (Zq.ofInt (i - p.η)))
    check s!"ExpandS: all polynomials are different  [{p.name}]"
      ((s₁ ++ s₂).toList.eraseDups.length == p.ℓ + p.k)
    let y := expandMask p seed 7
    check s!"ExpandMask: ℓ polynomials with coefficients in [−γ₁ + 1, γ₁]  [{p.name}]"
      (y.size == p.ℓ && y.all fun f => inRange f (p.γ₁ - 1) p.γ₁)
    check s!"ExpandMask(ρ, μ + 1) is ExpandMask(ρ, μ) moved by one  [{p.name}]"
      ((expandMask p seed 8).extract 0 (p.ℓ - 1) == y.extract 1 p.ℓ)
    let ρ := seed.extract 0 32
    let A := expandA p ρ
    check s!"ExpandA gives a k × ℓ matrix  [{p.name}]" (A.size == p.k && A.all (·.size == p.ℓ))
    check s!"ExpandA: the seed of Â[2, 1] is ρ ‖ 1 ‖ 2  [{p.name}]"
      (A[2]![1]! == rejNTTPoly ((ρ.push 1).push 2) && A[2]![1]! != A[1]![2]!)

end Tests
