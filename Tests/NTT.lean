import Tests.Harness
import Tests.NTTVectors

/-! # Tests for the NTT and polynomial arithmetic (FIPS 204, §7.5 and §7.6) -/

namespace Tests

open MLDSA

/-- The value of the polynomial `w` at `x`, by Horner's rule. -/
def evaluate (w : Poly) (x : Zq) : Zq := w.toArray.foldr (fun a acc => acc * x + a) 0

def nttTests : TestM Unit := suite "NTT (§7.5, §7.6)" do
  -- FIPS 204, Appendix B: every entry but the unused first one.
  check "zetas = Appendix B (entries 1 to 255)"
    ((zetas.map Fin.val).extract 1 256 == NTTVectors.appendixBZetas.extract 1 256)
  check "BitRev₈ is an involution" ((List.range 256).all fun m => bitRev8 (bitRev8 m) == m)

  for t in [0:20] do
    let f := testPoly s!"f{t}"
    let g := testPoly s!"g{t}"
    check s!"NTT⁻¹(NTT(f)) = f  [#{t}]" (nttInverse (ntt f) == f)
    check s!"NTT(NTT⁻¹(f)) = f  [#{t}]" (ntt (nttInverse f) == f)
    check s!"NTT is linear  [#{t}]" (ntt (f + g) == ntt f + ntt g)
    check s!"NTT⁻¹(NTT(f) ∘ NTT(g)) = f · g in R_q  [#{t}]"
      (nttInverse (multiplyNTT (ntt f) (ntt g)) == Poly.mulSchoolbook f g)

  -- Equation 7.1, as corrected by the errata: NTT(w)[j] = w(ζ^(2·BitRev₈(j)+1)).
  let w := testPoly "w"
  check "NTT(w) lists the values of w at the odd powers of ζ"
    (ntt w == Vector.ofFn fun j => evaluate w (ζ ^ (2 * bitRev8 j.val + 1)))

  -- X · X^255 = X^256 = −1 in R_q.
  let X : Poly := Poly.zero.set 1 1
  let X255 : Poly := Poly.zero.set 255 1
  check "X · X^255 = −1 in R_q (schoolbook)" (Poly.mulSchoolbook X X255 == Poly.zero.set 0 (-1))
  check "X · X^255 = −1 in R_q (via NTT)"
    (nttInverse (multiplyNTT (ntt X) (ntt X255)) == Poly.zero.set 0 (-1))

  -- A 2 × 3 matrix times a vector, against the definition.
  let M := (Array.range 2).map fun i => (Array.range 3).map fun j => testPoly s!"M{i},{j}"
  let v := (Array.range 3).map fun j => testPoly s!"v{j}"
  check "MatrixVectorNTT sums the products of each row"
    (matrixVectorNTT M v == M.map fun row =>
      multiplyNTT row[0]! v[0]! + multiplyNTT row[1]! v[1]! + multiplyNTT row[2]! v[2]!)

end Tests
