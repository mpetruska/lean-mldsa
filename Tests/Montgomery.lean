import Tests.Harness

/-!
# Tests for the optional Montgomery optimization (FIPS 204, Appendix A)

The optimized NTT must agree with Algorithms 41 and 42 as the standard writes them. Its
sums are not reduced, so the inputs include those that make them as large as possible.
-/

namespace Tests

open MLDSA

def montgomeryTests : TestM Unit := suite "Montgomery multiplication (Appendix A, optional)" do
  -- Algorithm 49 at the ends of its range, around 0, and on random numbers.
  let limit : Int := 2 ^ 31 * q
  let random := (List.range 1000).map fun (i : Nat) =>
    let B := testBytes s!"a{i}" 8
    ((List.range 8).foldl (fun acc j => 256 * acc + B[j]!.toNat) 0 : Int) % (2 * limit) - limit
  let edges := [-limit, -limit + 1, limit - 1, limit - 2, -(q : Int), q, 2 ^ 31, -2 ^ 31, 2 ^ 32, -2 ^ 32]
  let small := (List.range 21).map fun (i : Nat) => (i : Int) - 10
  check "MontgomeryReduce(a) · 2^32 ≡ a, between −q and q"
    ((edges ++ small ++ random).all fun a =>
      let r := (montgomeryReduce a.toInt64).toInt
      (r * 2 ^ 32 - a) % q == 0 && -(q : Int) ≤ r && r < q)

  let q' : Zq := Zq.ofInt (-1)                                 -- the largest coefficient, q − 1
  let alternating (block : Nat) : Poly :=
    Vector.ofFn fun i => if i.val / block % 2 == 0 then q' else 0
  let inputs : List (String × Poly) :=
    [("0", Poly.zero), ("all coefficients q − 1", Vector.replicate 256 q'),
     ("all coefficients (q − 1)/2", Vector.replicate 256 (Zq.ofNat ((q - 1) / 2)))] ++
    [1, 2, 4, 8, 16, 32, 64, 128].map (fun b => (s!"blocks of {b} coefficients q − 1 and 0", alternating b)) ++
    (List.range 20).map (fun i => (s!"random #{i}", testPoly s!"m{i}"))
  for (name, f) in inputs do
    check s!"nttMontgomery = ntt  [{name}]" (nttMontgomery f == ntt f)
    check s!"nttInverseMontgomery = nttInverse  [{name}]" (nttInverseMontgomery f == nttInverse f)
  -- One nonzero coefficient at a time, so that every constant of the table matters.
  check "both agree on −X^i for every i"
    ((List.range 256).all fun i =>
      let f := Poly.zero.set! i q'
      nttMontgomery f == ntt f && nttInverseMontgomery f == nttInverse f)
  check "fastNTT and fastNTTInverse are the NTT, whatever the switch says"
    (inputs.all fun (_, f) => fastNTT f == ntt f && fastNTTInverse f == nttInverse f)

end Tests
