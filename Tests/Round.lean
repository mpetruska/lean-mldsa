import Tests.Harness

/-! # Tests for high and low bits and hints (FIPS 204, §7.4) -/

namespace Tests

open MLDSA

def roundTests : TestM Unit := suite "High and low bits, hints (§7.4)" do
  check "mod± for an even modulus: 4 mod± 8 = 4, 5 mod± 8 = −3" (modPM 4 8 == 4 && modPM 5 8 == -3)
  check "mod± for an odd modulus: 2 mod± 5 = 2, 3 mod± 5 = −2" (modPM 2 5 == 2 && modPM 3 5 == -2)
  check "mod± of a negative number: −3 mod± 8 = −3, −4 mod± 8 = 4" (modPM (-3) 8 == -3 && modPM (-4) 8 == 4)
  check "‖·‖∞ counts from both ends of Z_q" ((Zq.ofInt (-7)).norm == 7 && (Zq.ofNat 7).norm == 7)

  -- Power2Round and Decompose, exhaustively over Z_q.
  let mut p2rOk := true
  for r in [0:q] do
    let (r₁, r₀) := power2Round (Zq.ofNat r)
    unless r₁ * 2 ^ d + r₀ == r && -2 ^ (d - 1) < r₀ && r₀ ≤ 2 ^ (d - 1) && 0 ≤ r₁ && r₁ ≤ t₁Max do
      p2rOk := false
  check "Power2Round: r = r₁·2^d + r₀, with both parts in range (all of Z_q)" p2rOk
  for (name, γ₂) in [("(q−1)/88", (q - 1) / 88), ("(q−1)/32", (q - 1) / 32)] do
    let α : Int := 2 * γ₂
    let m : Int := (q - 1) / α
    let mut ok := true
    for r in [0:q] do
      let (r₁, r₀) := decompose γ₂ (Zq.ofNat r)
      -- The sum is r itself, or r − q where the result wraps around to r₁ = 0.
      let sum := r₁ * α + r₀
      unless (sum == r || (r₁ == 0 && sum == r - q)) && -γ₂ ≤ r₀ && r₀ ≤ γ₂ && 0 ≤ r₁ && r₁ < m do
        ok := false
    check s!"Decompose: r ≡ r₁·2γ₂ + r₀, with both parts in range (all of Z_q)  [γ₂ = {name}]" ok
    check s!"Decompose(q − 1) = (0, −1)  [γ₂ = {name}]" (decompose γ₂ (Zq.ofInt (-1)) == (0, -1))
    check s!"HighBits wraps around just above q − 1 − γ₂  [γ₂ = {name}]"
      (highBits γ₂ (Zq.ofInt (-1 - γ₂)) == m - 1 && highBits γ₂ (Zq.ofInt (-γ₂)) == 0)

    -- The purpose of hints: UseHint(MakeHint(z, r), r) = HighBits(r + z) if ‖z‖∞ ≤ γ₂.
    let mut hintOk := true
    let mut boundOk := true
    let mut ones := 0
    let mut count := 0
    for t in [0:40] do
      -- Random r, and r close to a multiple of γ₂, i.e. to the boundaries of HighBits.
      let random := testPoly s!"r{t}"
      let close := (testPolyIn s!"m{t}" 0 (q / γ₂)).map (· * Zq.ofNat γ₂) + testPolyIn s!"e{t}" 2 2
      let z := ((testPolyIn s!"z{t}" γ₂ γ₂).set 0 (Zq.ofNat γ₂)).set 1 (Zq.ofInt (-γ₂))
      for r in [random, close] do
        for i in [0:256] do
          let h := makeHint γ₂ z[i]! r[i]!
          let v := useHint γ₂ h r[i]!
          if v != highBits γ₂ (r[i]! + z[i]!) then hintOk := false
          -- The result is close to r even if the hint is wrong.
          for h in [false, true] do
            let dist := (r[i]! - Zq.ofInt (useHint γ₂ h r[i]! * α)).norm
            if dist > (if h then 2 * γ₂ + 1 else γ₂ + 1) then boundOk := false
          ones := ones + h.toNat
          count := count + 1
    check s!"UseHint(MakeHint(z, r), r) = HighBits(r + z)  [γ₂ = {name}]" hintOk
    check s!"UseHint(h, r)·2γ₂ is close to r  [γ₂ = {name}]" boundOk
    check s!"both hint values occur  [γ₂ = {name}]" (0 < ones && ones < count)

end Tests
