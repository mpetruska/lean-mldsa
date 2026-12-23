import MLDSA.Montgomery

/-!
# Why the Montgomery optimization is correct

Like the optimization itself, this file is optional reading. It proves that the product
used in the fast NTT is the right one, for the machine integers that the program computes
with: `mulMontgomery_spec` says that replacing `z · w mod q` by `mulMontgomery` never
changes a value modulo `q`, and never overflows.

That the sums in between do not overflow follows from the bounds in the comments of
`nttMontgomery` and `nttInverseMontgomery`, which are not proved here. The tests compare
both functions with Algorithms 41 and 42, also on the inputs with the largest sums.
-/

namespace MLDSA.Facts

/-- `QINV` is the inverse of `q` modulo `2^32` (Algorithm 49, line 1). -/
theorem qInv_spec : q * 58728449 % 2 ^ 32 = 1 := by decide

/-- Coefficients that double in 8 layers of the inverse NTT still fit into 32 bits. -/
theorem unreduced_sums_fit : 2 ^ 8 * q < 2 ^ 31 := by decide

/-- `montgomeryReduce` computes `(a − t·q)/2^32` with `t = a · QINV mod± 2^32`: none of its
machine operations overflows. (`Int.bmod` is Lean's `mod±`.) -/
theorem montgomeryReduce_toInt (a : Int64) (h₁ : -(2 ^ 31 * q) ≤ a.toInt) (h₂ : a.toInt < 2 ^ 31 * q) :
    (montgomeryReduce a).toInt = (a.toInt - (a.toInt * 58728449).bmod (2 ^ 32) * q) / 2 ^ 32 := by
  have ht : (a.toInt32 * qInv).toInt = (a.toInt * 58728449).bmod (2 ^ 32) := by
    rw [Int32.toInt_mul, Int64.toInt_toInt32, show qInv.toInt = 58728449 by decide, Int.bmod_mul_bmod]
  have hs (x : Int64) : (x >>> 32).toInt = x.toInt / 2 ^ 32 := by
    show (x >>> 32).toBitVec.toInt = x.toBitVec.toInt / 2 ^ 32
    simp [Int64.toBitVec_shiftRight, BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
  simp only [montgomeryReduce, Int64.toInt_toInt32, hs, Int64.toInt_sub, Int64.toInt_mul,
    Int32.toInt_toInt64, ht, show q64.toInt = 8380417 by decide]
  generalize a.toInt = a at *
  simp only [q, Int.bmod_def] at *
  omega

/-- **Algorithm 49 is correct**: `r · 2^32 ≡ a (mod q)` and `−q ≤ r < q`. -/
theorem montgomeryReduce_spec (a : Int64) (h₁ : -(2 ^ 31 * q) ≤ a.toInt) (h₂ : a.toInt < 2 ^ 31 * q) :
    ((montgomeryReduce a).toInt * 2 ^ 32 - a.toInt) % q = 0 ∧
      -q ≤ (montgomeryReduce a).toInt ∧ (montgomeryReduce a).toInt < q := by
  rw [montgomeryReduce_toInt a h₁ h₂]
  simp only [q, Int.bmod_def] at *
  omega

/-- `toMontgomery z` is congruent to `z · 2^32` and lies between `−q/2` and `q/2`. -/
theorem toMontgomery_spec (z : Zq) :
    ((toMontgomery z).toInt - z.val * 2 ^ 32) % q = 0 ∧
      -q < 2 * (toMontgomery z).toInt ∧ 2 * (toMontgomery z).toInt < q := by
  have hv : (z * Zq.ofNat (2 ^ 32)).val = z.val * (2 ^ 32 % 8380417) % 8380417 := rfl
  have hc : (z * Zq.ofNat (2 ^ 32)).centered = modPM (z * Zq.ofNat (2 ^ 32)).val q := rfl
  have hi : (toMontgomery z).toInt = (z * Zq.ofNat (2 ^ 32)).centered.bmod (2 ^ 32) := Int32.toInt_ofInt
  generalize (z * Zq.ofNat (2 ^ 32)).centered = c at *
  generalize (z * Zq.ofNat (2 ^ 32)).val = v at *
  have hc' : -4190208 ≤ c ∧ c ≤ 4190208 ∧ (c - v) % 8380417 = 0 := by
    simp only [modPM, q] at hc
    omega
  rw [hi, Int.bmod_eq_of_le (by omega) (by omega)]
  simp only [q] at *
  omega

/-- **The product in the fast NTT is correct**: for every constant `z` and every 32-bit `w`,
`mulMontgomery` returns a number congruent to `z · w` modulo `q`, between `−q` and `q`. -/
theorem mulMontgomery_spec (z : Zq) (w : Int32) :
    ((mulMontgomery (toMontgomery z) w).toInt - z.val * w.toInt) % q = 0 ∧
      -q ≤ (mulMontgomery (toMontgomery z) w).toInt ∧ (mulMontgomery (toMontgomery z) w).toInt < q := by
  obtain ⟨hz, hz₁, hz₂⟩ := toMontgomery_spec z
  have hw₁ := w.le_toInt
  have hw₂ := w.toInt_lt
  generalize toMontgomery z = zMont at *
  -- The 64-bit product does not overflow, and is in the range of Algorithm 49.
  have hb : (zMont.toInt * w.toInt).natAbs ≤ 4190208 * 2 ^ 31 := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul (by simp only [q] at *; omega) (by omega)
  have hp : (zMont.toInt64 * w.toInt64).toInt = zMont.toInt * w.toInt := by
    rw [Int64.toInt_mul, Int32.toInt_toInt64, Int32.toInt_toInt64]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  obtain ⟨hr, hr₁, hr₂⟩ := montgomeryReduce_spec (zMont.toInt64 * w.toInt64)
    (by rw [hp]; simp only [q]; omega) (by rw [hp]; simp only [q]; omega)
  refine ⟨?_, hr₁, hr₂⟩
  -- zMont = z·2^32 + q·k, so zMont·w = (z·w)·2^32 + q·(k·w), and 2^32 cancels modulo q.
  obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero hz
  have hzw : zMont.toInt * w.toInt = z.val * w.toInt * 2 ^ 32 + q * (k * w.toInt) := by
    rw [show zMont.toInt = z.val * 2 ^ 32 + q * k by omega, Int.add_mul, Int.mul_assoc, Int.mul_assoc,
      Int.mul_comm (2 ^ 32), ← Int.mul_assoc]
  rw [hp, hzw] at hr
  show ((montgomeryReduce _).toInt - _) % _ = 0
  generalize (montgomeryReduce (zMont.toInt64 * w.toInt64)).toInt = r at *
  generalize (z.val : Int) * w.toInt = zw at *
  generalize k * w.toInt = kw at *
  simp only [q] at *
  omega

end MLDSA.Facts
