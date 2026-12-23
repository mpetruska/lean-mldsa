import MLDSA.NTT

/-!
# Montgomery multiplication (FIPS 204, Appendix A): an OPTIONAL optimization

**Nothing in ML-DSA depends on this file.** It computes the same NTT as Algorithms 41
and 42 in `MLDSA.NTT`, only faster. To understand ML-DSA, read those and skip this file.
To do without the optimization, set `useMontgomery` below to `false`: every key and every
signature stays the same.

* `montgomeryReduce`     - Algorithm 49
* `nttMontgomery`        - Algorithm 41, with Montgomery multiplication
* `nttInverseMontgomery` - Algorithm 42, with Montgomery multiplication

## The idea

A product modulo `q` normally needs a division by `q`, which is slow. Algorithm 49 instead
divides by `2^32`, which only means dropping the low half of a 64-bit number. The price is
an unwanted factor: its result is `a · 2^(−32) mod q` rather than `a mod q`.

In the NTT, one factor of every product is a constant `z`. So the table of constants holds
`z · 2^32 mod q` (the *Montgomery form* of `z`) and the two powers of 2 cancel:

    montgomeryReduce ((z · 2^32) · w)  ≡  z · 2^32 · w · 2^(−32)  =  z · w   (mod q)

The coefficients `w` themselves are never converted.

The second saving is that sums and differences are not reduced at all. The coefficients
are signed 32-bit integers, and `256 · q < 2^31` leaves enough room for them to grow
through all 8 layers of the NTT (see the comments at the two functions).

`MultiplyNTT` (Algorithm 45) stays as it is: both of its factors vary, so
the unwanted powers of 2 would have to be removed separately, and nothing would be gained.

## What it gains

In compiled Lean, one NTT takes about 25% less time and one inverse NTT about 15% less. But
most of the time of ML-DSA goes into SHAKE, so signing gets only 1 to 3% faster, and the
change in key generation and verification is too small to measure. The optimization matters
much more in C or assembly, for which Appendix A was written.
-/

namespace MLDSA

/-- `q` as a 64-bit integer. -/
def q64 : Int64 := 8380417

/-- `QINV = q⁻¹ mod 2^32` (Algorithm 49, line 1). -/
def qInv : Int32 := 58728449

/-- **Algorithm 49** `MontgomeryReduce(a)`: for `−2^31·q ≤ a < 2^31·q`, returns `r` with
`r ≡ a · 2^(−32) (mod q)` and `−q ≤ r < q`.

`t` is chosen so that `t·q` has the same low 32 bits as `a`. Then `a − t·q` is divisible
by `2^32`, and it is still congruent to `a` modulo `q`.

As in NIST's errata to Appendix A, `t` is the *signed* 32-bit number with these bits, which
gives the bound `q` for the result (the standard says `2q`). `MLDSA.MontgomeryFacts` has a
proof of all this. -/
def montgomeryReduce (a : Int64) : Int32 :=
  let t : Int32 := a.toInt32 * qInv                       -- 1–2: t ← ((a mod 2^32) · QINV) mod 2^32
  ((a - t.toInt64 * q64) >>> 32).toInt32                  -- 3–4: return (a − t·q)/2^32

/-- The product `z · w mod q`, where `zMont = z · 2^32 mod q` is in Montgomery form and `w`
is not. The result is between `−q` and `q`. -/
def mulMontgomery (zMont w : Int32) : Int32 := montgomeryReduce (zMont.toInt64 * w.toInt64)

/-- The Montgomery form `z · 2^32 mod± q` of a constant `z`. -/
def toMontgomery (z : Zq) : Int32 := (z * Zq.ofNat (2 ^ 32)).centered.toInt32

/-- The table `zetas` in Montgomery form. -/
def zetasMontgomery : Array Int32 := zetas.map toMontgomery

/-- **Algorithm 41** `NTT(w)` with Montgomery multiplication; compare `ntt`.

`t` is between `−q` and `q`, so each of the 8 layers adds at most `q` to the absolute
value of a coefficient. It never exceeds `9q`, and only the last line reduces modulo `q`. -/
def nttMontgomery (w : Poly) : Poly := Id.run do
  let mut wHat := w.toArray.map (·.val.toInt32)           -- 1–3: ŵ[j] ← wⱼ
  let mut m := 0                                          -- 4: m ← 0
  let mut len := 128                                      -- 5: len ← 128
  while len ≥ 1 do                                        -- 6: while len ≥ 1 do
    let mut start := 0                                    -- 7:   start ← 0
    while start < 256 do                                  -- 8:   while start < 256 do
      m := m + 1                                          -- 9:     m ← m + 1
      let z := zetasMontgomery[m]!                        -- 10:    z ← zetas[m] · 2^32
      for j in [start:start + len] do                     -- 11:    for j from start to start + len − 1 do
        let t := mulMontgomery z wHat[j + len]!           -- 12:      t ← MontgomeryReduce(z · ŵ[j + len])
        wHat := wHat.set! (j + len) (wHat[j]! - t)        -- 13:      ŵ[j + len] ← ŵ[j] − t   (not reduced)
        wHat := wHat.set! j (wHat[j]! + t)                -- 14:      ŵ[j] ← ŵ[j] + t         (not reduced)
      start := start + 2 * len                            -- 16:    start ← start + 2·len
    len := len / 2                                        -- 18:  len ← ⌊len/2⌋
  return Vector.ofFn fun j => Zq.ofInt wHat[j]!.toInt     -- 20: return ŵ mod q

/-- **Algorithm 42** `NTT⁻¹(ŵ)` with Montgomery multiplication; compare `nttInverse`.

Here each of the 8 layers can double the absolute value of a coefficient, from less than
`q` to less than `256·q`, which is still less than `2^31`. The final multiplication by `f`
brings it back below `q`. -/
def nttInverseMontgomery (wHat : Poly) : Poly := Id.run do
  let mut w := wHat.toArray.map (·.val.toInt32)           -- 1–3: wⱼ ← ŵ[j]
  let mut m := 256                                        -- 4: m ← 256
  let mut len := 1                                        -- 5: len ← 1
  while len < 256 do                                      -- 6: while len < 256 do
    let mut start := 0                                    -- 7:   start ← 0
    while start < 256 do                                  -- 8:   while start < 256 do
      m := m - 1                                          -- 9:     m ← m − 1
      let z := -zetasMontgomery[m]!                       -- 10:    z ← −zetas[m] · 2^32
      for j in [start:start + len] do                     -- 11:    for j from start to start + len − 1 do
        let t := w[j]!                                    -- 12:      t ← wⱼ
        w := w.set! j (t + w[j + len]!)                   -- 13:      wⱼ ← t + wⱼ₊ₗₑₙ         (not reduced)
        w := w.set! (j + len) (t - w[j + len]!)           -- 14:      wⱼ₊ₗₑₙ ← t − wⱼ₊ₗₑₙ     (not reduced)
        w := w.set! (j + len) (mulMontgomery z w[j + len]!)
                                                          -- 15:      wⱼ₊ₗₑₙ ← MontgomeryReduce(z · wⱼ₊ₗₑₙ)
      start := start + 2 * len                            -- 17:    start ← start + 2·len
    len := 2 * len                                        -- 19:  len ← 2·len
  let f := toMontgomery 8347681                           -- 21: f ← 256⁻¹ · 2^32 mod q
  return Vector.ofFn fun j => Zq.ofInt (mulMontgomery f w[j]!).toInt
                                                          -- 22–25: return MontgomeryReduce(f · wⱼ) mod q

/-! ## The switch

ML-DSA (`MLDSA.DSA`) calls the NTT through the functions below, and this is the only
place where the optimization is turned on. -/

/-- Whether to use the optional optimization of this file. With `false`, ML-DSA runs
Algorithms 41 and 42 as the standard writes them. Only the speed changes, not the results. -/
def useMontgomery : Bool := true

/-- `NTT(w)`, with or without the optimization. -/
def fastNTT (w : Poly) : Poly := if useMontgomery then nttMontgomery w else ntt w

/-- `NTT⁻¹(ŵ)`, with or without the optimization. -/
def fastNTTInverse (wHat : Poly) : Poly := if useMontgomery then nttInverseMontgomery wHat else nttInverse wHat

/-- Apply the NTT to every entry of a vector. -/
def vecNTT (v : Array Poly) : Array Poly := v.map fastNTT

/-- Apply the inverse NTT to every entry of a vector. -/
def vecNTTInverse (vHat : Array Poly) : Array Poly := vHat.map fastNTTInverse

end MLDSA
