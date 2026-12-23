import MLDSA.Params

/-!
# The field `Z_q` (FIPS 204, §2.3)

Elements of `Z_q` are represented by Lean's `Fin q`, i.e. a natural number
in `[0, q)` together with a proof that it is in range. The core library
already implements modular `+`, `-`, `*` and negation on `Fin q`, so every
arithmetic operation below is automatically reduced modulo `q`.

FIPS 204 also works with small *signed* integers: the coefficients of the private
key, of the mask `y` and of the response `z`. They are stored in `Z_q` too, a
negative `x` as `q + x`. All their ranges lie well inside `(−q/2, q/2)`, so
`Zq.centered` (the standard's `mod± q`) recovers the signed value.
-/

namespace MLDSA

instance : NeZero q := ⟨by decide⟩

/-- The field `Z_q` with `q = 8380417`. -/
abbrev Zq := Fin q

/-- `m mod± α`: the unique integer `m'` with `−⌈α/2⌉ < m' ≤ ⌊α/2⌋` that is congruent
to `m` modulo `α` (FIPS 204, §2.3). -/
def modPM (m : Int) (α : Nat) : Int :=
  let r := m % (α : Int)                       -- in [0, α), also for negative m
  if r > (α : Int) / 2 then r - α else r

namespace Zq

/-- Reduce a natural number modulo `q`. -/
def ofNat (x : Nat) : Zq := ⟨x % q, Nat.mod_lt _ (by decide)⟩

/-- Reduce an integer modulo `q` (the result is in `[0, q)` even for negative `x`). -/
def ofInt (x : Int) : Zq := ofNat (x % (q : Int)).toNat

/-- `a mod± q`: the representative of `a` in `[−(q−1)/2, (q−1)/2]`. -/
def centered (a : Zq) : Int := modPM a.val q

/-- `‖a‖∞ = |a mod± q|`, the distance of `a` from 0 in `Z_q`. -/
def norm (a : Zq) : Nat := a.centered.natAbs

/-- `a ^ e` in `Z_q`, by square-and-multiply. -/
def pow (a : Zq) (e : Nat) : Zq :=
  if e = 0
    then 1
    else
      let h := pow (a * a) (e / 2)
      if e % 2 = 0 then h else a * h
termination_by e
decreasing_by omega

instance : HPow Zq Nat Zq := ⟨pow⟩

end Zq

end MLDSA
