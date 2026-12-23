import MLDSA.Keccak

/-!
# Cryptographic functions used by ML-DSA (FIPS 204, §3.7)

ML-DSA uses two extendable-output functions, `H` for everything except the
matrix `A`, and the faster `G` for `A`:

| FIPS 204 | Definition |
|----------|------------|
| `H(str, ℓ)` | `SHAKE256(str, 8ℓ)` (ℓ bytes) |
| `G(str, ℓ)` | `SHAKE128(str, 8ℓ)` (ℓ bytes) |
| `H.Init`, `H.Absorb`, `H.Squeeze` | the same function, incrementally |
| `G.Init`, `G.Absorb`, `G.Squeeze` | the same function, incrementally |

ML-DSA only ever calls `G` incrementally.
-/

namespace MLDSA

open Keccak

/-- `H(str, ℓ) = SHAKE256(str, 8ℓ)`. -/
def H (str : ByteArray) (ℓ : Nat) : ByteArray := shake256 str ℓ

/-- `G(str, ℓ) = SHAKE128(str, 8ℓ)`. -/
def G (str : ByteArray) (ℓ : Nat) : ByteArray := shake128 str ℓ

/-- `H.Init()`: an incremental SHAKE256 context. -/
def H.init : Sponge := Sponge.init 136 0x1F

/-- `G.Init()`: an incremental SHAKE128 context. -/
def G.init : Sponge := Sponge.init 168 0x1F

/-- `H.Absorb(ctx, str)`. -/
def H.absorb (ctx : Sponge) (str : ByteArray) : Sponge := ctx.absorb str

/-- `G.Absorb(ctx, str)`. -/
def G.absorb (ctx : Sponge) (str : ByteArray) : Sponge := ctx.absorb str

/-- `H.Squeeze(ctx, ℓ)`: returns the updated context and `ℓ` output bytes. -/
def H.squeeze (ctx : Sponge) (ℓ : Nat) : Sponge × ByteArray := ctx.squeeze ℓ

/-- `G.Squeeze(ctx, ℓ)`: returns the updated context and `ℓ` output bytes. -/
def G.squeeze (ctx : Sponge) (ℓ : Nat) : Sponge × ByteArray := ctx.squeeze ℓ

end MLDSA
