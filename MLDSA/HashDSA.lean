import MLDSA.DSA
import MLDSA.SHA2

/-!
# HashML-DSA (FIPS 204, §5.4)

"Pre-hash" ML-DSA signs a digest of the message instead of the message itself,
for the case that hashing a large message with SHAKE256 inside the signing module is
too slow. The name of the hash function (its object identifier) is signed with the
digest, and the first byte of the formatted message is 1 instead of 0, so no
HashML-DSA signature is also valid for ML-DSA. FIPS 204 prefers the "pure" version.

* `HashMLDSA.sign`   - Algorithm 4 (`HashMLDSA.signDeterministic` is its deterministic variant)
* `HashMLDSA.verify` - Algorithm 5

The standard spells out the cases SHA-256, SHA-512 and SHAKE128 and leaves the list
open. `allPreHashes` has the twelve approved functions that NIST's test vectors cover.
To keep the security strength of a parameter set, the digest should have at least `2λ`
bits (§5.4), which not all of them have. As in the test vectors, any combination is accepted.
-/

namespace MLDSA

/-- A pre-hash function `PH`. -/
structure PreHash where
  /-- The name used by NIST's ACVP. -/
  name    : String
  /-- Other names accepted by `PreHash.find?`. -/
  aliases : List String
  /-- The last number of the object identifier `2.16.840.1.101.3.4.2.x`. -/
  oidArc  : UInt8
  /-- The hash function, with a fixed output length. -/
  digest  : ByteArray → ByteArray

namespace PreHash

/-- The DER encoding of the object identifier: tag `06`, length 9, and the identifier. -/
def oid (ph : PreHash) : ByteArray :=
  ByteArray.mk #[0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, ph.oidArc]

def sha2_224     : PreHash := ⟨"SHA2-224",     ["SHA-224", "SHA224"],         4,  SHA2.sha224⟩
def sha2_256     : PreHash := ⟨"SHA2-256",     ["SHA-256", "SHA256"],         1,  SHA2.sha256⟩
def sha2_384     : PreHash := ⟨"SHA2-384",     ["SHA-384", "SHA384"],         2,  SHA2.sha384⟩
def sha2_512     : PreHash := ⟨"SHA2-512",     ["SHA-512", "SHA512"],         3,  SHA2.sha512⟩
def sha2_512_224 : PreHash := ⟨"SHA2-512/224", ["SHA-512/224", "SHA512-224"], 5,  SHA2.sha512_224⟩
def sha2_512_256 : PreHash := ⟨"SHA2-512/256", ["SHA-512/256", "SHA512-256"], 6,  SHA2.sha512_256⟩
def sha3_224     : PreHash := ⟨"SHA3-224",     [],                            7,  Keccak.sha3_224⟩
def sha3_256     : PreHash := ⟨"SHA3-256",     [],                            8,  Keccak.sha3_256⟩
def sha3_384     : PreHash := ⟨"SHA3-384",     [],                            9,  Keccak.sha3_384⟩
def sha3_512     : PreHash := ⟨"SHA3-512",     [],                            10, Keccak.sha3_512⟩

/-- SHAKE128 with 256 bits of output (Algorithm 4, line 19). -/
def shake128     : PreHash := ⟨"SHAKE-128",    ["SHAKE128"],                  11, (Keccak.shake128 · 32)⟩

/-- SHAKE256 with 512 bits of output. -/
def shake256     : PreHash := ⟨"SHAKE-256",    ["SHAKE256"],                  12, (Keccak.shake256 · 64)⟩

end PreHash

/-- Every supported pre-hash function. -/
def allPreHashes : List PreHash :=
  [.sha2_224, .sha2_256, .sha2_384, .sha2_512, .sha2_512_224, .sha2_512_256,
   .sha3_224, .sha3_256, .sha3_384, .sha3_512, .shake128, .shake256]

/-- Look a pre-hash function up by name or alias, ignoring case. -/
def PreHash.find? (name : String) : Option PreHash :=
  allPreHashes.find? fun ph => (ph.name :: ph.aliases).any (·.toLower == name.toLower)

namespace HashMLDSA

/-- The formatted message of HashML-DSA (Algorithm 4, lines 10 to 23, and Algorithm 5,
lines 5 to 18): `M' = 1 ‖ |ctx| ‖ ctx ‖ OID ‖ PH(M)`. -/
def formatMessage (ph : PreHash) (M ctx : ByteArray) : ByteArray :=
  integerToBytes 1 1 ++ integerToBytes ctx.size 1 ++ ctx ++ ph.oid ++ ph.digest M

/-- **Algorithm 4** with `rnd` as an explicit argument. -/
def signDerand (p : ParamSet) (ph : PreHash) (sk M ctx rnd : ByteArray) : Except String ByteArray := do
  checkSignInputs p sk ctx rnd                            -- 1–3: if |ctx| > 255 then return ⊥
  let M' := formatMessage ph M ctx                        -- 10–23: M' ← 1 ‖ |ctx| ‖ ctx ‖ OID ‖ PH_M
  return signInternal p sk M' rnd                         -- 24–25: return ML-DSA.Sign_internal(sk, M', rnd)

/-- **Algorithm 4** `HashML-DSA.Sign(sk, M, ctx, PH)`: sign `M`, in the default "hedged"
variant. -/
def sign (p : ParamSet) (ph : PreHash) (sk M : ByteArray) (ctx : ByteArray := ByteArray.empty) :
    IO ByteArray := do
  let rnd ← randomBytes 32                                -- 5–8: rnd ←$ B^32, or return ⊥
  IO.ofExcept (signDerand p ph sk M ctx rnd)

/-- **Algorithm 4**, the optional deterministic variant: `rnd` is 32 zero bytes. -/
def signDeterministic (p : ParamSet) (ph : PreHash) (sk M : ByteArray)
    (ctx : ByteArray := ByteArray.empty) : Except String ByteArray :=
  signDerand p ph sk M ctx zeroRnd

/-- **Algorithm 5** `HashML-DSA.Verify(pk, M, σ, ctx, PH)`: whether `σ` is a valid
signature of `M`. -/
def verify (p : ParamSet) (ph : PreHash) (pk M σ : ByteArray) (ctx : ByteArray := ByteArray.empty) :
    Bool :=
  if ctx.size > 255 then false                            -- 1–3: if |ctx| > 255 then return false
  else verifyInternal p pk (formatMessage ph M ctx) σ     -- 5–19: return ML-DSA.Verify_internal(pk, M', σ)

end HashMLDSA

end MLDSA
