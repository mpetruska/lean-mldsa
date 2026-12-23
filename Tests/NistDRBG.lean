import Tests.AES

/-!
# The random-number generator of NIST's known-answer files

NIST's PQC submissions produced their known-answer files (`PQCsignKAT_*.rsp`) with
`PQCgenKAT_sign.c`, which takes all randomness from `rng.c`: AES-256 CTR_DRBG
(NIST SP 800-90A) without a derivation function or prediction resistance. This
is a direct transcription of `rng.c`:

* `randombytes_init` seeds the state from 48 bytes of entropy;
* each `randombytes` call encrypts successive counter values `V` and then runs
  the update function once.

A known-answer file has 100 test cases. Their seeds (48 bytes) and messages are drawn from
a master generator seeded with the bytes `0, 1, …, 47`. Each test case then reseeds the
generator with its own seed, and the signature scheme draws its randomness from it.
-/

namespace Tests.NistDRBG

structure DRBG where
  key : ByteArray     -- 32 bytes
  v   : ByteArray     -- 16 bytes, a big-endian counter

namespace DRBG

/-- `V ← (V + 1) mod 2¹²⁸`. -/
def increment (v : ByteArray) : ByteArray := Id.run do
  let mut v := v
  for i in [0:16] do
    v := v.set! (15 - i) (v[15 - i]! + 1)
    if v[15 - i]! != 0 then break                         -- no carry into the next byte
  return v

/-- `AES256_CTR_DRBG_Update(provided_data, Key, V)`: three counter blocks, XORed
with the 48 bytes of `provided` if given, become the new key and `V`. -/
def update (provided : Option ByteArray) (s : DRBG) : DRBG := Id.run do
  let mut v := s.v
  let mut temp := ByteArray.empty
  for _ in [0:3] do
    v := increment v
    temp := temp ++ AES.encryptBlock s.key v
  if let some data := provided then
    temp := ByteArray.mk ((Array.range 48).map fun i => temp[i]! ^^^ data[i]!)
  return { key := temp.extract 0 32, v := temp.extract 32 48 }

/-- `randombytes_init(entropy_input, NULL, 256)`. -/
def init (entropy : ByteArray) : DRBG :=
  update (some entropy) { key := ByteArray.mk (Array.replicate 32 0), v := ByteArray.mk (Array.replicate 16 0) }

/-- `randombytes(x, n)`: the next `n` bytes, and the updated state. -/
def generate (s : DRBG) (n : Nat) : DRBG × ByteArray := Id.run do
  let mut v := s.v
  let mut out := ByteArray.empty
  while out.size < n do
    v := increment v
    out := out ++ AES.encryptBlock s.key v
  return (update none { s with v := v }, out.extract 0 n)

end DRBG

end Tests.NistDRBG
