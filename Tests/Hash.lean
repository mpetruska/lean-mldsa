import Tests.Harness
import Tests.HashVectors

/-! # Tests for SHA-2, SHA-3, SHAKE and the functions `H` and `G` -/

namespace Tests

open MLDSA MLDSA.Keccak Tests.HashVectors

def hashTests : TestM Unit := suite "SHA-2, SHA-3 and SHAKE (FIPS 180-4, FIPS 202)" do
  -- Every pre-hash function of HashML-DSA, found by its name.
  for (name, len, digest) in digests do
    match PreHash.find? name with
    | some ph => checkBytes s!"{name}, {len} bytes" (ph.digest (message len)) (Hex.decode! digest)
    | none    => check s!"{name} is known" false
  check "there are vectors for all pre-hash functions"
    (allPreHashes.all fun ph => digests.any (·.1 == ph.name))
  checkBytes "SHAKE128, 400-byte output" (shake128 (message 5) 400) (Hex.decode! shake128Long)
  checkBytes "SHAKE256, 300-byte output" (shake256 (message 5) 300) (Hex.decode! shake256Long)

  -- The incremental interface: absorbing in pieces and squeezing in pieces must
  -- give the same stream as a single call (FIPS 204, §3.7).
  let m := message 200
  let mut ctx := G.absorb (G.absorb G.init (m.extract 0 50)) (m.extract 50 200)
  let mut stream := ByteArray.empty
  for _ in [0:200] do
    let (ctx', s) := G.squeeze ctx 3
    ctx := ctx'
    stream := stream ++ s
  checkBytes "G: chunked absorb + 3-byte squeezes = SHAKE128" stream (shake128 m 600)
  ctx := H.absorb (H.absorb H.init (m.extract 0 137)) (m.extract 137 200)
  stream := ByteArray.empty
  for len in [8, 1, 1, 127, 136, 27] do
    let (ctx', s) := H.squeeze ctx len
    ctx := ctx'
    stream := stream ++ s
  checkBytes "H: chunked absorb + squeezes = SHAKE256" stream (shake256 m 300)
  checkBytes "H(str, ℓ) = SHAKE256(str, 8ℓ)" (H m 64) (shake256 m 64)
  checkBytes "G(str, ℓ) = SHAKE128(str, 8ℓ)" (G m 64) (shake128 m 64)

end Tests
