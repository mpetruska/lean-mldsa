import Tests.Harness

/-! # Behavioural tests for HashML-DSA (FIPS 204, §5.4) -/

namespace Tests

open MLDSA

def hashDSATests : TestM Unit := suite "HashML-DSA (§5.4)" do
  -- The three object identifiers that Algorithm 4 spells out.
  for (ph, oid) in [(PreHash.sha2_256, "0609608648016503040201"), (PreHash.sha2_512, "0609608648016503040203"),
      (PreHash.shake128, "060960864801650304020b")] do
    checkBytes s!"the OID of {ph.name} is as in Algorithm 4" ph.oid (Hex.decode! oid)
  check "all object identifiers are different" ((allPreHashes.map (·.oidArc)).eraseDups.length == 12)
  for ph in allPreHashes do
    check s!"{ph.name} is found by its names"
      ((ph.name :: ph.aliases).all fun name => (PreHash.find? name.toLower).map (·.name) == some ph.name)
  checkBytes "the formatted message is 1 ‖ |ctx| ‖ ctx ‖ OID ‖ PH(M)"
    (HashMLDSA.formatMessage .sha2_256 "abc".toUTF8 (ByteArray.mk #[0xAA, 0xBB]))
    (Hex.decode! ("0102aabb" ++ "0609608648016503040201" ++
      "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"))

  for p in allParamSets do
    let (pk, sk) := keyGenInternal p (testBytes s!"ξ {p.name}" 32)
    let M := testBytes "message" 500
    let ctx := testBytes "context" 20
    for ph in allPreHashes do
      let tag := s!"{p.name}, {ph.name}"
      match HashMLDSA.signDeterministic p ph sk M ctx with
      | .error e => check s!"signing succeeds  [{tag}]" false e
      | .ok σ =>
        check s!"the signature is valid  [{tag}]" (HashMLDSA.verify p ph pk M σ ctx)
        check s!"another message or context is rejected  [{tag}]"
          (!HashMLDSA.verify p ph pk (M.push 0) σ ctx && !HashMLDSA.verify p ph pk M σ)
        check s!"no other pre-hash function accepts it  [{tag}]"
          (allPreHashes.all fun other => other.name == ph.name || !HashMLDSA.verify p other pk M σ ctx)
        -- Domain separation: nor does ML-DSA, for the message or for what follows ctx in M'.
        check s!"ML-DSA does not accept it  [{tag}]"
          (!verify p pk M σ ctx && !verify p pk (ph.oid ++ ph.digest M) σ ctx)

    let long := testBytes "long" 256
    let σ := signInternal p sk (HashMLDSA.formatMessage .sha2_512 M long) zeroRnd
    check s!"Sign refuses a context of 256 bytes  [{p.name}]"
      (HashMLDSA.signDeterministic p .sha2_512 sk M long matches .error _)
    check s!"Verify returns false for a context of 256 bytes  [{p.name}]"
      (verifyInternal p pk (HashMLDSA.formatMessage .sha2_512 M long) σ && !HashMLDSA.verify p .sha2_512 pk M σ long)
    let σ ← HashMLDSA.sign p .shake256 sk M ctx
    check s!"a signature with fresh randomness is valid  [{p.name}]" (HashMLDSA.verify p .shake256 pk M σ ctx)

end Tests
