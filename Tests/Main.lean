import Tests

/-! # Test runner (`lake test`)

The test modules themselves are collected in `Tests.lean`. -/

open Tests

def main : IO UInt32 := do
  let ((), c) ← (do
      hashTests
      encodeTests
      nttTests
      montgomeryTests
      roundTests
      sampleTests
      dsaTests
      rejectionTests
      hashDSATests
      acvpTests
      dilithiumTests : TestM Unit).run {}
  IO.println s!"\n{c.passed} checks passed, {c.failed} failed"
  return if c.failed == 0 then 0 else 1
