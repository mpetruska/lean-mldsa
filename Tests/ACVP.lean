import Tests.Harness

/-!
# NIST ACVP known-answer tests

Runs the test vectors in `test/vectors/acvp-*.txt`, which `scripts/FetchACVP.lean`
(`lake exe fetch_acvp`) extracts from the NIST ACVP-Server repository. Each line
is one test case; see that file for the format.
-/

namespace Tests

open MLDSA

/-- The directory holding the vector files: `$MLDSA_VECTORS`, or `test/vectors`
relative to the working directory (the package root under `lake test`). -/
def vectorDir : IO System.FilePath := do
  return (← IO.getEnv "MLDSA_VECTORS").getD "test/vectors"

/-- Read the non-comment, non-empty lines of a vector file, split on spaces. -/
def readVectors (name : String) : IO (Array (Array String)) := do
  let path := (← vectorDir) / name
  let lines ← IO.FS.lines path
  return lines.filterMap fun l =>
    let l := l.trimAscii.toString
    if l.isEmpty || l.startsWith "#" then none
    else some ((l.splitOn " ").toArray)

/-- Run `f` on every line of a vector file, whose first field must be `kind`. -/
def forVectors (file kind : String) (count : Nat) (f : String → ParamSet → Array String → TestM Unit) :
    TestM Unit := do
  let rows ← readVectors file
  check s!"{file} is not empty" (rows.size > 0)
  for row in rows do
    match row[0]?, row[1]?, row[2]?.bind ParamSet.ofString? with
    | some k, some tcId, some p =>
      if k == kind && row.size == 3 + count then f tcId p (row.extract 3 row.size)
      else check s!"{file}: unexpected record {k} with {row.size} fields" false
    | _, _, _ => check s!"{file}: malformed line" false (" ".intercalate (row.toList.take 3))

/-- A hex field of a vector file, where `-` is the empty byte string. -/
def field (s : String) : ByteArray := if s == "-" then ByteArray.empty else Hex.decode! s

/-- Sign through the interface that a vector names. -/
def acvpSign (p : ParamSet) (interface : String) (sk m ctx rnd : ByteArray) : Except String ByteArray :=
  match interface with
  | "pure"     => signDerand p sk m ctx rnd
  | "internal" => return signInternal p sk m rnd
  | "mu"       => return signMu p sk m rnd
  | hash       => match PreHash.find? hash with
    | some ph => HashMLDSA.signDerand p ph sk m ctx rnd
    | none    => throw s!"unknown pre-hash function {hash}"

/-- Verify through the interface that a vector names. -/
def acvpVerify (p : ParamSet) (interface : String) (pk m σ ctx : ByteArray) : Except String Bool :=
  match interface with
  | "pure"     => return verify p pk m σ ctx
  | "internal" => return verifyInternal p pk m σ
  | "mu"       => return verifyMu p pk m σ
  | hash       => match PreHash.find? hash with
    | some ph => return HashMLDSA.verify p ph pk m σ ctx
    | none    => throw s!"unknown pre-hash function {hash}"

def acvpTests : TestM Unit := do
  suite "NIST ACVP vectors: key generation" do
    forVectors "acvp-keygen.txt" "keygen" 3 fun tc p f => do
      let (pk, sk) := keyGenInternal p (field f[0]!)
      checkBytes s!"keyGen tcId {tc} ({p.name}): pk" pk (field f[1]!)
      checkBytes s!"keyGen tcId {tc} ({p.name}): sk" sk (field f[2]!)
  suite "NIST ACVP vectors: signing" do
    forVectors "acvp-siggen.txt" "siggen" 6 fun tc p f => do
      let rnd := if f[4]! == "-" then zeroRnd else field f[4]!
      let name := s!"sigGen tcId {tc} ({p.name}, {f[0]!})"
      match acvpSign p f[0]! (field f[1]!) (field f[2]!) (field f[3]!) rnd with
      | .ok σ    => checkBytes name σ (field f[5]!)
      | .error e => check name false e
  suite "NIST ACVP vectors: verification" do
    forVectors "acvp-sigver.txt" "sigver" 6 fun tc p f => do
      let name := s!"sigVer tcId {tc} ({p.name}, {f[0]!})"
      match acvpVerify p f[0]! (field f[1]!) (field f[2]!) (field f[4]!) (field f[3]!) with
      | .ok valid => check name (valid == (f[5]! == "1"))
      | .error e  => check name false e

end Tests
