import Tests.Harness
import Tests.AES
import Tests.NistDRBG

/-!
# Tests for round-3 CRYSTALS-Dilithium, versions 3.0 and 3.1

The main check regenerates the known-answer files for Dilithium2, Dilithium3 and Dilithium5 in
both versions (100 test cases each), byte for byte as `PQCgenKAT_sign.c` writes them, with
deterministic and with randomized signing. It compares their SHA-256 hashes:

* **Version 3.0:** the hash of the whole file, with that of the file in NIST's round-3 package
  (`KAT/dilithium2/PQCsignKAT_2544.rsp` etc., and `KAT/dilithium2-R/…` for randomized signing, in
  https://csrc.nist.gov/CSRC/media/Projects/post-quantum-cryptography/documents/round-3/submissions/Dilithium-Round3.zip).
* **Version 3.1:** the hash of the first test case (from `count = 0` to the end of its `sm`
  line), with the `nistkat-sha256` that the Dilithium team published in
  `Dilithium{2,3,5}_META.yml`: at
  https://github.com/pq-crystals/dilithium/tree/d9c885d3f2e11c05529eeeb7d70d808c972b8409
  for deterministic signing, and at the tag `v3.1` for randomized signing.
* **Version 3.1:** the hash of the whole file, with that of the output of the reference C code
  (tag `v3.1`) for the same 100 inputs, since no hash of the whole file is published for this
  version. That build of the C code was itself checked with the published hashes in `SHA256SUMS`.

The randomness comes from NIST's AES-256 generator (`Tests.NistDRBG`). Within each test
case the reference code draws `ζ`, and then, for randomized signing, `ρ'`.
-/

namespace Tests

open MLDSA

/-- What a known-answer file must be. -/
structure DilithiumKAT where
  p          : Dilithium.ParamSet
  randomized : Bool
  /-- The name in the first line of the file. It does not contain the version. -/
  header     : String
  /-- The SHA-256 of the whole file. -/
  file       : String
  /-- The SHA-256 of the first test case, if it is published. -/
  firstCase  : Option String := none

open Dilithium in
def dilithiumKATs : List DilithiumKAT := [
  -- Version 3.0
  { p := dilithium2_v30, randomized := false, header := "Dilithium2"
    file := "9b16411bf7334b323e9959a2d4c10813b9e5123658240c8c54564a9cbfcbff0f" },
  { p := dilithium2_v30, randomized := true, header := "Dilithium2-R"
    file := "01b6614986d29897d8e60940a700e7ed6a1f2e93f03f5750cd8f1213654874b4" },
  { p := dilithium3_v30, randomized := false, header := "Dilithium3"
    file := "023766a8bd0830e4b1d69a04e1b76697f2a03e2f53d6e127fbccfc55bfb7c1f5" },
  -- (NIST's file has this wrong name in its first line. Its contents are Dilithium3 with SHAKE.)
  { p := dilithium3_v30, randomized := true, header := "Dilithium2-AES-R"
    file := "e5c79ca85d28cc68042ef38dba367f0957ffb47ce55eb2b6ba3ba17ca6936cfb" },
  { p := dilithium5_v30, randomized := false, header := "Dilithium5"
    file := "1ee33f50a6faf2d8d98916639a3b9f1bee6c0579d129d57c2ec3720ce95a5b1d" },
  { p := dilithium5_v30, randomized := true, header := "Dilithium5-R"
    file := "ccf93fc50e22fc353749ccdb89f02df1025f803206d66dfebae8a7a5230ddf74" },
  -- Version 3.1
  { p := dilithium2_v31, randomized := false, header := "Dilithium2"
    file := "38ed991c5ca11e39ab23945ca37af89e059d16c5474bf8ba96b15cb4e948af2a"
    firstCase := "faa8998108fa541309c9df5044018c5d26cc23654594bef639dd64b838646cbd" },
  { p := dilithium2_v31, randomized := true, header := "Dilithium2"
    file := "a2dcf1b64b520892d27e7fa4b623eea54499053ed7dbe8c3937b4de0d807da1f"
    firstCase := "26ae9c1224171e957dbe38672942d31edb7dffbe700825e0cb52128cdb45280a" },
  { p := dilithium3_v31, randomized := false, header := "Dilithium3"
    file := "8196b32212753f525346201ffec1c7a0a852596fa0b57bd4e2746231dab44d55"
    firstCase := "8439f580566c46b99449b2cbbd597ce59bcd5d184b90c1108b79a08f6bdbbcb1" },
  { p := dilithium3_v31, randomized := true, header := "Dilithium3"
    file := "329cfb5262fff9d025604084b644e0b29a843b8beaa5a56bc1b6f7ca9d98783c"
    firstCase := "eea584803c3d6991a4acbf9f117147bbdd246faf822cfb1a17effe20b2052ba9" },
  { p := dilithium5_v31, randomized := false, header := "Dilithium5"
    file := "7ded97a6e6c809b43b54c248171d7504fa6a0cab651bf288bb00034782667481"
    firstCase := "984ea5f06b13778292f60ecc07301af76e375f1bb9f4a39d676513439e1e83a2" },
  { p := dilithium5_v31, randomized := true, header := "Dilithium5"
    file := "320d4b3bacb613f6e6ed5f05bb3b7bdf90d9499b6e253099157b3f5ece5d3542"
    firstCase := "3f6e58603a38be57cf08d79b01fcfd0ccc1129a09e14a6122c6fe22c906ddc3b" }]

/-- Upper-case hex, as `fprintBstr` in `PQCgenKAT_sign.c` prints it. -/
def hexUpper (b : ByteArray) : String := (Hex.encode b).toUpper

/-- The seeds and messages of the 100 test cases. They are the same in every file. -/
def dilithiumKATInputs : Array (ByteArray × ByteArray) := Id.run do
  let mut master := NistDRBG.DRBG.init (ByteArray.mk ((Array.range 48).map (·.toUInt8)))
  let mut inputs := #[]
  for i in [0:100] do
    let (master', seed) := master.generate 48
    let (master'', msg) := master'.generate (33 * (i + 1))
    master := master''
    inputs := inputs.push (seed, msg)
  return inputs

/-- The 100 test cases of the known-answer file for `p`, each as the text that
`PQCgenKAT_sign.c` writes for it (without the blank line that follows), and the number of
signatures that are not valid. -/
def dilithiumKATCases (p : Dilithium.ParamSet) (randomized : Bool) (inputs : Array (ByteArray × ByteArray)) :
    Array String × Nat := Id.run do
  let mut cases := #[]
  let mut failures := 0
  for (seed, msg) in inputs, count in [0:100] do
    let (rng, ζ) := (NistDRBG.DRBG.init seed).generate 32
    let (pk, sk) := Dilithium.keyGenInternal p ζ
    let ρ' := if randomized then some (rng.generate p.version.μLen).2 else none
    let σ := Dilithium.signInternal p sk msg ρ'
    if !Dilithium.verify p pk msg σ then failures := failures + 1
    let sm := σ ++ msg                                              -- the "signed message"
    cases := cases.push s!"count = {count}\nseed = {hexUpper seed}\nmlen = {msg.size}\nmsg = {hexUpper msg}\n\
      pk = {hexUpper pk}\nsk = {hexUpper sk}\nsmlen = {sm.size}\nsm = {hexUpper sm}\n"
  return (cases, failures)

def dilithiumTests : TestM Unit := do
  suite "Test support: AES-256 and NIST's KAT generator" do
    check "AES S-box: S(00) = 63, S(53) = ed (FIPS 197, §5.1.1)" (AES.sbox[0]! == 0x63 && AES.sbox[0x53]! == 0xed)
    checkBytes "AES-256 (FIPS 197, Appendix C.3)"
      (AES.encryptBlock (ByteArray.mk ((Array.range 32).map (·.toUInt8)))
        (Hex.decode! "00112233445566778899aabbccddeeff"))
      (Hex.decode! "8ea2b7ca516745bfeafc49904b496089")
    checkBytes "the counter carries into the next byte, and wraps around"
      (NistDRBG.DRBG.increment (Hex.decode! "000000000000000000000000000100ff")
        ++ NistDRBG.DRBG.increment (Hex.decode! "ffffffffffffffffffffffffffffffff"))
      (Hex.decode! "0000000000000000000000000001010000000000000000000000000000000000")
    checkBytes "the first KAT seed (count = 0)"
      ((NistDRBG.DRBG.init (ByteArray.mk ((Array.range 48).map (·.toUInt8)))).generate 48).2
      (Hex.decode! "061550234d158c5ec95595fe04ef7a25767f2e24cc2bc479d09d86dc9abcfde7056a8c266f9ef97ed08541dbd2e1ffa1")

  suite "CRYSTALS-Dilithium 3.0 and 3.1: known-answer files (2 × 3 × 2 × 100 cases)" do
    -- The files are independent, so compute them at the same time.
    let inputs := dilithiumKATInputs
    let tasks ← dilithiumKATs.mapM fun kat => do
      let task ← IO.asTask <| IO.lazyPure fun _ =>
        let (cases, failures) := dilithiumKATCases kat.p kat.randomized inputs
        -- The file: a header line, a blank line, then each case followed by a blank line.
        let file := cases.foldl (fun acc c => acc ++ c ++ "\n") s!"# {kat.header}\n\n"
        (SHA2.sha256 cases[0]!.toUTF8, SHA2.sha256 file.toUTF8, failures)
      return (kat, task)
    for (kat, task) in tasks do
      let tag := s!"{kat.p.name}, {if kat.randomized then "randomized" else "deterministic"}"
      let (firstCase, file, failures) ← IO.ofExcept task.get
      check s!"all 100 signatures are valid  [{tag}]" (failures == 0) s!"{failures} are not"
      checkBytes s!"SHA-256 of the whole file  [{tag}]" file (Hex.decode! kat.file)
      if let some expected := kat.firstCase then
        checkBytes s!"SHA-256 of the first case (nistkat-sha256)  [{tag}]" firstCase (Hex.decode! expected)

  suite "CRYSTALS-Dilithium 3.0 and 3.1: behaviour" do
    -- |pk|, |sk|, |σ|, |tr| and |ρ'|
    for (p, pkLen, skLen, sigLen, trLen, seedLen) in [
        (Dilithium.dilithium2_v30, 1312, 2544, 2420, 48, 48), (Dilithium.dilithium3_v30, 1952, 4016, 3293, 48, 48),
        (Dilithium.dilithium5_v30, 2592, 4880, 4595, 48, 48), (Dilithium.dilithium2_v31, 1312, 2528, 2420, 32, 64),
        (Dilithium.dilithium3_v31, 1952, 4000, 3293, 32, 64), (Dilithium.dilithium5_v31, 2592, 4864, 4595, 32, 64)] do
      let ζ := testBytes "ζ" 32                                     -- the same for all, see below
      let (pk, sk) := Dilithium.keyGenInternal p ζ
      let M := testBytes "message" 100
      let σ := Dilithium.signInternal p sk M
      check s!"|pk|, |sk| and |σ|  [{p.name}]"
        (pk.size == pkLen && sk.size == skLen && σ.size == sigLen
          && p.pkLen == pkLen && p.skLen == skLen && p.sigLen == sigLen)
      let key := skDecode p.toParamSet sk
      check s!"skEncode(skDecode(sk)) = sk, and sk holds ρ and H(pk)  [{p.name}]"
        (skEncode p.toParamSet key == sk && key.ρ == pk.extract 0 32 && key.tr == H pk trLen)

      check s!"signature of M is valid  [{p.name}]" (Dilithium.verify p pk M σ)
      check s!"changed message, key or signature is rejected  [{p.name}]"
        (!Dilithium.verify p pk (M.push 0) σ && !Dilithium.verify p pk (flipByte M 50) σ
          && !Dilithium.verify p (flipByte pk 0) M σ && !Dilithium.verify p (flipByte pk (pkLen - 1)) M σ
          && [0, 31, 32, sigLen - p.ω - p.k - 1, sigLen - p.ω - p.k, sigLen - 1].all fun i =>
              !Dilithium.verify p pk M (flipByte σ i))
      check s!"wrong lengths are rejected  [{p.name}]"
        (!Dilithium.verify p pk M (σ.push 0) && !Dilithium.verify p pk M (σ.extract 0 (sigLen - 1))
          && !Dilithium.verify p (pk.push 0) M σ && !Dilithium.verify p pk M ByteArray.empty
          && (Dilithium.signDeterministic p (sk.push 0) M matches .error _)
          && [32, 48, 64].all fun n =>
              (Dilithium.signDerand p sk M (testBytes "ρ'" n) matches .ok _) == (n == seedLen))
      let ρ' := H (key.K ++ H (key.tr ++ M) seedLen) seedLen
      check s!"signDeterministic and signDerand are signInternal  [{p.name}]"
        (okWith (Dilithium.signDeterministic p sk M) (· == σ) && okWith (Dilithium.signDerand p sk M ρ') (· == σ))

      -- With fresh randomness.
      let (pk', sk') ← Dilithium.keyGen p
      let σ₁ ← Dilithium.sign p sk' M
      let σ₂ ← Dilithium.sign p sk' M
      check s!"fresh keys, two randomized signatures: different, both valid  [{p.name}]"
        (pk' != pk && σ₁ != σ₂ && Dilithium.verify p pk' M σ₁ && Dilithium.verify p pk' M σ₂)

      -- The versions are not compatible with each other. Public keys and signatures have the
      -- same format in both, so only the hashes tell them apart.
      for other in Dilithium.allParamSets do
        if other.k == p.k && other.version != p.version then
          check s!"the same seed gives other keys than {other.name}  [{p.name}]"
            ((Dilithium.keyGenInternal other ζ).1 != pk)
          check s!"{other.name} rejects the signature  [{p.name}]" (!Dilithium.verify other pk M σ)

      -- Nor with ML-DSA.
      let ml := (allParamSets.find? (·.k == p.k)).get!
      let (pkML, skML) := keyGenInternal ml ζ
      check s!"the same seed gives other keys than {ml.name}  [{p.name}]" (pkML != pk)
      if p.sigLen == ml.sigLen then
        let σML := signInternal ml skML M zeroRnd
        check s!"{p.name} and {ml.name} reject each other's signatures"
          (verifyInternal ml pkML M σML && !Dilithium.verify p pkML M σML
            && !verifyInternal ml pk M σ && !verify ml pk M σ)

    check "parameter sets are found by their full names, ignoring case"
      (Dilithium.allParamSets.all fun p => Dilithium.ofString? p.name.toLower == some p)
    check "the names are the expected ones, and all different"
      (Dilithium.allParamSets.map (·.name) == ["Dilithium2-v3.0", "Dilithium3-v3.0", "Dilithium5-v3.0",
        "Dilithium2-v3.1", "Dilithium3-v3.1", "Dilithium5-v3.1"])
    check "a name without a version is not found"
      (["Dilithium2", "Dilithium3", "Dilithium5"].all fun s =>
        (Dilithium.ofString? s).isNone && (ParamSet.ofString? s).isNone)

end Tests
