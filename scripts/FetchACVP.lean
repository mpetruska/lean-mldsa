import Lean.Data.Json

/-!
# Fetch the NIST ACVP ML-DSA test vectors

Downloads the NIST ACVP ML-DSA test vectors and writes a subset to `test/vectors/`.

The vectors come from https://github.com/usnistgov/ACVP-Server (the
`internalProjection.json` files, which hold both inputs and expected outputs),
pinned to a fixed commit so the result is reproducible.

JSON is parsed with `Lean.Data.Json`, which ships with the Lean toolchain. Lean has
no HTTPS client, so the download goes through `curl`, as Lake's own downloads do.

Output: one line per test case, fields separated by single spaces:

    keygen <tcId> <paramSet> <seed> <pk> <sk>
    siggen <tcId> <paramSet> <interface> <sk> <message> <ctx> <rnd> <signature>
    sigver <tcId> <paramSet> <interface> <pk> <message> <ctx> <signature> <1|0>   (1 = valid)

`<interface>` says what is called and what `<message>` is:

    pure         ML-DSA.Sign or ML-DSA.Verify
    <hash name>  HashML-DSA.Sign or HashML-DSA.Verify with this pre-hash function
    internal     ML-DSA.Sign_internal or ML-DSA.Verify_internal; <message> is M'
    mu           the same with "external μ"; <message> is the 64-byte μ

`<ctx>` is `-` where there is none, and `<rnd>` is `-` for deterministic signatures.
An empty byte string is also written `-`.

The full set is about 12 MB, so only some cases of each ACVP test group are kept: the
first few, and the first one for every pre-hash function (signature generation) and
for every reason for which a signature is valid or not (signature verification).

Usage:  lake exe fetch_acvp [--per-group N] [--out DIR]
-/

open Lean (Json)

namespace FetchACVP

def commit := "c719d09ba78c58c8a2083f0967c23fafb2e088bc"
def base := s!"https://raw.githubusercontent.com/usnistgov/ACVP-Server/{commit}/gen-val/json-files"

/-- The ACVP files to read: the record name, and the URL. -/
def sources : List (String × String) := [
  ("keygen", s!"{base}/ML-DSA-keyGen-FIPS204/internalProjection.json"),
  ("siggen", s!"{base}/ML-DSA-sigGen-FIPS204/internalProjection.json"),
  ("sigver", s!"{base}/ML-DSA-sigVer-FIPS204/internalProjection.json")]

/-- The environment for `curl`. `lake exe` puts the Lean toolchain's library
directories (under `LEAN_SYSROOT`) first on `LD_LIBRARY_PATH`, and the system
`curl` fails to load the toolchain's own `libz.so.1`; so those entries are dropped. -/
def curlEnv : IO (Array (String × Option String)) := do
  let some sysroot ← IO.getEnv "LEAN_SYSROOT" | return #[]
  let some path ← IO.getEnv "LD_LIBRARY_PATH" | return #[]
  let kept := path.splitOn ":" |>.filter (!·.startsWith sysroot)
  return #[("LD_LIBRARY_PATH", if kept.isEmpty then none else some (":".intercalate kept))]

/-- Download `url` with `curl` and parse it as JSON. Like a socket timeout, the
transfer is abandoned if it connects or progresses for none of 60 seconds. -/
def fetch (url : String) : IO Json := do
  let out ← try
      IO.Process.output { cmd := "curl", env := ← curlEnv, args := #["--fail", "--silent",
        "--show-error", "--location", "--connect-timeout", "60", "--speed-time", "60", url] }
    catch e => throw <| IO.userError s!"cannot run curl: {e}"
  if out.exitCode != 0 then
    throw <| IO.userError s!"curl failed for {url}: {out.stderr.trimAscii.toString}"
  match Json.parse out.stdout with
  | .ok j => pure j
  | .error e => throw <| IO.userError s!"{url} is not valid JSON: {e}"

/-- A hex field in lower case, or `-` if it is empty. -/
def hex (t : Json) (key : String) : Except String String := do
  let s := (← t.getObjValAs? String key).toLower
  return if s.isEmpty then "-" else s

/-- A string that says what is special about a test case within its group: the pre-hash
function of a signature to generate, or the reason why a signature is valid or not. -/
def feature (t : Json) : String :=
  let field (key : String) := (t.getObjValAs? String key).toOption
  (field "reason" <|> field "hashAlg").getD ""

/-- The interface of a test case, and the name of the field with its message. -/
def interfaceOf (group t : Json) : Except String (String × String) := do
  match ← group.getObjValAs? String "signatureInterface" with
  | "external" =>
    match ← group.getObjValAs? String "preHash" with
    | "pure"    => return ("pure", "message")
    | "preHash" => return (← t.getObjValAs? String "hashAlg", "message")
    | other     => throw s!"unknown preHash {other}"
  | "internal" =>
    if ← group.getObjValAs? Bool "externalMu" then return ("mu", "mu") else return ("internal", "message")
  | other => throw s!"unknown signatureInterface {other}"

/-- The fields of a test case that follow `<tcId> <paramSet>`. -/
def fields (kind : String) (group t : Json) : Except String (List String) := do
  if kind == "keygen" then
    return [← hex t "seed", ← hex t "pk", ← hex t "sk"]
  let (interface, messageKey) ← interfaceOf group t
  let message ← hex t messageKey
  let ctx ← if interface == "internal" || interface == "mu" then pure "-" else hex t "context"
  match kind with
  | "siggen" =>
    let rnd ← if ← group.getObjValAs? Bool "deterministic" then pure "-" else hex t "rnd"
    return [interface, ← hex t "sk", message, ctx, rnd, ← hex t "signature"]
  | "sigver" =>
    let valid ← t.getObjValAs? Bool "testPassed"
    return [interface, ← hex t "pk", message, ctx, ← hex t "signature", if valid then "1" else "0"]
  | _ => throw s!"unknown record name {kind}"

/-- The output lines for one ACVP file. From each test group, keep the first `perGroup`
test cases and the first one with each `feature`. -/
def linesFor (kind : String) (data : Json) (perGroup : Nat) : Except String (Array String) := do
  let mut out := #[]
  for group in ← data.getObjValAs? (Array Json) "testGroups" do
    let ps ← group.getObjValAs? String "parameterSet"
    let mut seen : List String := []
    let mut index := 0
    for t in ← group.getObjValAs? (Array Json) "tests" do
      if index < perGroup || !seen.contains (feature t) then
        let tc ← t.getObjValAs? Nat "tcId"
        out := out.push (" ".intercalate (kind :: toString tc :: ps :: (← fields kind group t)))
      seen := feature t :: seen
      index := index + 1
  return out

structure Options where
  /-- How many test cases to keep from the start of each ACVP test group. -/
  perGroup : Nat := 2
  /-- Directory the `acvp-*.txt` files are written to. -/
  out : System.FilePath := "test" / "vectors"

def usage : String := "usage: lake exe fetch_acvp [--per-group N] [--out DIR]"

def parseArgs (opts : Options) : List String → Except String Options
  | [] => .ok opts
  | "--per-group" :: n :: rest =>
    match n.toNat? with
    | some k => parseArgs { opts with perGroup := k } rest
    | none   => .error s!"--per-group expects a number, not {n}"
  | "--out" :: dir :: rest => parseArgs { opts with out := dir } rest
  | arg :: _ => .error s!"unexpected argument {arg}"

/-- `n` right-aligned in three columns. -/
def pad3 (n : Nat) : String :=
  let s := toString n
  "".pushn ' ' (3 - s.length) ++ s

end FetchACVP

open FetchACVP in
def main (args : List String) : IO UInt32 := do
  if args.contains "-h" || args.contains "--help" then
    IO.println usage
    return 0
  let opts ← match parseArgs {} args with
    | .ok opts => pure opts
    | .error e =>
      IO.eprintln s!"fetch_acvp: {e}\n{usage}"
      return 2
  try
    IO.FS.createDirAll opts.out
    for (kind, url) in sources do
      let lines ← IO.ofExcept <| (linesFor kind (← fetch url) opts.perGroup).mapError (s!"{kind}: " ++ ·)
      let path := opts.out / s!"acvp-{kind}.txt"
      let header := s!"# NIST ACVP ML-DSA ({kind}), from {url}\n"
      IO.FS.writeFile path (header ++ "\n".intercalate lines.toList ++ "\n")
      IO.println s!"wrote {pad3 lines.size} test cases to {path}"
    return 0
  catch e =>
    IO.eprintln s!"fetch_acvp: {e}"
    return 1
