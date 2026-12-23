import MLDSA

/-!
# `mldsa` command-line tool

```
mldsa list
mldsa demo
mldsa keygen <parameter set> [<seed hex>]
mldsa sign   <parameter set> <sk hex> <message hex> [options]
mldsa verify <parameter set> <pk hex> <message hex> <signature hex> [options]
```

`<parameter set>` is `ML-DSA-44`, `ML-DSA-65` or `ML-DSA-87`, or just the number. It can also
be one of round-3 CRYSTALS-Dilithium, which has two incompatible versions: `Dilithium2-v3.0`,
`Dilithium3-v3.0`, `Dilithium5-v3.0`, `Dilithium2-v3.1`, `Dilithium3-v3.1` or `Dilithium5-v3.1`.
Any hex argument may also be given as `@path` to read the hex from a file. Without
the optional seed, fresh randomness is used.

Options of `sign` and `verify`:

* `--ctx <hex>`      the context string, at most 255 bytes (default: empty)
* `--prehash <hash>` use HashML-DSA with this hash function (`mldsa list` shows them)
* `--mu`             the message argument is the 64-byte message representative `μ`

Options of `sign` only (the default is the "hedged" variant, with fresh randomness):

* `--deterministic`  use 32 zero bytes as `rnd`
* `--rnd <hex>`      use these 32 bytes as `rnd` (for testing)

Dilithium has none of the options of `sign` and `verify`. Its signing is randomized by
default, `--deterministic` selects the deterministic variant, and `--rnd` gives the random
bytes `ρ'` (48 in version 3.0, 64 in version 3.1).

`verify` prints `valid` or `invalid`. The exit code is 0 for success and for a valid
signature, 1 for an invalid signature, and 2 for an error.
-/

open MLDSA

def usage : String := "\n".intercalate [
  "usage:",
  "  mldsa list",
  "  mldsa demo",
  "  mldsa keygen <parameter set> [<seed hex>]",
  "  mldsa sign   <parameter set> <sk hex> <message hex> [options]",
  "  mldsa verify <parameter set> <pk hex> <message hex> <signature hex> [options]",
  "options of sign and verify:",
  "  --ctx <hex>       context string, at most 255 bytes",
  "  --prehash <hash>  use HashML-DSA with this hash function (see `mldsa list`)",
  "  --mu              the message is the 64-byte message representative μ",
  "options of sign:",
  "  --deterministic   sign deterministically (rnd = 32 zero bytes)",
  "  --rnd <hex>       use these 32 bytes as rnd (Dilithium: as ρ')",
  "(<parameter set> is 44, 65 or 87, or for example Dilithium3-v3.1, see `mldsa list`;",
  " Dilithium has only the options of sign;",
  " a hex argument may be written @path to read it from a file)"]

/-- Parse a hex argument, reading it from a file if it starts with `@`. -/
def hexArg (what : String) (arg : String) : IO ByteArray := do
  let text ← if arg.startsWith "@" then IO.FS.readFile (arg.drop 1).toString else pure arg
  match Hex.decode? text with
  | some b => return b
  | none => throw (IO.userError s!"{what}: not a valid hex string")

/-- A parameter set of either scheme. -/
inductive AnyParamSet where
  | mldsa (p : ParamSet)
  | dilithium (p : Dilithium.ParamSet)

def paramSetArg (arg : String) : IO AnyParamSet := do
  if let some p := ParamSet.ofString? arg then return .mldsa p
  if let some p := Dilithium.ofString? arg then return .dilithium p
  if (Dilithium.ofString? s!"{arg}-v3.1").isSome then
    throw (IO.userError s!"'{arg}' has two incompatible versions: use {arg}-v3.0 or {arg}-v3.1")
  throw (IO.userError s!"unknown parameter set '{arg}' (use 44, 65 or 87, or see `mldsa list`)")

/-- Where the randomness of a signature comes from. -/
inductive Randomness where
  | fresh
  | deterministic
  | given (rnd : ByteArray)

/-- The options of `sign` and `verify`. -/
structure Options where
  ctx     : Option ByteArray := none
  preHash : Option PreHash := none
  mu      : Bool := false
  rnd     : Randomness := .fresh

def parseOptions (opts : Options) : List String → IO Options
  | [] => do
    if opts.mu && (opts.ctx.isSome || opts.preHash.isSome) then
      throw (IO.userError "--mu cannot be combined with --ctx or --prehash, which are part of μ")
    return opts
  | "--ctx" :: ctx :: rest => do parseOptions { opts with ctx := some (← hexArg "context string" ctx) } rest
  | "--prehash" :: name :: rest => do
    let some ph := PreHash.find? name
      | throw (IO.userError s!"unknown pre-hash function '{name}' (see `mldsa list`)")
    parseOptions { opts with preHash := some ph } rest
  | "--mu" :: rest => parseOptions { opts with mu := true } rest
  | "--deterministic" :: rest => parseOptions { opts with rnd := .deterministic } rest
  | "--rnd" :: rnd :: rest => do parseOptions { opts with rnd := .given (← hexArg "rnd" rnd) } rest
  | arg :: _ => throw (IO.userError s!"unexpected argument '{arg}'\n{usage}")

/-- Fail if an option was given that Dilithium does not have. -/
def checkDilithiumOptions (opts : Options) : IO Unit := do
  if opts.mu || opts.ctx.isSome || opts.preHash.isSome then
    throw (IO.userError "Dilithium has no --ctx, --prehash or --mu")

def signWith (p : AnyParamSet) (sk M : ByteArray) (opts : Options) : IO ByteArray := do
  match p with
  | .dilithium p =>
    checkDilithiumOptions opts
    match opts.rnd with
    | .fresh         => Dilithium.sign p sk M
    | .deterministic => IO.ofExcept (Dilithium.signDeterministic p sk M)
    | .given ρ'      => IO.ofExcept (Dilithium.signDerand p sk M ρ')
  | .mldsa p =>
    let rnd ← match opts.rnd with
      | .fresh         => randomBytes 32
      | .deterministic => pure zeroRnd
      | .given rnd     => pure rnd
    let ctx := opts.ctx.getD ByteArray.empty
    if opts.mu then
      IO.ofExcept do
        checkSignInputs p sk ctx rnd
        checkLength "μ" M 64
        return signMu p sk M rnd
    else match opts.preHash with
      | some ph => IO.ofExcept (HashMLDSA.signDerand p ph sk M ctx rnd)
      | none    => IO.ofExcept (signDerand p sk M ctx rnd)

def verifyWith (p : AnyParamSet) (pk M σ : ByteArray) (opts : Options) : IO Bool := do
  if !(opts.rnd matches .fresh) then
    throw (IO.userError "--deterministic and --rnd are options of sign only")
  match p with
  | .dilithium p =>
    checkDilithiumOptions opts
    return Dilithium.verify p pk M σ
  | .mldsa p =>
    let ctx := opts.ctx.getD ByteArray.empty
    if opts.mu then
      IO.ofExcept (checkLength "μ" M 64)
      return verifyMu p pk M σ
    else match opts.preHash with
      | some ph => return HashMLDSA.verify p ph pk M σ ctx
      | none    => return verify p pk M σ ctx

/-- `s` padded with spaces to `width` characters. -/
def pad (s : String) (width : Nat) : String := s.pushn ' ' (width - s.length)

/-- Print the parameter sets with their sizes in bytes, and the pre-hash functions. -/
def list : IO Unit := do
  IO.println s!"{pad "parameter set" 17}{pad "|pk|" 6}{pad "|sk|" 6}|signature|"
  for p in allParamSets ++ Dilithium.allParamSets.map (·.toParamSet) do
    IO.println s!"{pad p.name 17}{pad (toString p.pkLen) 6}{pad (toString p.skLen) 6}{p.sigLen}"
  IO.println s!"\npre-hash functions of HashML-DSA: {", ".intercalate (allPreHashes.map (·.name))}"

/-- Generate a key pair, sign and verify with every parameter set. -/
def demo : IO Unit := do
  let M := "The quick brown fox jumps over the lazy dog".toUTF8
  let ctx := "demo".toUTF8
  for p in allParamSets do
    let (pk, sk) ← keyGen p
    IO.println s!"{p.name}: |pk| = {pk.size}, |sk| = {sk.size}"
    let σ ← sign p sk M ctx
    let hashσ ← HashMLDSA.sign p .sha2_512 sk M ctx
    let results := [
      ("ML-DSA signature is valid",                    verify p pk M σ ctx),
      ("HashML-DSA signature (SHA2-512) is valid",     HashMLDSA.verify p .sha2_512 pk M hashσ ctx),
      ("signature of another message is rejected",     !verify p pk (M.push 0) σ ctx),
      ("signature with another context is rejected",   !verify p pk M σ)]
    IO.println s!"  signature = {Hex.encode (σ.extract 0 32)}… ({σ.size} bytes)"
    for (what, ok) in results do
      IO.println s!"  {what}: {if ok then "yes" else "NO"}"
      if !ok then throw (IO.userError "the demo failed")

  for p in Dilithium.allParamSets do
    let (pk, sk) ← Dilithium.keyGen p
    let σ ← Dilithium.sign p sk M
    let ok := Dilithium.verify p pk M σ && !Dilithium.verify p pk (M.push 0) σ
    IO.println s!"{p.name}: |pk| = {pk.size}, |sk| = {sk.size}, |signature| = {σ.size}\n  \
      signature is valid, and rejected for another message: {if ok then "yes" else "NO"}"
    if !ok then throw (IO.userError "the demo failed")

/-- Run a command; the result is the exit code. -/
def run : List String → IO UInt32
  | ["list"] => do list; return 0
  | ["demo"] => do demo; return 0
  | ["keygen", ps] => do
    let (pk, sk) ← match ← paramSetArg ps with
      | .mldsa p     => keyGen p
      | .dilithium p => Dilithium.keyGen p
    IO.println s!"pk {Hex.encode pk}\nsk {Hex.encode sk}"
    return 0
  | ["keygen", ps, seed] => do
    let p ← paramSetArg ps
    let ξ ← hexArg "seed" seed
    IO.ofExcept (checkLength "seed" ξ 32)
    let (pk, sk) := match p with
      | .mldsa p     => keyGenInternal p ξ
      | .dilithium p => Dilithium.keyGenInternal p ξ
    IO.println s!"pk {Hex.encode pk}\nsk {Hex.encode sk}"
    return 0
  | "sign" :: ps :: sk :: msg :: opts => do
    let σ ← signWith (← paramSetArg ps) (← hexArg "private key" sk) (← hexArg "message" msg) (← parseOptions {} opts)
    IO.println s!"signature {Hex.encode σ}"
    return 0
  | "verify" :: ps :: pk :: msg :: sig :: opts => do
    let valid ← verifyWith (← paramSetArg ps) (← hexArg "public key" pk) (← hexArg "message" msg)
      (← hexArg "signature" sig) (← parseOptions {} opts)
    IO.println (if valid then "valid" else "invalid")
    return if valid then 0 else 1
  | _ => throw (IO.userError usage)

def main (args : List String) : IO UInt32 := do
  try
    run args
  catch e =>
    IO.eprintln e
    return 2
