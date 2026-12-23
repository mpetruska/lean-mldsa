# ML-DSA in Lean 4: a textbook implementation of FIPS 204

A readable implementation of **ML-DSA** (the Module-Lattice-Based Digital Signature
Algorithm standardized in [NIST FIPS 204](https://doi.org/10.6028/NIST.FIPS.204)),
written in plain Lean 4 with no dependencies beyond the core library. It is the
sibling of [lean-mlkem](https://github.com/mpetruska/lean-mlkem), which does the same
for ML-KEM (FIPS 203).

It covers the three parameter sets ML-DSA-44, ML-DSA-65 and ML-DSA-87, with

- hedged signing (the default) and the optional deterministic variant;
- context strings;
- HashML-DSA, the "pre-hash" variant, with twelve hash functions;
- signing and verification from the message representative `μ` ("external μ").

It also has the scheme that ML-DSA was derived from, round-3 **CRYSTALS-Dilithium**, in both of
its versions, with deterministic and randomized signing:

- **version 3.0**, the submission in [NIST's round-3
  package](https://csrc.nist.gov/CSRC/media/Projects/post-quantum-cryptography/documents/round-3/submissions/Dilithium-Round3.zip);
- **[version 3.1](https://pq-crystals.org/dilithium/data/dilithium-specification-round3-20210208.pdf)**,
  the authors' last revision, on which ML-DSA is based.

The two versions and ML-DSA are not compatible with each other. Dilithium is here for
comparison and for old data: anything new should use ML-DSA.

The hash functions are implemented from scratch too: SHA-3 and SHAKE (FIPS 202) and,
for HashML-DSA, SHA-2 (FIPS 180-4).

Each algorithm is a Lean function with the same structure as the standard's
pseudocode, and the trailing comments carry its line numbers. Despite the textbook
style, the output is **byte-for-byte identical to the standard**. It is checked
against NIST's ACVP vectors and OpenSSL 3.5, and Dilithium against
NIST's known-answer files (3.0) and its authors' known answers and reference code (3.1).

> **Not for production use.** This code is written for clarity. It is not
> constant-time, does not zeroize secrets, and has not been audited.

## Quick start

Requires [elan](https://github.com/leanprover/elan). The pinned toolchain
(`lean-toolchain`, Lean 4.37.1) is installed automatically.

```sh
lake build                      # library + `mldsa` executable
lake test                       # run the test suite (1195 checks, about 15 seconds)
lake exe mldsa demo             # key generation, signing, verification with every parameter set
scripts/openssl_interop.sh      # optional: cross-check against OpenSSL ≥ 3.5
```

The same tasks are available through `make` (run `make` alone for the full list):

| Command | What it does |
|---|---|
| `make build_mldsa` / `clean_mldsa` | Build (or clean) the library and the `mldsa` executable. |
| `make check_mldsa` | Clean rebuild that also fails if any file under `MLDSA/` is not compiled (i.e. not imported). |
| `make run_demo` | `lake exe mldsa demo` |
| `make build_tests` / `clean_tests` | Build and run the test suite (`lake test`), or clean it. |
| `make check_tests` | Clean rebuild of the test suite that fails if any file under `Tests/` is not compiled. |
| `make gen_acvp_vectors [PER_GROUP=N]` | Regenerate `test/vectors/` from NIST ACVP (default 2 cases per group, and one for every pre-hash function and reason for rejection). |
| `make interop_openssl [ROUNDS=N]` | Run the OpenSSL cross-check (default 4 rounds per parameter set). |
| `make build_all` / `clean_all` / `check_all` | All of the above build, clean or check targets. |

Command-line tool:

```
mldsa list                                       # parameter sets with their sizes, and pre-hash functions
mldsa demo
mldsa keygen <parameter set> [<seed hex>]
mldsa sign   <parameter set> <sk hex> <message hex> [options]
mldsa verify <parameter set> <pk hex> <message hex> <signature hex> [options]
```

`<parameter set>` is `44`, `65` or `87`, or for Dilithium a name with its version:
`Dilithium2-v3.0`, `Dilithium3-v3.0`, `Dilithium5-v3.0`, `Dilithium2-v3.1`, `Dilithium3-v3.1` or
`Dilithium5-v3.1`. A hex argument may be written `@path` to read the hex from a file. Without
the optional 32-byte seed (`ξ`, or `ζ` for Dilithium), fresh randomness is used. `verify`
prints `valid` (exit code 0) or `invalid` (exit code 1); errors give exit code 2.

| Option | Meaning |
|---|---|
| `--ctx <hex>` | context string, at most 255 bytes |
| `--prehash <hash>` | HashML-DSA with this hash function, e.g. `SHA2-512` |
| `--mu` | the message argument is the 64-byte `μ` |
| `--deterministic` | (`sign`) use 32 zero bytes as `rnd` |
| `--rnd <hex>` | (`sign`) use these 32 bytes as `rnd` |

Dilithium has only the last two. Its signing is randomized by default, and `--rnd` gives the
random bytes `ρ'` (48 in version 3.0, 64 in version 3.1).

As a library:

```lean
import MLDSA
open MLDSA

def roundTrip : IO Unit := do
  let M := "attack at dawn".toUTF8
  let (pk, sk) ← keyGen mldsa65                          -- Algorithm 1
  let σ ← sign mldsa65 sk M                              -- Algorithm 2 (hedged, empty context)
  IO.println s!"valid: {verify mldsa65 pk M σ}"          -- Algorithm 3

def preHashed : IO Unit := do
  let (M, ctx) := ("attack at dawn".toUTF8, "example".toUTF8)
  let (pk, sk) ← keyGen mldsa87
  let σ ← HashMLDSA.sign mldsa87 .sha2_512 sk M ctx      -- Algorithm 4
  IO.println s!"valid: {HashMLDSA.verify mldsa87 .sha2_512 pk M σ ctx}"   -- Algorithm 5
```

Dilithium has the same interface without the context string, in its own namespace. The
version is part of the parameter set, and its name always says which one it is:

```lean
def roundThree : IO Unit := do
  let M := "attack at dawn".toUTF8
  let (pk, sk) ← Dilithium.keyGen Dilithium.dilithium3_v31    -- or dilithium3_v30
  let σ ← Dilithium.sign Dilithium.dilithium3_v31 sk M       -- or signDeterministic
  IO.println s!"valid: {Dilithium.verify Dilithium.dilithium3_v31 pk M σ}"
```

The deterministic `keyGenInternal`, `signInternal` and `verifyInternal` (Algorithms 6–8)
take their randomness as explicit arguments, which is what the known-answer tests use.
`signDerand` and `HashMLDSA.signDerand` are Algorithms 2 and 4 with explicit randomness.

## Where each part of FIPS 204 lives

| FIPS 204 | Lean | File |
|---|---|---|
| §4, Table 1: `q`, `d`, parameter sets | `q`, `d`, `mldsa44`, `mldsa65`, `mldsa87` | `MLDSA/Params.lean` |
| §2.3: `Z_q`, `mod±`, `‖·‖∞` | `Zq` (= `Fin 8380417`), `modPM`, `Zq.norm` | `MLDSA/Field.lean` |
| `R`, `R_q`, `T_q`, `R_2` | `Poly` (= `Vector Zq 256`), `HintPoly` (= `Vector Bool 256`) | `MLDSA/Poly.lean` |
| §3.7: `H`, `G` | `H`, `G` with `init/absorb/squeeze` | `MLDSA/Hash.lean` |
| FIPS 202: Keccak-f[1600], SHA-3, SHAKE | `keccakF`, `sha3_224` … `sha3_512`, `shake128`, `shake256` | `MLDSA/Keccak.lean` |
| FIPS 180-4: SHA-2 | `SHA2.sha224` … `SHA2.sha512_256` | `MLDSA/SHA2.lean` |
| Alg. 1–3 `ML-DSA.KeyGen/Sign/Verify` | `keyGen`, `sign`, `verify` | `MLDSA/DSA.lean` |
| Alg. 4–5 `HashML-DSA.Sign/Verify` | `HashMLDSA.sign`, `HashMLDSA.verify` | `MLDSA/HashDSA.lean` |
| Alg. 6–8 `ML-DSA.*_internal` | `keyGenInternal`, `signInternal`, `verifyInternal` | `MLDSA/DSA.lean` |
| Alg. 7–8 from `μ` on | `messageRep`, `signMu`, `signWithSeed`, `verifyMu` | `MLDSA/DSA.lean` |
| Alg. 9–13: integers, bits, bytes | `integerToBits`, `bitsToInteger`, `integerToBytes`, `bitsToBytes`, `bytesToBits` | `MLDSA/Encode.lean` |
| Alg. 14–15 `CoeffFromThreeBytes`, `CoeffFromHalfByte` | `coeffFromThreeBytes`, `coeffFromHalfByte` | `MLDSA/Sample.lean` |
| Alg. 16–19 `(Simple)BitPack/BitUnpack` | `simpleBitPack`, `bitPack`, `simpleBitUnpack`, `bitUnpack` | `MLDSA/Encode.lean` |
| Alg. 20–21 `HintBitPack/Unpack` | `hintBitPack`, `hintBitUnpack` | `MLDSA/Encode.lean` |
| Alg. 22–28: keys, signatures, `w1Encode` | `pkEncode`, `pkDecode`, `skEncode`, `skDecode`, `sigEncode`, `sigDecode`, `w1Encode` | `MLDSA/EncodeKeys.lean` |
| Alg. 29–34: sampling | `sampleInBall`, `rejNTTPoly`, `rejBoundedPoly`, `expandA`, `expandS`, `expandMask` | `MLDSA/Sample.lean` |
| Alg. 35–40: rounding and hints | `power2Round`, `decompose`, `highBits`, `lowBits`, `makeHint`, `useHint` | `MLDSA/Round.lean` |
| Alg. 41–43 `NTT`, `NTT⁻¹`, `BitRev₈` | `ntt`, `nttInverse`, `bitRev8` | `MLDSA/NTT.lean` |
| Alg. 44, 46 `AddNTT`, `AddVectorNTT` | `Poly.add`, `vecAdd` | `MLDSA/Poly.lean` |
| Alg. 45, 47, 48: products in `T_q` | `multiplyNTT`, `scalarVectorNTT`, `matrixVectorNTT` | `MLDSA/NTT.lean` |
| App. A, Alg. 49 `MontgomeryReduce` (optional optimization) | `montgomeryReduce`, `nttMontgomery`, `nttInverseMontgomery` | `MLDSA/Montgomery.lean` |

Notation: Lean identifiers cannot carry accents, so `ŝ₁`, `Â`, `c̃` are spelled `s₁Hat`,
`AHat`, `cTilde`. `λ` is a reserved word, so that parameter is `lam`. The comments keep the
standard's notation.

### Round-3 Dilithium

Dilithium shares its arithmetic, sampling, encodings, signing loop and verification with
ML-DSA. One implementation, `MLDSA/Dilithium.lean`, covers both versions, and a table at its top
sets out how the two versions and ML-DSA differ: in what is hashed, and in the length of the
hashes and seeds.

| Dilithium, Figure 4 | Lean | File |
|---|---|---|
| the version | `Dilithium.Version` (`v30` or `v31`) with the lengths that depend on it | `MLDSA/Dilithium.lean` |
| Table 2: parameter sets, version 3.0 | `Dilithium.dilithium2_v30`, `dilithium3_v30`, `dilithium5_v30` | `MLDSA/Dilithium.lean` |
| Table 2: parameter sets, version 3.1 | `Dilithium.dilithium2_v31`, `dilithium3_v31`, `dilithium5_v31` | `MLDSA/Dilithium.lean` |
| Gen | `Dilithium.keyGen`, `Dilithium.keyGenInternal` | `MLDSA/Dilithium.lean` |
| Sign | `Dilithium.sign`, `Dilithium.signDeterministic`, `Dilithium.signInternal` | `MLDSA/Dilithium.lean` |
| Sign, the loop (lines 13–26) | `signWithSeed` (identical to ML-DSA) | `MLDSA/DSA.lean` |
| Verify | `Dilithium.verify` | `MLDSA/Dilithium.lean` |

The versions are easy to confuse: both use the names Dilithium2, Dilithium3 and Dilithium5, and
their public keys and signatures have the same length. (The private keys do not.) So there is
no default version, and `Dilithium2` alone is an error on the command line. Dilithium
parameter sets also have a type of their own, so Lean rejects them where ML-DSA expects one, and
the other way round.

### The optional optimization

`MLDSA/Montgomery.lean` is the only file that does more than follow the pseudocode. It
computes the NTT with Montgomery multiplication, as Appendix A of the standard suggests.
**It is optional, and ML-DSA can be understood without it:** Algorithms 41 and 42 are in
`MLDSA/NTT.lean` as the standard writes them. Set `useMontgomery` to `false` to run those
instead; every key and signature stays the same.

The product at its core is proved correct in `MLDSA/MontgomeryFacts.lean`. An NTT takes
about 25% less time with it, and an inverse NTT about 15% less, but signing gets only 1 to
3% faster, because most of the time goes into SHAKE.

### Choices the standard leaves open

- **Errata.** NIST publishes a list of
  [errata](https://csrc.nist.gov/pubs/fips/204/final) (here: as of 31 July 2026). They
  change no output. The one that matters for the interface is followed: `verify` returns
  `false` for a context string longer than 255 bytes, where the standard says `⊥`.
- **Loops.** Signing and sampling repeat until they succeed, as in the pseudocode. The
  optional limits of Appendix C are not used.
- **Messages** are byte strings. The standard allows any number of bits.
- **Pre-hash functions** are not restricted by parameter set, although §5.4 asks for a
  digest of at least `2λ` bits to keep the full security strength.
- **Private keys** are checked for their length only. As the standard says of `skDecode`,
  they must come from a trusted source.

Not included: the AES variants of Dilithium, the composite signatures of the IETF LAMPS drafts,
and key formats such as PKCS#8 and X.509.

## How it is checked

- **Compile-time facts** (`MLDSA/Facts.lean`) are proved by `decide` in the kernel:
  - `q` is prime and `q − 1 = 2¹³·1023`;
  - `ζ = 1753` is a primitive 512-th root of unity (`ζ²⁵⁶ = −1`);
  - `256 · 8347681 ≡ 1`;
  - the first zetas match Appendix B;
  - `γ₁` is a power of 2, and `2γ₂` divides `q − 1`;
  - the key and signature sizes match Table 2, and those of Dilithium its specifications.
- **A proof** (`MLDSA/MontgomeryFacts.lean`) that the optional Montgomery product equals
  `z·w mod q`, for the 32-bit and 64-bit machine integers it is computed with.
- **Unit tests** (`Tests/`):
  - **SHA-2, SHA-3 and SHAKE:** compared against values from Python's `hashlib`, at and
    around the block size of each function.
  - **Encoding:** round trips for every range ML-DSA uses, and rejection of every kind of
    malformed hint.
  - **NTT:**
    - the table of Appendix B, all 255 entries;
    - `NTT(w)` lists the values of `w` at the roots of `X²⁵⁶+1`;
    - `NTT⁻¹ ∘ NTT = id`, and NTT multiplication agrees with schoolbook multiplication.
  - **Montgomery multiplication:** `MontgomeryReduce` over its whole range, and the same
    results as Algorithms 41 and 42, also for the inputs with the largest unreduced sums.
  - **Rounding:** `Power2Round` and `Decompose` on all of `Z_q`, and
    `UseHint(MakeHint(z, r), r) = HighBits(r + z)`.
  - **Sampling:** the range and weight of the results, and the order of the seeds.
  - **ML-DSA:**
    - round trips, `t₁·2^d + t₀ = A·s₁ + s₂`, and external `μ`;
    - rejection of any changed signature, message, context or key, of wrong lengths, and
      of a second encoding of the same signature;
    - the exact limits of rejection sampling: inputs were searched for that land on
      either side of the limits for `z`, `r₀` and the weight of the hint.
  - **HashML-DSA:** every parameter set with every pre-hash function, and separation from
    ML-DSA and between the functions.
- **NIST ACVP vectors** (`test/vectors/`): key generation, signing (hedged and
  deterministic) and verification, through the pure, pre-hash, internal and external-`μ`
  interfaces, for all three parameter sets.
  - They come from [usnistgov/ACVP-Server](https://github.com/usnistgov/ACVP-Server),
    pinned to a fixed commit. The repository keeps 177 of the 615 cases.
  - Regenerate them with `lake exe fetch_acvp [--per-group N]` (needs `curl`); the
    fetcher is `scripts/FetchACVP.lean`.
  - To run all of them:
    `lake exe fetch_acvp --per-group 1000 --out DIR && MLDSA_VECTORS=DIR lake test`.
- **Known-answer files for round-3 Dilithium** (`Tests/Dilithium.lean`): the tests regenerate
  all 100 test cases for each version and parameter set, with deterministic and with
  randomized signing, using NIST's AES-based random generator. They then check SHA-256 hashes:
  - version 3.0: the whole file, against the file in NIST's round-3 package;
  - version 3.1: the first test case, against the `nistkat-sha256` that the Dilithium team
    published, and the whole file, against the output of the team's reference C code (tag
    `v3.1`) for the same inputs. No hash of the whole file is published for this version.

  AES-256 and the generator are written in Lean for the tests only (`Tests/AES.lean`,
  `Tests/NistDRBG.lean`).
- **OpenSSL interoperability** (`scripts/openssl_interop.sh`, needs OpenSSL ≥ 3.5):
  - from the same seed, both produce identical keys;
  - with the same randomness, both produce identical signatures;
  - each accepts the other's hedged signatures and rejects tampered ones;
  - the same for external `μ`, and for HashML-DSA with all twelve pre-hash functions
    (OpenSSL signs the formatted message, since it does not implement HashML-DSA itself).

One condition is not exercised by any test: signing starts again if `‖c·t₀‖∞ ≥ γ₂`
(Algorithm 7, line 28). For ML-DSA-65 and ML-DSA-87 that cannot happen, which
`MLDSA/Facts.lean` proves. For ML-DSA-44 it is possible but very unlikely, since `γ₂` is more
than six standard deviations of a coefficient of `c·t₀`.

## Layout

```
MLDSA/          the implementation: one file per section of FIPS 204 (see table above),
                then Dilithium
MLDSA.lean      library root
Main.lean       the `mldsa` command-line tool
Tests/          test suite (`lake test`); Tests/Main.lean is the runner, *Vectors.lean hold
                test vectors, AES and NistDRBG are test-only primitives
Tests.lean      imports every test module
test/vectors/   NIST ACVP known-answer vectors (subset)
scripts/        ACVP vector fetcher (FetchACVP.lean, `lake exe fetch_acvp`),
                OpenSSL interoperability check, compilation check
Makefile        build / clean / check / test / interop targets
```
