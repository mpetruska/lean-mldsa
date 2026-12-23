#!/usr/bin/env bash
# Cross-check the Lean implementation against OpenSSL (version 3.5 or later).
#
# For each parameter set and several random seeds, messages and context strings:
#   1. OpenSSL and Lean derive a key pair from the same 32-byte seed; the public
#      and private keys must be identical.
#   2. Deterministic signatures must be identical, and so must hedged signatures
#      that use the same randomness.
#   3. OpenSSL signs with fresh randomness; Lean must accept the signature.
#   4. Lean signs with fresh randomness; OpenSSL must accept the signature.
#   5. Both must reject a tampered signature.
#   6. The same for a message representative μ ("external μ").
#   7. HashML-DSA: OpenSSL does not implement it, but can sign and verify a formatted
#      message M' as it is. The script builds M' with OpenSSL's hash functions, a
#      different one in every round, and compares signatures as in 2, 3 and 4.
#
# Usage: scripts/openssl_interop.sh [rounds [parameter-set ...]]
# The default is 4 rounds of 44, 65 and 87, which covers all twelve pre-hash functions.
set -euo pipefail

cd "$(dirname "$0")/.."
ROUNDS="${1:-4}"
SETS=("${@:2}")
[ "${#SETS[@]}" -gt 0 ] || SETS=(44 65 87)

if ! openssl list -signature-algorithms 2>/dev/null | grep -q 'ML-DSA-65'; then
  echo "error: this OpenSSL ($(openssl version)) has no ML-DSA support; version 3.5+ is needed" >&2
  exit 2
fi

lake build mldsa >/dev/null
MLDSA=.lake/build/bin/mldsa

WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT

# Binary file -> hex on stdout, and hex on stdin -> binary file.
tohex()   { od -An -v -tx1 "$1" | tr -d ' \n'; }
fromhex() { perl -e 'local $/; $_ = <STDIN>; s/\s+//g; print pack("H*", $_)' > "$1"; }

# Extract a labelled hex block (e.g. "pub:") from `openssl pkey -text` output.
section() { awk -v L="$1:" '$0 == L { f = 1; next } /^[^ ]/ { f = 0 } f { gsub(/[ :]/, ""); printf "%s", $0 }'; }

# Pick the value of a "name hex" line from the output of the mldsa tool.
field() { awk -v L="$1" '$1 == L { print $2 }'; }

# Sign or verify the file $WORK/<name> with OpenSSL: the signature goes to stdout in
# hex, or is read from the hex argument. The other arguments are -pkeyopt options.
ossl_sign() {
  local name="$1"; shift
  openssl pkeyutl -sign -rawin -inkey "$WORK/key.pem" -in "$WORK/$name" -out "$WORK/sig.bin" "${@/#/-pkeyopt=}"
  tohex "$WORK/sig.bin"
}
ossl_verify() {
  local name="$1"; fromhex "$WORK/sig.bin" <<<"$2"; shift 2
  if openssl pkeyutl -verify -rawin -pubin -inkey "$WORK/pub.pem" -in "$WORK/$name" -sigfile "$WORK/sig.bin" \
    "${@/#/-pkeyopt=}" >/dev/null 2>&1; then echo valid; else echo invalid; fi
}

# Sign or verify with Lean: the message is a hex string, and the options are the tool's.
lean_sign()   { "$MLDSA" sign "$ps" "@$WORK/sk.hex" "$@" | field signature; }
lean_verify() { "$MLDSA" verify "$ps" "@$WORK/pk.hex" "$@" || true; }

# Change the first byte of a hex string.
tamper() { if [ "${1:0:2}" = 00 ]; then echo "01${1:2}"; else echo "00${1:2}"; fi; }

# The pre-hash functions: our name, OpenSSL's name and options, and the last byte of the OID.
PREHASHES=(
  "SHA2-256:sha256:01" "SHA2-512:sha512:03" "SHAKE-128:shake128 -xoflen 32:0b"
  "SHA2-384:sha384:02" "SHA3-256:sha3-256:08" "SHAKE-256:shake256 -xoflen 64:0c"
  "SHA2-224:sha224:04" "SHA3-512:sha3-512:0a" "SHA2-512/256:sha512-256:06"
  "SHA3-384:sha3-384:09" "SHA2-512/224:sha512-224:05" "SHA3-224:sha3-224:07")

failures=0
check() {
  if [ "$2" = "$3" ] && [ -n "$2" ]; then
    echo "  ok    $1"
  else
    echo "  FAIL  $1"
    failures=$((failures + 1))
  fi
}

echo "Using $(openssl version)"
for ps in "${SETS[@]}"; do
  # Each parameter set goes on in the list of pre-hash functions where the one before ends.
  case "$ps" in 44) count=0 ;; 65) count=$ROUNDS ;; *) count=$((2 * ROUNDS)) ;; esac
  for round in $(seq 1 "$ROUNDS"); do
    echo "ML-DSA-$ps, round $round"
    seed="$(openssl rand -hex 32)"
    rnd="$(openssl rand -hex 32)"
    openssl rand -out "$WORK/msg" $((RANDOM % 1000 + 1))
    msg="$(tohex "$WORK/msg")"
    ctxlen=$((RANDOM % 255 + 1))
    ctx="$(openssl rand -hex "$ctxlen")"

    # 1. Key generation from the same seed.
    openssl genpkey -algorithm "ML-DSA-$ps" -pkeyopt "hexseed:$seed" -out "$WORK/key.pem"
    openssl pkey -in "$WORK/key.pem" -pubout -out "$WORK/pub.pem"
    text="$(openssl pkey -in "$WORK/key.pem" -text -noout)"
    lean="$("$MLDSA" keygen "$ps" "$seed")"
    check "same public key"  "$(field pk <<<"$lean")" "$(section pub <<<"$text")"
    check "same private key" "$(field sk <<<"$lean")" "$(section priv <<<"$text")"
    field pk <<<"$lean" > "$WORK/pk.hex"
    field sk <<<"$lean" > "$WORK/sk.hex"

    # 2. Signatures with the same randomness.
    check "same deterministic signature, no context" \
      "$(lean_sign "$msg" --deterministic)" "$(ossl_sign msg deterministic:1)"
    check "same deterministic signature, $ctxlen-byte context" \
      "$(lean_sign "$msg" --ctx "$ctx" --deterministic)" \
      "$(ossl_sign msg "hexcontext-string:$ctx" deterministic:1)"
    check "same hedged signature with the same randomness" \
      "$(lean_sign "$msg" --ctx "$ctx" --rnd "$rnd")" \
      "$(ossl_sign msg "hexcontext-string:$ctx" "hextest-entropy:$rnd")"

    # 3–5. Fresh randomness, in both directions, and tampered signatures.
    sig="$(ossl_sign msg "hexcontext-string:$ctx")"
    check "OpenSSL signs, Lean accepts" "$(lean_verify "$msg" "$sig" --ctx "$ctx")" valid
    check "Lean rejects a tampered signature" "$(lean_verify "$msg" "$(tamper "$sig")" --ctx "$ctx")" invalid
    check "Lean rejects another context" "$(lean_verify "$msg" "$sig")" invalid
    sig="$(lean_sign "$msg" --ctx "$ctx")"
    check "Lean signs, OpenSSL accepts" "$(ossl_verify msg "$sig" "hexcontext-string:$ctx")" valid
    check "OpenSSL rejects a tampered signature" \
      "$(ossl_verify msg "$(tamper "$sig")" "hexcontext-string:$ctx")" invalid

    # 6. External μ.
    openssl rand -out "$WORK/mu" 64
    mu="$(tohex "$WORK/mu")"
    check "external μ: same deterministic signature" \
      "$(lean_sign "$mu" --mu --deterministic)" "$(ossl_sign mu mu:1 deterministic:1)"
    check "external μ: OpenSSL signs, Lean accepts" "$(lean_verify "$mu" "$(ossl_sign mu mu:1)" --mu)" valid

    # 7. HashML-DSA: M' = 1 ‖ |ctx| ‖ ctx ‖ OID ‖ PH(M).
    IFS=: read -r hash ossl_hash oid <<<"${PREHASHES[count % ${#PREHASHES[@]}]}"
    count=$((count + 1))
    # shellcheck disable=SC2086  # $ossl_hash may contain options
    openssl dgst -$ossl_hash -binary -out "$WORK/digest" "$WORK/msg"
    fromhex "$WORK/formatted" <<<"01$(printf %02x "$ctxlen")${ctx}06096086480165030402$oid$(tohex "$WORK/digest")"
    check "HashML-DSA ($hash): same deterministic signature" \
      "$(lean_sign "$msg" --ctx "$ctx" --prehash "$hash" --deterministic)" \
      "$(ossl_sign formatted message-encoding:0 deterministic:1)"
    check "HashML-DSA ($hash): OpenSSL signs, Lean accepts" \
      "$(lean_verify "$msg" "$(ossl_sign formatted message-encoding:0)" --ctx "$ctx" --prehash "$hash")" valid
    check "HashML-DSA ($hash): Lean signs, OpenSSL accepts" \
      "$(ossl_verify formatted "$(lean_sign "$msg" --ctx "$ctx" --prehash "$hash")" message-encoding:0)" valid
  done
done

if [ "$failures" -eq 0 ]; then
  echo "All interoperability checks passed."
else
  echo "$failures interoperability check(s) FAILED."
  exit 1
fi
