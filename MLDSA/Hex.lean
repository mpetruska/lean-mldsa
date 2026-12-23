/-!
# Hexadecimal helpers

Conversion between `ByteArray` and lowercase hex strings, used by the tests
and the command-line tool.
-/

namespace MLDSA.Hex

private def hexChars : Array Char :=
  #['0', '1', '2', '3', '4', '5', '6', '7', '8', '9', 'a', 'b', 'c', 'd', 'e', 'f']

/-- Encode bytes as a lowercase hex string. -/
def encode (b : ByteArray) : String := Id.run do
  let mut s := ""
  for byte in b do
    s := s.push hexChars[(byte.toNat / 16)]!
    s := s.push hexChars[(byte.toNat % 16)]!
  return s

private def hexVal? (c : Char) : Option Nat :=
       if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

/-- Decode a hex string (upper or lower case, surrounding whitespace ignored). -/
def decode? (s : String) : Option ByteArray := do
  let cs := s.trimAscii.toString.toList.toArray
  if cs.size % 2 != 0 then none
  let mut out := ByteArray.emptyWithCapacity (cs.size / 2)
  for i in [0:cs.size / 2] do
    let hi ← hexVal? cs[2 * i]!
    let lo ← hexVal? cs[2 * i + 1]!
    out := out.push (hi * 16 + lo).toUInt8
  return out

/-- Decode a hex string, panicking on malformed input (for hard-coded test data). -/
def decode! (s : String) : ByteArray :=
  match decode? s with
  | some b => b
  | none => panic! s!"invalid hex string: {s}"

end MLDSA.Hex
