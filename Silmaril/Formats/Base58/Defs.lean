module

public import Mathlib.Data.Nat.Digits.Defs

/-! # Raw Bitcoin Base58 -/

@[expose] public section

namespace Silmaril.Base58

namespace Internal

def alphabet : Array Char :=
  "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz".toList.toArray

def digitChar (digit : Nat) : Char :=
  alphabet[digit % 58]'(Nat.mod_lt _ (by decide : 0 < 58))

def digitValue? (c : Char) : Option Nat :=
  alphabet.findIdx? (· == c)

/-- Convert big-endian digits between radices, preserving their leading zero count. -/
def rebase (source target : Nat) (digits : List Nat) : List Nat :=
  let zeros := (digits.takeWhile (· == 0)).length
  let significant := digits.dropWhile (· == 0)
  let value := significant.foldl (fun acc digit => source * acc + digit) 0
  List.replicate zeros 0 ++ (Nat.digits target value).reverse

end Internal

/-- Encode raw bytes with the Bitcoin alphabet. Each leading zero byte produces
one `'1'`. The empty byte list encodes to the empty string. -/
def encode (bytes : List UInt8) : String :=
  String.ofList ((Internal.rebase 256 58 (bytes.map UInt8.toNat)).map Internal.digitChar)

/-- Decode raw Bitcoin Base58, consuming the entire string. Characters outside
the alphabet, including whitespace, cause failure. Each leading `'1'` gives
one zero byte, and the empty string decodes to `some []`. -/
def decode? (text : String) : Option (List UInt8) := do
  let digits ← text.toList.mapM Internal.digitValue?
  return (Internal.rebase 58 256 digits).map UInt8.ofNat

end Silmaril.Base58
