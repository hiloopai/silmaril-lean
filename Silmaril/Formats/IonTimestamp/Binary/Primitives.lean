module

public import Silmaril.Formats.IonTimestamp.Grammar

/-! # Integer fields used by Ion timestamps -/

@[expose] public section

namespace Silmaril.Formats.IonTimestamp.Binary

abbrev Bytes := List UInt8

namespace Internal

def bigEndian (input : Bytes) : Nat :=
  input.foldl (fun acc byte => 256 * acc + byte.toNat) 0

def littleEndian (input : Bytes) : Nat :=
  input.foldr (fun byte acc => byte.toNat + 256 * acc) 0

/-- Ion 1.0 sign-magnitude fields distinguish both signs of zero. -/
structure SignedMagnitude where
  negative : Bool
  magnitude : Nat
  deriving DecidableEq, Repr

def SignedMagnitude.value (field : SignedMagnitude) : Int :=
  if field.negative then -(field.magnitude : Int) else field.magnitude

def signedInt : Bytes → SignedMagnitude
  | [] => ⟨false, 0⟩
  | head :: rest => ⟨head ≥ 128, bigEndian (UInt8.ofNat (head.toNat % 128) :: rest)⟩

/-- Keep the byte spelling of the self-delimiting Ion 1.0 field. -/
def varBytes : Grammar UInt8 Bytes := do
  let continuation ← .span (· < 128)
  let last ← .token
  Grammar.require (last ≥ 128)
  return continuation ++ [last]

def varUIntValue (bytes : Bytes) : Nat :=
  bytes.foldl (fun acc byte => 128 * acc + byte.toNat % 128) 0

def varUInt : Grammar UInt8 Nat := varUIntValue <$> varBytes

def varInt : Grammar UInt8 SignedMagnitude := do
  let bytes ← varBytes
  match bytes with
  | [] => .fail
  | head :: rest =>
    return ⟨head.toNat % 128 ≥ 64, varUIntValue (UInt8.ofNat (head.toNat % 64) :: rest)⟩

/-- The first one bit in little-endian order gives the total field width
(counting the terminal bit and all zero bits below it). -/
def flexBytes : Grammar UInt8 Bytes := do
  let zeroes ← .span (· == 0)
  let marker ← .token
  let width := 8 * zeroes.length + (Nat.trailingZeros marker.toNat) + 1
  let rest ← .take (width - (zeroes.length + 1))
  return zeroes ++ marker :: rest

def flexUIntValue (bytes : Bytes) : Nat :=
  littleEndian bytes >>> bytes.length

def flexUInt : Grammar UInt8 Nat := flexUIntValue <$> flexBytes

end Internal
end Silmaril.Formats.IonTimestamp.Binary
