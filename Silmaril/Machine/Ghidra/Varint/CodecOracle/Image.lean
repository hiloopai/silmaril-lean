module

public import Silmaril.Machine.Ghidra.Varint.CodecOracle.Snapshot

/-! Read the existing hex fixture independently of oracle row generation. -/

@[expose] public section

namespace Silmaril.Machine.Ghidra.Varint.CodecOracle

def hexText : String := include_str "../../../../../tools/ghidra-varint/codec/codec.hex"

def nibble (c : Char) : Option Nat :=
  let x := c.toNat
  if 48 ≤ x ∧ x ≤ 57 then some (x - 48)
  else if 97 ≤ x ∧ x ≤ 102 then some (x - 87)
  else none

def hexBytes : List Char → Option (List Nat)
  | [] => some []
  | '\n' :: rest => hexBytes rest
  | a :: b :: rest => do
    let hi ← nibble a
    let lo ← nibble b
    return (16 * hi + lo) :: (← hexBytes rest)
  | [_] => none

def image := (hexBytes hexText.toList).getD []

set_option maxRecDepth 20000 in
/-- Kernel reduction of the independently included text checks every byte,
including the unused suffix and padding outside all reached windows. -/
theorem parsed_fixture : hexBytes hexText.toList = some snapshotBytes := rfl

theorem image_eq : image = snapshotBytes := by rw [image, parsed_fixture]; rfl

end Silmaril.Machine.Ghidra.Varint.CodecOracle
