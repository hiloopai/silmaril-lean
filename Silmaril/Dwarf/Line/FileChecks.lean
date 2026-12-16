module

import Silmaril.Dwarf.Line.Thms

/-! # Independent file and path examples -/

namespace Silmaril.Dwarf.Line.FileChecks

theorem imageRelative :
    (FileKey.mk [99] [100] [110]).resolvePosix [47, 120] = some [47, 120, 47, 99, 47, 100, 47, 110] :=
  by decide +kernel

theorem absoluteDirectory :
    (FileKey.mk [99] [47, 100] [110]).resolvePosix [47, 120] = some [47, 100, 47, 110] :=
  by decide +kernel

theorem absoluteName :
    (FileKey.mk [99] [47, 100] [47, 110]).resolvePosix [47, 120] = some [47, 110] :=
  by decide +kernel

theorem noImage :
    (FileKey.mk [99] [] [98]).resolvePosix [120] = none := by decide +kernel

def dwo : Context := {
  endian := .little, v4CompDir := [], v4AddressSize := 8, split := true,
  sections := fun
    | .strOffsets => some ⟨#[12,0,0,0, 5,0,0,0, 0,0,0,0, 2,0,0,0]⟩
    | .str => some ⟨#[46,0,97,0]⟩
    | _ => none }

def splitName (index : Nat) : Option Path :=
  (splitString .little dwo.sections .dwarf32 index).toOption

theorem splitSecond : splitName 1 = some [97] := by decide +kernel
theorem pastOffsets : splitName 2 = none := by decide +kernel

end Silmaril.Dwarf.Line.FileChecks
