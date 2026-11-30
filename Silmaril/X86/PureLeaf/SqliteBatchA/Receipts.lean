module

public import Silmaril.X86.PureLeaf.SqliteBatchA.Thms

/-! Pinned symbol bodies from scripts/sqlite-pure-batch-a/receipts.json.
The batch replay driver independently extracts the ELFs and checks this file. -/

@[expose] public section

namespace Silmaril.X86.PureLeaf.SqliteBatchA

def diagnosticGcc_walNextHashObject : FunctionObject :=
  ⟨⟨0x10760, [0x8d, 0x47, 0x01, 0x25, 0xff, 0x1f, 0x00, 0x00, 0xc3]⟩, 0, .sysv64, []⟩

theorem diagnosticGcc_walNextHash : Correct diagnosticGcc_walNextHashObject .walNextHash :=
  check_sound (by decide +kernel)

def diagnosticGcc_walHashObject : FunctionObject :=
  ⟨⟨0x10750, [0x69, 0xc7, 0x7f, 0x01, 0x00, 0x00, 0x25, 0xff, 0x1f, 0x00, 0x00, 0xc3]⟩, 0, .sysv64, []⟩

theorem diagnosticGcc_walHash : Correct diagnosticGcc_walHashObject .walHash :=
  check_sound (by decide +kernel)

def diagnosticGcc_pwr10to2Object : FunctionObject :=
  ⟨⟨0xe9a0, [0x69, 0xc7, 0x35, 0xa9, 0x01, 0x00, 0xc1, 0xf8, 0x0f, 0xc3]⟩, 0, .sysv64, []⟩

theorem diagnosticGcc_pwr10to2 : Correct diagnosticGcc_pwr10to2Object .pwr10to2 :=
  check_sound (by decide +kernel)

def diagnosticGcc_pwr2to10Object : FunctionObject :=
  ⟨⟨0xe9b0, [0x69, 0xc7, 0x41, 0x34, 0x01, 0x00, 0xc1, 0xf8, 0x12, 0xc3]⟩, 0, .sysv64, []⟩

theorem diagnosticGcc_pwr2to10 : Correct diagnosticGcc_pwr2to10Object .pwr2to10 :=
  check_sound (by decide +kernel)

def diagnosticClang_walNextHashObject : FunctionObject :=
  ⟨⟨0x25df0, [0x8d, 0x47, 0x01, 0x25, 0xff, 0x1f, 0x00, 0x00, 0xc3]⟩, 0, .sysv64, []⟩

theorem diagnosticClang_walNextHash : Correct diagnosticClang_walNextHashObject .walNextHash :=
  check_sound (by decide +kernel)

def diagnosticClang_walHashObject : FunctionObject :=
  ⟨⟨0x25de0, [0x69, 0xc7, 0x7f, 0x01, 0x00, 0x00, 0x25, 0xff, 0x1f, 0x00, 0x00, 0xc3]⟩, 0, .sysv64, []⟩

theorem diagnosticClang_walHash : Correct diagnosticClang_walHashObject .walHash :=
  check_sound (by decide +kernel)

def diagnosticClang_pwr10to2Object : FunctionObject :=
  ⟨⟨0x1f200, [0x69, 0xc7, 0x35, 0xa9, 0x01, 0x00, 0xc1, 0xf8, 0x0f, 0xc3]⟩, 0, .sysv64, []⟩

theorem diagnosticClang_pwr10to2 : Correct diagnosticClang_pwr10to2Object .pwr10to2 :=
  check_sound (by decide +kernel)

def diagnosticClang_pwr2to10Object : FunctionObject :=
  ⟨⟨0x1f0c0, [0x69, 0xc7, 0x41, 0x34, 0x01, 0x00, 0xc1, 0xf8, 0x12, 0xc3]⟩, 0, .sysv64, []⟩

theorem diagnosticClang_pwr2to10 : Correct diagnosticClang_pwr2to10Object .pwr2to10 :=
  check_sound (by decide +kernel)

-- The sibling exponent body has the same length and a different factor and shift.
example : check diagnosticGcc_pwr2to10Object .pwr10to2 = false := by decide +kernel

-- A decodable but incorrect displacement, an extra byte, and opposed ABI metadata.
example :
    check { diagnosticGcc_walNextHashObject with region :=
      ⟨0x10760, [0x8d, 0x47, 0x00, 0x25, 0xff, 0x1f, 0x00, 0x00, 0xc3]⟩ }
      .walNextHash = false := by decide +kernel

example :
    check { diagnosticGcc_walNextHashObject with region :=
      { diagnosticGcc_walNextHashObject.region with
        bytes := diagnosticGcc_walNextHashObject.region.bytes ++ [0x90] } }
      .walNextHash = false := by decide +kernel

example : check { diagnosticGcc_walNextHashObject with abi := .ms64 }
    .walNextHash = false := by decide +kernel

example : check { diagnosticGcc_walNextHashObject with entryOffset := 1 }
    .walNextHash = false := by decide +kernel

example : check { diagnosticGcc_walNextHashObject with relocationOffsets := [3] }
    .walNextHash = false := by decide +kernel

end Silmaril.X86.PureLeaf.SqliteBatchA
