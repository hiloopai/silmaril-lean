module

import Silmaril.Dwarf.Location.Control.Thms
meta import Silmaril.Dwarf.Location.Control.Defs

/-! # Branches, eager observations and arithmetic through the public API -/

namespace Silmaril.Dwarf.Location.Control.Tests

private def ctx : Context := { size := .byte, version := .v5 }

private def machine : Machine where
  size := .byte
  pc := 100
  mem a := if a == 1 then some 91 else none
  reg := fun _ => none

private def literal (x : Int) : Action := .push (.literal x)

-- The zero path reads a missing register. The taken path bypasses the read.
private def choice : Program :=
  ⟨.byte, [⟨0, 1, literal 7⟩, ⟨1, 2, literal 1⟩, ⟨2, 5, .bra 2⟩,
    ⟨5, 7, .push (.based 0 0)⟩, ⟨7, 8, .stackValue⟩], 8⟩

private def checked : Checked := ⟨choice, by decide +kernel⟩

example : TrueWithin choice machine none 4 ⟨8, 7, some [⟨.value, 8, 0⟩]⟩ := by
  apply (check_iff checked ..).mp
  rfl

example : eval checked machine none 3 = .error .exhausted := by rfl

example : Arithmetic.div.apply .byte 249 2 = .ok 253 := by rfl
example : Arithmetic.shra.apply .byte 249 1 = .ok 252 := by rfl

private def execute (bytes : List UInt8) (fuel : Nat := 32) : Except Error Result := do
  eval (← decode ctx bytes) machine none fuel

private def fails (bytes : List UInt8) : Option Error :=
  match execute bytes with
  | .error e => some e
  | .ok _ => none

-- A loop counts down using dup and a signed displacement from after the operand.
private def loop : List UInt8 := [0x33, 0x31, 0x1c, 0x12, 0x28, 0xfa, 0xff, 0x9f]
#guard (execute loop 14).toOption == some (.value 0)
#guard (execute loop 13).toOption == none
#guard fails [0x2f, 0xfd, 0xff] == some .exhausted
#guard (execute [0x31, 0x2f, 1, 0, 0x9f]).toOption == some (.memory 1)
#guard (execute [0x37, 0x31, 0x28, 2, 0, 0x70, 0, 0x9f]).toOption == some (.value 7)
#guard fails [0x37, 0x30, 0x28, 2, 0, 0x70, 0, 0x9f] == some (.fault (.missingRegister 0))

-- Negative target, one past the end, inside a branch operand, inside a LEB
-- even on the untaken edge, and malformed or unsupported unreachable bytes.
#guard fails [0x2f, 0xfc, 0xff] == some .badProgram
#guard fails [0x2f, 1, 0] == some .badProgram
#guard fails [0x2f, 0xff, 0xff] == some .badProgram
#guard fails [0x30, 0x28, 2, 0, 0x10, 0x80, 1] == some .badProgram
#guard fails [0x2f, 1, 0, 0xff] == some (.decode (.unsupportedOp 0xff))
#guard fails [0x2f, 0] == some (.decode (.wire .truncated))
#guard fails [0x31, 0x9f, 0x96] == some .badProgram
#guard fails (List.replicate 1025 0x96) == some (.decode .tooLong)

#guard fails [] == some .emptyDescription
#guard fails [0x31, 0x13] == some .underflow
#guard fails [0x31, 0x15, 1] == some .underflow
#guard fails [0x31, 0x32, 0x17] == some .underflow
#guard fails [0x32, 0x06, 0x13, 0x31] == some (.fault (.missingByte 2))
#guard (execute [0x31, 0x06, 0x9f]).toOption == some (.value 91)
#guard (execute [0x31, 0x32, 0x33, 0x17, 0x15, 2, 0x1c, 0x9f]).toOption == some (.value 255)
#guard (execute [0x31, 0x32, 0x14, 0x16, 0x1c, 0x9f]).toOption == some (.value 255)
#guard fails [0x31, 0x30, 0x1b] == some .zeroDivisor
#guard fails [0x31, 0x30, 0x1d] == some .zeroDivisor
#guard fails [0x08, 128, 0x08, 255, 0x1b] == some .signedOverflow
#guard fails [0x08, 128, 0x19] == some .signedOverflow
#guard fails [0x08, 128, 0x1f] == some .signedOverflow
#guard fails [0x31, 0x38, 0x26] == some (.fault .invalidWidth)
#guard (execute [0x37, 0x1f, 0x19, 0x20, 0x33, 0x1d, 0x9f]).toOption == some (.value 2)

private def spill (place : Place) : Option Bool := do
  let p ← (decode ctx [0x91, 0x79, 0x12, 0x13]).toOption
  (check p machine (some 8) 3 ⟨8, 91, some [⟨place, 8, 0⟩]⟩).toOption

#guard spill (.memory 1) == some true
#guard spill .value == some false

private def sliced : Option Result := do
  let c := Wire.Cursor.ofBytes ⟨#[0xff, 0x31, 0x2f, 1, 0, 0x9f, 0xff]⟩
  let (_, tail) ← (Wire.take 1 c).toOption
  let (block, _) ← (Wire.take 5 tail).toOption
  let p ← (readProgram { ctx with version := .v4 } block).toOption
  (eval p machine none 2).toOption

#guard sliced == some (.memory 1)

end Silmaril.Dwarf.Location.Control.Tests
