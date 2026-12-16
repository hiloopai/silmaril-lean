module

import Silmaril.Dwarf.Bindings.Sections.Defs
meta import Silmaril.Dwarf.Bindings.Sections.Defs

/-! # One parameter described by legacy or indexed lists -/

namespace Silmaril.Dwarf.Bindings.Sections.Examples
open Silmaril.Dwarf

-- Both v5 tables have one offset. The sole entry is four bytes from the array start.
private def v5 (op : UInt8) : Info.Sections
  | .info => some ⟨#[23, 0, 0, 0, 5, 0, 1, 1, 0, 0, 0, 0,
      1, 12, 0, 0, 0, 12, 0, 0, 0, 2, 0, 3, 0, 0, 0]⟩
  | .abbrev => some ⟨#[1, 0x11, 1, 0x8c, 1, 0x17, 0x74, 0x17, 0, 0,
      2, 0x2e, 1, 0x55, 0x23, 0, 0, 3, 5, 0, 2, 0x22, 0, 0, 0]⟩
  | .rnglists => some ⟨#[16, 0, 0, 0, 5, 0, 1, 0, 1, 0, 0, 0, 4, 0, 0, 0,
      6, 20, 28, 0]⟩
  | .loclists => some ⟨#[18, 0, 0, 0, 5, 0, 1, 0, 1, 0, 0, 0, 4, 0, 0, 0,
      7, 25, 28, 1, op, 0]⟩
  | _ => none

-- Both legacy lists set their own base to 20.
private def v4 : Info.Sections
  | .info => some ⟨#[20, 0, 0, 0, 4, 0, 0, 0, 0, 0, 1,
      1, 2, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0]⟩
  | .abbrev => some ⟨#[1, 0x11, 1, 0, 0, 2, 0x2e, 1, 0x55, 0x17, 0, 0,
      3, 5, 0, 2, 0x17, 0, 0, 0]⟩
  | .ranges => some ⟨#[255, 20, 0, 8, 0, 0]⟩
  | .loc => some ⟨#[255, 20, 5, 8, 1, 0, 0x55, 0, 0]⟩
  | _ => none

private def standalone (offset : Nat) : Entity := ⟨⟨0, offset⟩, ⟨0, offset⟩⟩

private def run (sections : Info.Sections) (fn arg pc : Nat) : Except CheckError Unit := do
  let units ← (Info.decode .standard .little sections 0 .info).mapError
    (fun e => CheckError.binding (Projection.problem e))
  let cat := Info.Catalog.mk units []
  let src := SectionInputs.ofSections cat (fun _ => sections)
  let m : Location.Machine :=
    { size := .byte, pc, reg := fun n => if n = 5 then some 0 else none, mem := fun _ => none }
  let expected : Location.Expected := ⟨8, 0, some [⟨.register 5, 8, 0⟩]⟩
  validateDie cat .standard src.tables src.storage (standalone arg).die m none
    (.ok ⟨[standalone fn], standalone arg, .parameter, expected⟩)

deriving instance DecidableEq for Except

private def expect (label : String) (result expected : Except CheckError Unit) : IO Unit :=
  if result = expected then pure ()
  else throw (IO.userError s!"{label}: expected {repr expected}, got {repr result}")

def tests : IO Unit := do
  expect "legacy lists" (run v4 12 17 25) (.ok ())
  expect "indexed lists" (run (v5 0x55) 21 23 25) (.ok ())
  expect "gap" (run (v5 0x55) 21 23 24) (.error (.binding .unavailable))
  expect "exclusive endpoint" (run (v5 0x55) 21 23 28) (.error (.binding .absent))
  expect "register" (run (v5 0x56) 21 23 25) (.error (.machine (.missingRegister 6)))
  expect "opcode" (run (v5 0xff) 21 23 25) (.error (.binding .unsupported))
  IO.println "DWARF 4/5 concrete binding regressions passed"

end Silmaril.Dwarf.Bindings.Sections.Examples

public def main : IO Unit := Silmaril.Dwarf.Bindings.Sections.Examples.tests
