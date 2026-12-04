module

public import Silmaril.Machine.Memory.Agrees
public import Silmaril.Machine.PossibleMemory
public meta import Silmaril.Machine.Memory.Defs
public meta import Silmaril.Machine.Memory.Agrees.Defs

/-! Executable checks of `readPacked?`, and a hole next to a defined byte. -/

namespace Silmaril.Machine.Memory.AgreesTests

/-- Bytes 1, 2 at addresses 0, 1; a hole at 2; a stored zero at 3; 9 at 4. -/
def demo : Memory := Memory.ofReader fun a =>
  if a < 2 then some (UInt8.ofNat (a + 1)) else if a = 3 then some 0 else
    if a = 4 then some 9 else none

#eval (Memory.ofReader (fun a => if a = 0 then some 0x41 else none)).readByte? 0
#eval decide ((Memory.ofReader (fun a => if a = 0 then some 0x41 else none)).readPacked? ⟨0, 1⟩ =
  some (PackedNat.ofListLEWrap [0x41]))

-- Little-endian: address 0 is the low byte.
example : (demo.readPacked? ⟨0, 2⟩).map (·.val) = some 0x0201 := by decide
-- A hole inside the span gives no read.
example : demo.readPacked? ⟨1, 3⟩ = none := by decide
-- A contained span away from the hole still reads.
example : (demo.readPacked? ⟨1, 1⟩).map (·.val) = some 2 := by decide
-- A stored zero reads `some 0`; a hole reads `none`.
example : (demo.readPacked? ⟨3, 1⟩).map (·.val) = some 0 := by decide
example : demo.readPacked? ⟨2, 1⟩ = none := by decide
-- Zero length reads the zero-width value, even at a hole.
example : (demo.readPacked? ⟨2, 0⟩).map (·.val) = some 0 := by decide
-- Adjacent pieces and their join.
example : (demo.readPacked? ⟨3, 2⟩).map (·.val) = some 0x0900 := by decide

/-! A hole next to a defined byte: span `⟨1, 2⟩` covers the byte 2 at address 1 and the hole
at address 2. The packed read is empty, while the indexed and filled reads of
`PossibleMemory` still observe the byte, so the packed read does not replace them. -/

example : demo.readPacked? ⟨1, 2⟩ = none := by decide

example : Silmaril.PossibleString.PackedSlice.read demo.point ⟨1, 2⟩ = ∅ :=
  (Memory.readPacked?_eq_none_iff demo _).mp (by decide)

example : PossibleMemory.read demo.point 1 2 = [{2}, ∅] := by
  simp [PossibleMemory.read, PossibleMemory.cell, demo, Memory.ofReader,
    List.range_succ]

example : PossibleMemory.readFill 0 demo.point demo.deterministic_point 1 2 = [2, 0] := by
  rw [PossibleMemory.readFill_point]
  decide

example : PossibleMemory.readFillSet 0 demo.point 1 2 = [{2}, {0}] := by
  rw [PossibleMemory.readFillSet_eq_map_readFill 0 demo.deterministic_point,
    PossibleMemory.readFill_point]
  rfl

end Silmaril.Machine.Memory.AgreesTests
