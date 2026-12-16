module

import Silmaril.Dwarf.Bindings.Trace.Thms
meta import Silmaril.Dwarf.Bindings.Trace.Defs

namespace Silmaril.Dwarf.Bindings.Trace.Examples

deriving instance DecidableEq for Except

-- One v4 inline parameter moves between registers. The third PC is in scope
-- and has a line, but the location list has a gap.
private def sections : Info.Sections
  | .info => some ⟨#[33, 0, 0, 0, 4, 0, 0, 0, 0, 0, 1,
      1, 0, 0, 0, 0, 2, 40, 3, 3, 33, 40, 3, 1, 9, 4, 34, 0, 0, 0, 0,
      0, 0, 5, 6, 0, 0]⟩
  | .abbrev => some ⟨#[
      1, 0x11, 1, 0x10, 0x17, 0, 0, 2, 0x2e, 1, 0x11, 1, 0x12, 0x0b, 0, 0,
      3, 0x1d, 1, 0x31, 0x11, 0x11, 1, 0x12, 0x0b, 0x58, 0x0b, 0x59, 0x0b, 0, 0,
      4, 5, 0, 0x31, 0x11, 2, 0x17, 0, 0, 5, 0x2e, 1, 0, 0, 6, 5, 0, 0, 0, 0]⟩
  | .loc => some ⟨#[255, 40, 0, 1, 1, 0, 0x55, 1, 2, 1, 0, 0x54, 0, 0]⟩
  | .line => some ⟨#[29, 0, 0, 0, 4, 0, 14, 0, 0, 0,
      1, 1, 1, 0, 1, 2, 0, 0, 115, 0, 0, 0, 0, 0,
      0, 2, 2, 40, 2, 5, 0, 1, 1]⟩
  | _ => none

private def idAt (pos : Nat) : DieId := ⟨0, pos⟩
private def cu : Info.UnitId := ⟨0, .info, 0⟩
private def evidence : Inline.Evidence := fun d => match d.offset with
  | 16 => .ok ⟨cu, none, cu, idAt 16, [⟨40, 43⟩], false⟩
  | 19 => .ok ⟨cu, some (idAt 16), cu, idAt 33, [⟨40, 43⟩], false⟩
  | _ => .error .unavailable

private def file : Line.FileKey := ⟨[46], [], [115]⟩

private def sample (pc reg : Nat) : Sample where
  pc
  machine := { size := .byte, pc, reg := fun _ => some 7, mem := fun _ => none }
  frameBase := none
  file := file
  line := 1
  callers := [⟨.call (idAt 19), file, 9, none⟩]
  value := .ok ⟨[⟨idAt 19, idAt 33⟩, ⟨idAt 16, idAt 16⟩], ⟨idAt 25, idAt 34⟩,
    .parameter, ⟨8, 7, some [⟨.register reg, 8, 0⟩]⟩⟩

private def run (xs : List Sample) (off : Nat := 0) : Except Trace.Error Unit := do
  let units ← (Info.decode .standard .little sections 0 .info).mapError
    (fun err => Error.setup (Projection.problem err))
  let cat : Info.Catalog := { units }
  let pin ← (Projection.target cat (idAt 16)).mapError Error.setup
  let i : Input := ⟨cat, .standard, pin, evidence, .ofSections cat (fun _ => sections),
    cu, off, { endian := .little, v4AddressSize := 1, v4CompDir := [46], sections }, .section214⟩
  Trace.validate i (.source (idAt 34)) xs

#guard run [sample 40 5, sample 41 4] = .ok ()
#guard run [sample 40 5, sample 41 5] = .error (.sample 1 41 (.binding .mismatch))
#guard run [sample 40 5, sample 41 4, sample 42 4] = .error (.sample 2 42 (.binding .unavailable))
#guard run [{ (sample 40 5) with callers := [] }] = .error (.sample 0 40 (.binding .incomplete))
#guard run [{ (sample 40 5) with line := 2 }] = .error (.sample 0 40 (.binding .mismatch))
#guard run [sample 40 5] 1 = .error (.setup .conflict)
#guard run [] = .error (.setup .incomplete)

example {i : Input} {key : Key} {xs : List Sample} {n pc : Nat} {err : CheckError}
    (bad : Trace.validate i key xs = .error (.sample n pc err)) : n < xs.length := by
  obtain ⟨_, _, _, _, _, _, _, rfl, rfl, _⟩ := first_failure bad
  simp

end Silmaril.Dwarf.Bindings.Trace.Examples
