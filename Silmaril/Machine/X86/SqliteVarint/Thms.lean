module

public import Silmaril.Machine.X86.SqliteVarint.Defs
public import Silmaril.Machine.Ghidra.Varint.Defs
public import Silmaril.Machine.Ghidra.Varint.VexGhidra.Fixture
import Silmaril.Proofs.Machine.X86.SqliteVarint.Length

public section

namespace Silmaril.X86.SqliteVarint

open Silmaril.Machine.Ghidra.Varint (groups measured runLength)
open Silmaril.Machine.Ghidra.Varint.VexGhidra
open Silmaril.Process (Memory)

set_option maxRecDepth 4000 in
/-- Include the unused alignment NOP at offset 26 in the byte binding. -/
theorem length_bytes : lengthImage =
    [0x48, 0xc1, 0xef, 7, 0xb8, 1, 0, 0, 0, 0x74, 0x15, 0x0f, 0x1f, 0x44, 0, 0, 0x83, 0xc0, 1,
     0x48, 0xc1, 0xef, 7, 0x75, 0xf7, 0xc3, 0x66, 0x0f, 0x1f, 0x44, 0, 0, 0xc3] := rfl

theorem stack_linked (link : Word) : Linked (stack link) link :=
  Silmaril.Proofs.Machine.X86.SqliteVarint.stack_linked link

/-- The native run pops its caller link and has no other data accesses.
Only unsigned EAX and the unchanged data memory are equated across the three runs. -/
theorem length_agrees (x : UInt64) (s : State) (m : Memory) (link : Word)
    (entry : s.rip = 0) (arg : s.read .rdi = x.toBitVec) (sp : s.read .rsp = 8)
    (hl : Linked m link) :
    ∃ fs t, run lengthImage link 32 ⟨s, m⟩ = some (fs, t) ∧
      accesses fs = [⟨.load, 8, 8, false⟩] ∧
      t.core.rip = link ∧ t.core.read .rsp = 16 ∧ t.memory = m ∧
      eax t.core = measured x ∧
      runLength x m = .ok (eax t.core, t.memory) ∧
      Vex.runLength Fixture.vexLengthBlocks 12 x m = .ok (eax t.core, t.memory) :=
  Silmaril.Proofs.Machine.X86.SqliteVarint.length_agrees x s m link entry arg sp hl

end Silmaril.X86.SqliteVarint
