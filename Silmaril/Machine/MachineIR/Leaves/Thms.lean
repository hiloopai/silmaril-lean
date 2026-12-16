module

public import Silmaril.Machine.MachineIR.Leaves.Defs
import Silmaril.Proofs.Machine.MachineIR.Leaves

/-! Guarantees for complete symbol extents under executable code and data
mappings. The x86 steps use the independent Str9FsXN decoder. -/

public section
namespace Silmaril.Machine.MachineIR.Leaves
open Silmaril.X86 (Word)

theorem version_valid : wellFormed versionTable = true ∧ legacyTable versionTable = true :=
  by decide +kernel

theorem size_valid : wellFormed sizeTable = true ∧ legacyTable sizeTable = true :=
  by decide +kernel

/-- The pure version leaf does not read any data apart from the return slot. -/
theorem version_returns (s : State) {pc : Word}
    (code : X86.Ext.Loaded s.memory s.cpu.core.rip (bytes versionTable)) (slot : saved s = some pc) :
    ∃ t, Returns s t 2 pc 3054001 ∧ t.memory = s.memory :=
  Proofs.Machine.MachineIR.Leaves.version_returns s code slot

/-- The file size is the entry snapshot. Only the output bytes change. -/
theorem size_returns (s : State) {pc v : Word}
    (code : X86.Ext.Loaded s.memory s.cpu.core.rip (bytes sizeTable)) (slot : saved s = some pc)
    (read : X86.Ext.loadN s.memory (s.cpu.core.read .rdi + 24) 8 = some v)
    (write : s.memory.Permitted .write (s.cpu.core.read .rsi).toNat 8)
    (text : protectedSpan (s.cpu.core.read .rsi) s.cpu.core.rip 10)
    (stack : protectedSpan (s.cpu.core.read .rsi) (s.cpu.core.read .rsp) 8) :
    ∃ t, Returns s t 4 pc 0 ∧
      X86.Ext.Stored s.memory t.memory (s.cpu.core.read .rsi).toNat (X86.Ext.leBytes v 8) :=
  Proofs.Machine.MachineIR.Leaves.size_returns s code slot read write text stack

/-- On a null pointer, lengthResult needs no accessible input bytes. -/
theorem length_returns (s : State) {pc v : Word}
    (code : X86.Ext.Loaded s.memory s.cpu.core.rip (bytes SQLite.lengthTest))
    (slot : saved s = some pc) (read : lengthResult s = some v) :
    ∃ t, Returns s t (lengthSteps s) pc v ∧ t.memory = s.memory :=
  Proofs.Machine.MachineIR.Leaves.length_returns s code slot read

/-- Identify a successful checked SSA run by its independent return witness. -/
theorem checked_eq {s t u : State} {n : Nat} {pc v : Word} {table : Table}
    (ok : legacyTable table = true) (spec : Returns s t n pc v)
    (exec : run (checkedStep (lookup table)) n s = .ok (.ok u)) : u = t :=
  Proofs.Machine.MachineIR.Leaves.checked_eq ok spec exec

end Silmaril.Machine.MachineIR.Leaves
