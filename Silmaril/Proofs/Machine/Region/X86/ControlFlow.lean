module

public import Silmaril.Machine.Region.X86.ControlFlow.Defs

public section
namespace Silmaril.Proofs.Machine.Region.X86.ControlFlow
open Silmaril.Machine.Region.X86
open Silmaril.X86 (Word MState)
open Silmaril.X86.Decompile (Decoded Region)

theorem step_iff_exec {r : CFG.Row} (ok : r.Valid) {s t : MState}
    (loaded : r.code.LoadedIn s.memory) {d : Decoded} (mem : d ∈ r.listing)
    (pc : s.core.rip.toNat = d.addr) (ret : Word) :
    (system ret).step s [] t ↔ Silmaril.X86.Ext.exec d.instr s.core s.memory = .ok t.core t.memory := by
  have direct : d.instr ≠ .ret := by
    intro eq
    have h := ok.2.1 d mem
    rw [eq] at h
    cases h
  simp only [system, Silmaril.X86.Ext.step, pc, Region.decode?_fetch ok.1 loaded mem]
  cases t
  cases Silmaril.X86.Ext.exec d.instr s.core s.memory <;> simp [direct]

end Silmaril.Proofs.Machine.Region.X86.ControlFlow
