module

public import Silmaril.Machine.ArchFragment.X86.StateImage.Linux.Codec
public import Silmaril.Machine.ArchFragment.X86.StateImage.Thms

public section

namespace Silmaril.Machine.ArchFragment.X86.StateImage.Linux
open Silmaril.X86 (Reg)

theorem slot_layout (g : General) (r : Reg) :
    g.layout.find? (regName r) = some (8 * g.slot r, ⟨regName r, 8, .value⟩) ∧
    8 * g.slot r + 8 ≤ g.layout.size := by
  cases g <;> cases r <;> decide +kernel

theorem read_core (g : General) (x : Image g.layout) (r : Reg) :
    x.read? (regName r) 8 = some ((g.core x).regs r) := by
  obtain ⟨h, bound⟩ := slot_layout g r
  simp [Image.read?, Image.window?, h, bound, General.core]

end Silmaril.Machine.ArchFragment.X86.StateImage.Linux
