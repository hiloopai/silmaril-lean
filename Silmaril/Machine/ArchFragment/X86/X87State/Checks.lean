module

import Silmaril.Machine.ArchFragment.X86.X87State.Thms

/-! # Stack wraparound and retention of an unsupported register image -/

namespace Silmaril.Machine.ArchFragment.X87State

private def pushed := (project .reset).push ⟨0x7FFF, 7⟩

example : pushed.top = 7 ∧ pushed.empty 0 = false ∧ pushed.st 0 = ⟨0x7FFF, 7⟩ := by
  decide +kernel

example : pushed.pop.top = 0 ∧ pushed.pop.empty 7 = true ∧
    pushed.pop.read 7 = ⟨0x7FFF, 7⟩ := by decide +kernel

end Silmaril.Machine.ArchFragment.X87State
