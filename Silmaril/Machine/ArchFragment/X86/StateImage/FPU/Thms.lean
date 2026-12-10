module

public import Silmaril.Machine.ArchFragment.X86.StateImage.FPU.Codec
public import Silmaril.Machine.ArchFragment.X86.StateImage.Thms

public section

namespace Silmaril.Machine.ArchFragment.X86.StateImage.FPU

theorem logical_physical (sw : BitVec 16) (i : Fin 8) : logical sw (physical sw i) = i := by
  unfold logical physical
  omega

theorem physical_logical (sw : BitVec 16) (r : Fin 8) : physical sw (logical sw r) = r := by
  unfold logical physical
  omega

theorem saved_read (o : Operand) (x : Image (fsave o)) (i : Fin 8) :
    (savedState o x).read (physical (savedState o x).status i) = savedSlot o x i := by
  simp [savedState, logical_physical]

theorem fx_read {p : Pointers} (x : Image (fx p)) (i : Fin 8) :
    (fxState x).read (physical (fxState x).status i) = fxST x i := by
  simp [fxState, logical_physical]

/-- The abridged tag alone cannot distinguish valid from zero. -/
theorem occupancy_collision : (0 : BitVec 16) ≠ 1 ∧ ∀ r, occupied 0 r = occupied 1 r := by
  decide +kernel

end Silmaril.Machine.ArchFragment.X86.StateImage.FPU
