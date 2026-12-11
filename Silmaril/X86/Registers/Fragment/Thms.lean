module

public import Silmaril.X86.Registers.Fragment.Defs

public section
namespace Silmaril.X86.Registers

open Machine.ArchFragment.X86 (schema fields xmmLow ymmLow)

/-- Reuse the existing two-sided equivalence on actual schema footprints. -/
@[expose] def footprintEquiv (ks : schema.Key → Bool) :
    Machine.RegisterLayout.Footprint.Local schema.V (schema.fp ks) ≃
      Machine.ArchFragment.Registers schema.Key schema.Val ks := schema.localEquiv ks

theorem selected_core (s : Features.State) :
    selected RegisterSet.core_subset_features s =
      Machine.ArchFragment.Implements.read (S := RegisterSet.core) s.core := by
  funext ⟨r, hr⟩
  cases r <;> first | rfl | simp [RegisterSet.core] at hr

theorem gpr_cell (s : Features.State) (r : Reg) :
    readFeatures s (.gpr (.q r)) rfl = fields.get s (.gpr r) := rfl

theorem xmm_cell (s : Features.State) (i : Fin 32) :
    readFeatures s (.xmm i) rfl = xmmLow.get (fields.get s (.zmm i)) := rfl

theorem ymm_cell (s : Features.State) (i : Fin 32) :
    readFeatures s (.ymm i) rfl = ymmLow.get (fields.get s (.zmm i)) := rfl

theorem mm_st_alias (s : Features.State) (i : Fin 8) :
    readFeatures s (.mm (s.x87.phys i)) rfl = (readFeatures s (.st i) rfl).setWidth 64 := rfl

end Silmaril.X86.Registers
