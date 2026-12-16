module

public import Silmaril.Dwarf.Validation.Defs
import Silmaril.Dwarf.Bindings.Local.Thms
import Silmaril.Dwarf.Frame.Program.Thms
import Silmaril.Dwarf.Location.Thms

public section
namespace Silmaril.Proofs.Dwarf.Validation
open Silmaril.Dwarf Silmaril.Dwarf.Validation

private theorem local_iff (d : Debug) (b : Bindings.Binding) (m : Location.Machine) (e : Expected) :
    checkBinding d b m e = .ok () ↔ b.observe e.object.value = e.object ∧
      ∃ p, d.plan b.entity.die = some p ∧ p.TrueAt (scope b) m e.frameBase e.object.value := by
  simp only [checkBinding, ← Location.plan_check_iff]
  by_cases h : b.observe e.object.value = e.object
  · simp only [h, ne_eq, not_true_eq_false, ite_false, true_and]
    split <;> simp_all
    split <;> simp_all
  · simp [h]

theorem check_iff (d : Debug) (w : Frame.Width) (m : Location.Machine) (key : Bindings.Key)
    (e : Expected) : check d w m key e = .ok () ↔ Correct d w m key e := by
  constructor
  · intro h
    unfold check at h
    split at h
    · cases h
    · rename_i hw
      split at h
      · cases h
      · rename_i hc
        split at h
        · cases h
        · rename_i hf
          split at h
          · cases h
          · rename_i b hb
            obtain ⟨rows, hr, hv, hu⟩ := (Bindings.lookup_iff ..).mp hb
            obtain ⟨he, p, hp, ht⟩ := (local_iff ..).mp h
            exact ⟨by grind, by grind, (Frame.validateAt_iff ..).mp hf,
              rows, b, p, hr, hv, hu, Bindings.lookup_active hb, he, hp, ht⟩
  · rintro ⟨hw, hc, hf, rows, b, p, hr, hv, hu, _, he, hp, ht⟩
    have hframe := (Frame.validateAt_iff ..).mpr hf
    have hb := (Bindings.lookup_iff ..).mpr ⟨rows, hr, hv, hu⟩
    simp [check, hw, hc, hframe, hb, (local_iff ..).mpr ⟨he, p, hp, ht⟩]

theorem check_local (d : Debug) (w : Frame.Width) (m : Location.Machine) (key : Bindings.Key)
    (e : Expected) (ok : check d w m key e = .ok ()) :
    Bindings.validateLocal d.bindings key d.storage m (some e.frameBase) (.ok e.object) = .ok () := by
  obtain ⟨_, _, _, rows, b, plan, hr, hv, hu, ha, hi, hp, ht⟩ := (check_iff ..).mp ok
  apply (Bindings.validateLocal_iff ..).mpr
  exact ⟨rows, b, e.object.value, plan.locals, hr, hv, hu, ha,
    by rw [hi], by simp [Debug.storage, hp], ht.2.2.2⟩

end Silmaril.Proofs.Dwarf.Validation
end
