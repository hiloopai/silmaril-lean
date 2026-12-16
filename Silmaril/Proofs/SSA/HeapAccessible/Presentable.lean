module

public import Silmaril.SSA.HeapAccessible.Generators.Thms
public import Mathlib.CategoryTheory.Presentable.StrongGenerator

public section

namespace Silmaril.SSA.HeapAccessible.Proofs

open _root_.SSA _root_.SSA.Nom HeapSlice CategoryTheory Limits
variable (A H : Type) [Nominal A H] [DecidableEq A] [Infinite A]

theorem probes_separate : (probes A H).IsSeparating := by
  intro X Y f g h
  apply Hom.ext
  intro x
  have e := HeapSlice.congr_apply (h _ ⟨shapeOf x⟩ (nameElement x)) (origin (shapeOf x))
  simpa only [HeapSlice.comp_apply, nameElement_origin] using e

theorem strongGenerator : (probes A H).IsStrongGenerator := by
  rw [ObjectProperty.isStrongGenerator_iff]
  refine ⟨probes_separate A H, fun X Y i hi h => ?_⟩
  have hs : Function.Surjective i := by
    intro y
    obtain ⟨f, hf⟩ := h _ ⟨shapeOf y⟩ (nameElement y)
    exact ⟨f (origin (shapeOf y)), (HeapSlice.congr_apply hf _).trans (nameElement_origin y)⟩
  exact (bijection i ⟨(HeapSlice.mono_iff_injective i).mp hi, hs⟩).isIso_hom

theorem locallyFinitelyPresentable : IsLocallyFinitelyPresentable.{0} (Family A H) := by
  have := hasColimits A H
  have := Cardinal.fact_isRegular_aleph0.{0}
  apply (IsCardinalLocallyPresentable.iff_exists_isStrongGenerator (Family A H) Cardinal.aleph0).mpr
  exact ⟨probes A H, inferInstance, strongGenerator A H, fun _ ⟨s⟩ => probe_presentable s⟩

end Silmaril.SSA.HeapAccessible.Proofs
