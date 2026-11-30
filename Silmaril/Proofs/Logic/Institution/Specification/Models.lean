module

public import Silmaril.Logic.Institution.Specification.Defs
public import Silmaril.Logic.Inst.Satisfiability.Defs

public section

namespace Silmaril.Proofs.Logic.Institution.Specification

open CategoryTheory Silmaril.Logic.Institution

universe u v w m₁ m₂

variable {Sign : Type u} [Category.{v} Sign] {I : Sign ⥤ Room.{w, m₁, m₂}}

private theorem models_iff (P : Spec I) (M : (I.obj P.sig).Mod) :
    Theory.modelsProperty ((Spec.closure I).obj P).sentences M ↔
      M ∈ (I.obj P.sig).modelsOf P.axioms := by
  change M ∈ (I.obj P.sig).modelsOf ((I.obj P.sig).closure P.axioms) ↔ _
  rw [Room.modelsOf_closure]

theorem image_modelsOf (P : Spec I) (Γ : Set (I.obj P.sig).Sen) :
    ((Spec.restrict I).app P).mod.obj '' (((Spec.institution I).obj P).modelsOf Γ) =
      (I.obj P.sig).modelsOf (P.axioms ∪ Γ) := by
  ext M
  rw [Room.modelsOf_union]
  constructor
  · rintro ⟨N, hN, rfl⟩
    exact ⟨(models_iff P N.obj).mp N.property, hN⟩
  · rintro ⟨hA, hΓ⟩
    exact ⟨⟨M, (models_iff P M).mpr hA⟩, hΓ, rfl⟩

theorem entails_iff (P : Spec I) (Γ : Set (I.obj P.sig).Sen) (φ : (I.obj P.sig).Sen) :
    ((Spec.institution I).obj P).Entails Γ φ ↔ (I.obj P.sig).Entails (P.axioms ∪ Γ) φ := by
  change (∀ N ∈ ((Spec.institution I).obj P).modelsOf Γ, ((Spec.institution I).obj P).Sat N φ) ↔
    ∀ M ∈ (I.obj P.sig).modelsOf (P.axioms ∪ Γ), (I.obj P.sig).Sat M φ
  rw [← image_modelsOf P Γ]
  exact (Set.forall_mem_image (f := ((Spec.restrict I).app P).mod.obj)
    (p := fun M => (I.obj P.sig).Sat M φ)).symm

end Silmaril.Proofs.Logic.Institution.Specification
