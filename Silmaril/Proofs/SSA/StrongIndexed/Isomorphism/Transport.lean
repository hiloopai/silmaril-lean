module

public import Silmaril.SSA.StrongIndexed.Isomorphism.Thms
public import Silmaril.SSA.StrongIndexed.Realization.Thms

public section

namespace Silmaril.SSA.StrongIndexed.Proofs

open CategoryTheory MonoidalCategory
open _root_.SSA (Distributive Model StrongMonad)

universe u v
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
variable {M : Model V} {T : StrongMonad V} (i : (direct M).toMonad ≅ T.toMonad)
  (hs : ∀ Γ A, (direct M).str Γ A ≫ i.hom.app (Γ ⊗ A) = Γ ◁ i.hom.app A ≫ T.str Γ A)

include hs
private theorem inverse_strength (Γ A : V) :
    Γ ◁ i.inv.app A ≫ (direct M).str Γ A = T.str Γ A ≫ i.inv.app (Γ ⊗ A) := by
  have cancel (B : V) : i.inv.app B ≫ i.hom.app B = 𝟙 _ :=
    (MonadIso.toNatIso i).inv_hom_id_app B
  apply (cancel_mono ((MonadIso.toNatIso i).hom.app (Γ ⊗ A))).mp
  change (_ ≫ _) ≫ i.hom.app _ = (_ ≫ _) ≫ i.hom.app _
  rw [Category.assoc, hs, ← whiskerLeft_comp_assoc, cancel, whiskerLeft_id, Category.id_comp,
    Category.assoc, cancel, Category.comp_id]

theorem pullback_linear {Γ : V} {P Q : Computation M} (w : Γ ⟶ M.hom P Q) :
    Γ ◁ (i.inv.app _ ≫ (canonical M).act P) ≫ evaluate M w =
      T.str Γ _ ≫ T.map (evaluate M w) ≫ i.inv.app _ ≫ (canonical M).act Q := by
  rw [whiskerLeft_comp_assoc, (canonical M).linear, ← Category.assoc,
    inverse_strength i hs, Category.assoc, ← i.inv.naturality_assoc]

omit hs in
theorem pullback_free (H : Actions M T) (ha : ∀ P, H.act P = i.inv.app _ ≫ (canonical M).act P) :
    HasFree H := by
  constructor
  · intro A Q f
    have h : T.map f.f ≫ H.act Q = H.act (freeObj M A) ≫ f.f := f.h
    erw [ha, ha, i.inv.naturality_assoc, Category.assoc] at h
    exact (canonical_free M).full
      ⟨f.f, (cancel_epi ((MonadIso.toNatIso i).inv.app _)).mp h⟩
  · intro A
    refine ⟨freeObj M A, ⟨?_⟩⟩
    symm
    refine Monad.Algebra.isoMk ((MonadIso.toNatIso i).symm.app A) ?_
    change T.map (i.inv.app A) ≫ H.act (freeObj M A) = T.μ.app A ≫ i.inv.app A
    erw [ha, i.inv.app_μ, Category.assoc]
    rfl

end Silmaril.SSA.StrongIndexed.Proofs
