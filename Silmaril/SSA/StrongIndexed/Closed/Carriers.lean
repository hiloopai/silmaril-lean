module

public import Silmaril.SSA.StrongIndexed.Closed.Model

/-! # The algebra carrier is represented by the free algebra on one generator -/

@[expose] public section

namespace Silmaril.SSA.StrongIndexed.Closed

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits
open _root_.SSA (StrongMonad Distributive)

universe u v
variable {V : Type (max u v)} [Category.{v} V] [CartesianMonoidalCategory V]
  {T : StrongMonad V} {Γ Δ : V} {P Q : T.toMonad.Algebra}

abbrev one (T : StrongMonad V) := T.toMonad.free.obj (𝟙_ V)

/-- Evaluate a contextual algebra arrow at the distinguished generator. -/
def read (Γ : V) (Q : T.toMonad.Algebra) : Arr Γ (one T) Q ≃ (Γ ⟶ Q.A) :=
  (generators Γ _ Q).trans
    { toFun := fun f => (ρ_ Γ).inv ≫ f
      invFun := fun f => (ρ_ Γ).hom ≫ f
      left_inv f := by simp
      right_inv f := by simp }

theorem read_apply (f : Arr Γ (one T) Q) :
    read Γ Q f = lift (𝟙 Γ) (toUnit Γ ≫ T.unit _) ≫ f.val := by
  change (ρ_ Γ).inv ≫ Γ ◁ T.unit _ ≫ f.val = _
  rw [← Category.assoc]; congr 1; ext <;> simp

theorem read_reidx (u : Δ ⟶ Γ) (f : Arr Γ (one T) Q) :
    read Δ Q (reidx u f) = u ≫ read Γ Q f := by
  simp [read_apply, reidx, comp_lift_assoc]

theorem read_comp (f : Arr Γ (one T) P) (g : Arr Γ P Q) :
    read Γ Q (comp f g) = lift (𝟙 Γ) (read Γ P f) ≫ g.val := by
  simp [read_apply, comp, seq, comp_lift_assoc]

variable [MonoidalClosed V] [HasEqualizers V]

noncomputable def readHom (Γ : V) (Q : T.toMonad.Algebra) :
    (Γ ⟶ hom (one T) Q) ≃ (Γ ⟶ Q.A) :=
  (decode _ _ _).trans (read Γ Q)

theorem readHom_comp (u : Δ ⟶ Γ) (f : Γ ⟶ hom (one T) Q) :
    readHom Δ Q (u ≫ f) = u ≫ readHom Γ Q f := by
  simp only [readHom, Equiv.trans_apply, decode_comp, read_reidx]

/-- The carrier isomorphism is natural on generalized elements. -/
noncomputable def unitIso (Q : T.toMonad.Algebra) : hom (one T) Q ≅ Q.A where
  hom := readHom _ Q (𝟙 _)
  inv := (readHom _ Q).symm (𝟙 _)
  hom_inv_id := by
    apply (readHom ..).injective
    rw [readHom_comp, Equiv.apply_symm_apply, Category.comp_id]
  inv_hom_id := by rw [← readHom_comp, Category.comp_id, Equiv.apply_symm_apply]

theorem comp_unitIso (f : Γ ⟶ hom (one T) Q) : f ≫ (unitIso Q).hom = readHom Γ Q f := by
  change f ≫ readHom _ Q (𝟙 _) = _
  rw [← readHom_comp, Category.comp_id]

end Silmaril.SSA.StrongIndexed.Closed
