module

public import Silmaril.SSA.StrongIndexed.Closed.Powers

/-! # Copowers from coequalizers of free algebras -/

@[expose] public section

namespace Silmaril.SSA.StrongIndexed.Closed

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open _root_.SSA (StrongMonad Distributive)

universe u v
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V]
open Limits
variable {T : StrongMonad V} {Γ A X : V} {P Q : T.toMonad.Algebra}

abbrev freeMaps (X : V) (Q : T.toMonad.Algebra) := T.toMonad.adj.homEquiv X Q

theorem freeMaps_apply (f : T.toMonad.free.obj X ⟶ Q) :
    freeMaps X Q f = T.unit X ≫ f.f := by
  unfold freeMaps Monad.adj
  rw [Adjunction.mkOfHomEquiv_homEquiv]; rfl

theorem freeMaps_symm (f : X ⟶ Q.A) :
    ((freeMaps X Q).symm f).f = T.map f ≫ Q.a := by
  unfold freeMaps Monad.adj
  rw [Adjunction.mkOfHomEquiv_homEquiv]; rfl

variable (A P)

/-- The two ways of applying the source algebra operation to a generator. -/
def relAct : T.toMonad.free.obj (A ⊗ T.obj P.A) ⟶ T.toMonad.free.obj (A ⊗ P.A) :=
  T.toMonad.free.map (A ◁ P.a)

def relStr : T.toMonad.free.obj (A ⊗ T.obj P.A) ⟶ T.toMonad.free.obj (A ⊗ P.A) :=
  (freeMaps _ _).symm (T.str A P.A)

theorem coequalizes_iff (f : T.toMonad.free.obj (A ⊗ P.A) ⟶ Q) :
    relAct A P ≫ f = relStr A P ≫ f ↔ Linear P Q (freeMaps _ Q f) := by
  rw [← (freeMaps _ Q).injective.eq_iff, relAct, relStr, freeMaps, freeMaps,
    Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply]
  change _ ≫ freeMaps _ Q f = T.str _ _ ≫ f.f ↔ _
  rw [Linear, extend, ← freeMaps_symm, Equiv.symm_apply_apply]

variable [HasCoequalizers T.toMonad.Algebra]

noncomputable abbrev copower := coequalizer (relAct A P) (relStr A P)

/-- Universal property at ordinary arrows. -/
noncomputable def outOfCopower (Q : T.toMonad.Algebra) : (copower A P ⟶ Q) ≃ Arr A P Q where
  toFun f := ⟨freeMaps _ Q (coequalizer.π _ _ ≫ f),
    (coequalizes_iff ..).mp (coequalizer.condition_assoc _ _ f)⟩
  invFun f := coequalizer.desc ((freeMaps _ Q).symm f.val)
    ((coequalizes_iff ..).mpr (by erw [Equiv.apply_symm_apply]; exact f.property))
  left_inv f := by apply coequalizer.hom_ext; simp
  right_inv f := by apply Subtype.ext; simp

noncomputable def coeval : Arr A P (copower A P) := outOfCopower A P _ (𝟙 _)

theorem outOfCopower_apply (f : copower A P ⟶ Q) :
    (outOfCopower A P Q f).val = (coeval A P).val ≫ f.f := by
  change freeMaps _ _ (_ ≫ f) = freeMaps _ _ (_ ≫ 𝟙 _) ≫ f.f
  rw [Category.comp_id, freeMaps, Adjunction.homEquiv_naturality_right]
  rfl

variable [MonoidalClosed V]

/-- Transpose into a power to recover the universal property in every context. -/
noncomputable def uncop (Γ : V) (Q : T.toMonad.Algebra) :
    Arr Γ (copower A P) Q ≃ Arr (Γ ⊗ A) P Q :=
  (intoPower Γ _ _).trans ((outOfCopower A P _).trans (flatten Γ A P Q))

theorem uncop_val (f : Arr Γ (copower A P) Q) :
    (uncop A P Γ Q f).val = nest (coeval A P).val f.val := by
  change nest (outOfCopower _ _ _ (intoPower _ _ _ f)).val (eval Γ Q).val = _
  rw [outOfCopower_apply, nest, nest, whiskerLeft_comp_assoc]
  simp [intoPower, eval]

end Silmaril.SSA.StrongIndexed.Closed
