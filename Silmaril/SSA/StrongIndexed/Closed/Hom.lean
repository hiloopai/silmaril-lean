module

public import Silmaril.SSA.StrongIndexed.Closed.Arrows
import Silmaril.Proofs.SSA.StrongIndexed.Closed.Linear

/-! # The internal hom of algebras as an equalizer -/

@[expose] public section

namespace Silmaril.SSA.StrongIndexed.Closed

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open _root_.SSA (StrongMonad Distributive)

universe u v
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V]
open MonoidalClosed Limits
variable {T : StrongMonad V} {Γ Δ X Y : V} (P Q : T.toMonad.Algebra)

/-- Exchange two components of a context. -/
def swap (X Y : V) := lift (snd X Y) (fst X Y)

@[reassoc (attr := simp)] theorem swap_swap (X Y : V) : swap X Y ≫ swap Y X = 𝟙 _ := by
  simp [swap]

theorem swap_whisker (u : Δ ⟶ Γ) (X : V) :
    swap Δ X ≫ X ◁ u = u ▷ X ≫ swap Γ X := by
  simp [swap]

def exchange (Γ Δ : V) : Arr (Δ ⊗ Γ) P Q ≃ Arr (Γ ⊗ Δ) P Q where
  toFun := reidx (swap Γ Δ)
  invFun := reidx (swap Δ Γ)
  left_inv f := by apply Subtype.ext; simp [reidx, ← comp_whiskerRight_assoc]
  right_inv f := by apply Subtype.ext; simp [reidx, ← comp_whiskerRight_assoc]

variable [MonoidalClosed V]

/-- Uncurry in the second variable. -/
def unc (Γ X Y : V) : (Γ ⟶ (ihom X).obj Y) ≃ (Γ ⊗ X ⟶ Y) where
  toFun f := swap Γ X ≫ uncurry f
  invFun g := curry (swap X Γ ≫ g)
  left_inv f := by simp
  right_inv g := by simp

theorem unc_comp (u : Δ ⟶ Γ) (f : Γ ⟶ (ihom X).obj Y) :
    unc Δ X Y (u ≫ f) = u ▷ X ≫ unc Γ X Y f := by
  change swap Δ X ≫ uncurry (u ≫ f) = u ▷ X ≫ swap Γ X ≫ uncurry f
  rw [uncurry_natural_left, ← Category.assoc, swap_whisker, Category.assoc]

/-- Precompose with the source action. -/
def preAct : (ihom P.A).obj Q.A ⟶ (ihom (T.obj P.A)).obj Q.A :=
  (unc _ _ _).symm (_ ◁ P.a ≫ unc _ _ _ (𝟙 _))

/-- Apply the strong functor and postcompose with the target action. -/
def postAct : (ihom P.A).obj Q.A ⟶ (ihom (T.obj P.A)).obj Q.A :=
  (unc _ _ _).symm (extend Q (unc _ _ _ (𝟙 _)))

theorem equalizes_iff (f : Γ ⟶ (ihom P.A).obj Q.A) :
    f ≫ preAct P Q = f ≫ postAct P Q ↔ Linear P Q (unc _ _ _ f) := by
  rw [← (unc _ _ _).injective.eq_iff, unc_comp, unc_comp, preAct, postAct,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply, ← whisker_exchange_assoc,
    Proofs.reidx_extend, ← unc_comp, Category.comp_id, Linear]

variable [HasEqualizers V]

noncomputable abbrev hom := equalizer (preAct P Q) (postAct P Q)

/-- Natural in the context, including contexts with no global elements. -/
noncomputable def decode (Γ : V) : (Γ ⟶ hom P Q) ≃ Arr Γ P Q where
  toFun f := ⟨unc _ _ _ (f ≫ equalizer.ι _ _), (equalizes_iff ..).mp (by simp [equalizer.condition])⟩
  invFun f := equalizer.lift ((unc _ _ _).symm f.val)
    ((equalizes_iff ..).mpr (by rw [Equiv.apply_symm_apply]; exact f.property))
  left_inv f := by apply equalizer.hom_ext; simp
  right_inv f := by apply Subtype.ext; simp

theorem decode_comp (u : Δ ⟶ Γ) (f : Γ ⟶ hom P Q) :
    decode P Q Δ (u ≫ f) = reidx u (decode P Q Γ f) := by
  apply Subtype.ext
  change unc _ _ _ ((u ≫ f) ≫ _) = u ▷ _ ≫ unc _ _ _ (f ≫ _)
  rw [Category.assoc, unc_comp]

end Silmaril.SSA.StrongIndexed.Closed
