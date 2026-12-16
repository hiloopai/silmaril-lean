module

public import Silmaril.SSA.StrongIndexed.Closed.Copowers

public section

namespace Silmaril.SSA.StrongIndexed.Closed.Proofs

open CategoryTheory Limits
open _root_.SSA (StrongMonad Distributive)
open _root_.SSA.Distributive
open scoped _root_.SSA

universe u v
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
variable {T : StrongMonad V} (P Q : T.toMonad.Algebra) {R : T.toMonad.Algebra}

private abbrev domain := T.toMonad.free.obj (T.obj P.A ⊕ₒ T.obj Q.A)
private abbrev codomain := T.toMonad.free.obj (P.A ⊕ₒ Q.A)

private def useAct : domain P Q ⟶ codomain P Q :=
  T.toMonad.free.map (desc (P.a ≫ inl _ _) (Q.a ≫ inr _ _))

private def useMap : domain P Q ⟶ codomain P Q :=
  (freeMaps _ _).symm (desc (T.map (inl _ _)) (T.map (inr _ _)))

-- A map on the joint generators descends precisely when its two restrictions
-- preserve the operations of the summands.
private theorem equations (f : codomain P Q ⟶ R) :
    useAct P Q ≫ f = useMap P Q ≫ f ↔
      (T.map (inl _ _ ≫ freeMaps _ R f) ≫ R.a = P.a ≫ inl _ _ ≫ freeMaps _ R f) ∧
      (T.map (inr _ _ ≫ freeMaps _ R f) ≫ R.a = Q.a ≫ inr _ _ ≫ freeMaps _ R f) := by
  have hf : T.map (freeMaps _ R f) ≫ R.a = f.f := by
    rw [← freeMaps_symm, Equiv.symm_apply_apply]
  simp only [Functor.map_comp, Category.assoc, hf]
  rw [← (freeMaps _ R).injective.eq_iff, useAct, useMap, freeMaps, freeMaps,
    Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply]
  rw [desc_comp, desc_comp, Category.assoc, Category.assoc]
  constructor
  · intro h
    exact ⟨by simpa using congrArg (inl _ _ ≫ ·) h.symm,
      by simpa using congrArg (inr _ _ ≫ ·) h.symm⟩
  · rintro ⟨hl, hr⟩
    exact congrArg₂ desc hl.symm hr.symm

variable [HasCoequalizers T.toMonad.Algebra]
private noncomputable abbrev joint := coequalizer (useAct P Q) (useMap P Q)
private noncomputable abbrev π := coequalizer.π (useAct P Q) (useMap P Q)

private noncomputable def il : P ⟶ joint P Q :=
  ⟨inl _ _ ≫ freeMaps _ _ (π P Q), ((equations P Q _).mp (coequalizer.condition ..)).1⟩

private noncomputable def ir : Q ⟶ joint P Q :=
  ⟨inr _ _ ≫ freeMaps _ _ (π P Q), ((equations P Q _).mp (coequalizer.condition ..)).2⟩

private noncomputable def join (f : P ⟶ R) (g : Q ⟶ R) : joint P Q ⟶ R :=
  coequalizer.desc ((freeMaps _ R).symm (desc f.f g.f))
    ((equations ..).mpr (by simp only [Equiv.apply_symm_apply, inl_desc, inr_desc]; exact ⟨f.h, g.h⟩))

private theorem leg (m : joint P Q ⟶ R) :
    freeMaps _ R (π P Q ≫ m) = desc (il P Q ≫ m).f (ir P Q ≫ m).f := by
  rw [freeMaps, Adjunction.homEquiv_naturality_right]
  apply desc_ext <;> simp [il, ir, freeMaps]

private theorem join_leg (f : P ⟶ R) (g : Q ⟶ R) :
    desc (il P Q ≫ join P Q f g).f (ir P Q ≫ join P Q f g).f = desc f.f g.f := by
  rw [← leg, join, coequalizer.π_desc, Equiv.apply_symm_apply]

private theorem binary : HasBinaryCoproduct P Q := by
  refine HasColimit.mk ⟨BinaryCofan.mk (il P Q) (ir P Q), BinaryCofan.IsColimit.mk _ (join P Q) ?_ ?_ ?_⟩
  · intro _ f g
    apply Monad.Algebra.Hom.ext
    simpa using congrArg (inl _ _ ≫ ·) (join_leg P Q f g)
  · intro _ f g
    apply Monad.Algebra.Hom.ext
    simpa using congrArg (inr _ _ ≫ ·) (join_leg P Q f g)
  · intro _ f g m hl hr
    apply coequalizer.hom_ext
    apply (freeMaps ..).injective
    change il P Q ≫ m = f at hl
    change ir P Q ≫ m = g at hr
    rw [leg, leg, join_leg, hl, hr]

theorem binaryCoproducts (T : StrongMonad V) [HasCoequalizers T.toMonad.Algebra] :
    HasBinaryCoproducts T.toMonad.Algebra :=
  letI : ∀ {X Y : T.toMonad.Algebra}, HasColimit (Limits.pair X Y) := fun {X Y} => binary X Y
  hasBinaryCoproducts_of_hasColimit_pair _

end Silmaril.SSA.StrongIndexed.Closed.Proofs
