module

public import Silmaril.SSA.StrongIndexed.Defs
import Silmaril.Proofs.SSA.StrongIndexed.Strength

public section

namespace Silmaril.SSA.StrongIndexed.Proofs

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open _root_.SSA (Model Distributive IterOn Freyd StrongMonad)
open _root_.SSA.Distributive
open scoped _root_.SSA

universe u v
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
variable (M : Model V) {A B C Δ : V}

theorem bind_eq (f : M.Kd.Hom Δ A) (g : M.Kd.Hom (Δ ⊗ A) B) :
    M.Kd.bind f g = (direct M).bind f g := by
  rw [← M.Kd.toFreyd_toIndexed_bind]
  change M.Kd.comp (M.Kd.pure (lift (𝟙 Δ) (𝟙 Δ))) (M.Kd.comp (M.Kd.act Δ f) g) = _
  erw [before, StrongIndexed.comp_eq, StrongIndexed.act_eq, Category.assoc,
    lift_whiskerLeft_assoc, Category.id_comp]
  rfl

theorem copair_eq (f : M.Kd.Hom A C) (g : M.Kd.Hom B C) : M.Kd.copair f g = desc f g := by
  apply desc_ext
  · rw [inl_desc, ← before, M.Kd.inl_copair]
  · rw [inr_desc, ← before, M.Kd.inr_copair]

theorem freyd_eq : (direct M).toFreyd = M.Kd.toFreyd := by
  refine Freyd.ext_heq rfl ?_ ?_ ?_ ?_ <;> apply heq_of_eq
  · funext A B C f g
    exact (StrongIndexed.comp_eq M f g).symm
  · funext A B f
    exact (StrongIndexed.pure_eq M f).symm
  · funext Δ A B f
    exact (StrongIndexed.act_eq M Δ f).symm
  · funext A B C f g
    exact (copair_eq M f g).symm

variable (it : IterOn M.Kd)

theorem fixpoint (f : M.Kd.Hom A (B ⊕ₒ A)) :
    (M.Kd.withIter it).dagger f =
      f ≫ (direct M).ext (desc ((direct M).unit B) ((M.Kd.withIter it).dagger f)) := by
  have h := (M.Kd.withIter it).fixpoint f
  erw [StrongIndexed.comp_eq, copair_eq, StrongIndexed.pure_eq, ← StrongMonad.unit_eq_ret] at h
  exact h

theorem naturality (f : M.Kd.Hom A (B ⊕ₒ A)) (g : M.Kd.Hom B C) :
    (M.Kd.withIter it).dagger f ≫ (direct M).ext g =
      (M.Kd.withIter it).dagger (f ≫ (direct M).ext
        (desc (g ≫ (monad M).map (inl C A)) ((direct M).ret (inr C A)))) := by
  have h := (M.Kd.withIter it).naturality f g
  erw [after, StrongIndexed.comp_eq, StrongIndexed.comp_eq, copair_eq, StrongIndexed.pure_eq] at h
  exact h

theorem codiagonal (f : M.Kd.Hom A ((B ⊕ₒ A) ⊕ₒ A)) :
    (M.Kd.withIter it).dagger (f ≫ (monad M).map (desc (𝟙 (B ⊕ₒ A)) (inr B A))) =
      (M.Kd.withIter it).dagger ((M.Kd.withIter it).dagger f) := by
  have h := (M.Kd.withIter it).codiagonal f
  erw [after] at h
  exact h

theorem uniformity (f : M.Kd.Hom A (B ⊕ₒ A)) (g : M.Kd.Hom C (B ⊕ₒ C)) (h : A ⟶ C)
    (hyp : f ≫ (monad M).map (desc (inl B C) (h ≫ inr B C)) = h ≫ g) :
    (M.Kd.withIter it).dagger f = h ≫ (M.Kd.withIter it).dagger g := by
  have k := (M.Kd.withIter it).uniformity f g h
  erw [after, before, before] at k
  exact k hyp

theorem dagger_strength (Δ : V) (f : M.Kd.Hom A (B ⊕ₒ A)) :
    Δ ◁ (M.Kd.withIter it).dagger f ≫ strength M Δ B =
      (M.Kd.withIter it).dagger (Δ ◁ f ≫ strength M Δ (B ⊕ₒ A) ≫
        (monad M).map (distl Δ B A)) := by
  have h := (M.Kd.withIter it).strength Δ f
  erw [after, act_eq, act_eq, Category.assoc] at h
  exact h

end Silmaril.SSA.StrongIndexed.Proofs
