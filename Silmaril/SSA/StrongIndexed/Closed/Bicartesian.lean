module

public import Silmaril.SSA.StrongIndexed.Closed.Copowers
public import Mathlib.CategoryTheory.Monad.Limits
import Silmaril.Proofs.SSA.StrongIndexed.Closed.Coproducts

/-! # Contextual products and coproducts of algebras -/

@[expose] public section

namespace Silmaril.SSA.StrongIndexed.Closed

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open _root_.SSA (StrongMonad Distributive)

universe u v
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V]
open Limits
variable {T : StrongMonad V} {Γ : V} {P Q R : T.toMonad.Algebra}

def trivialAlg (T : StrongMonad V) : T.toMonad.Algebra where
  A := 𝟙_ V
  a := toUnit _
  unit := toUnit_unique _ _
  assoc := toUnit_unique _ _

def bang (Γ : V) (P : T.toMonad.Algebra) : Arr Γ P (trivialAlg T) :=
  ⟨toUnit _, toUnit_unique _ _⟩

theorem bang_ext (f g : Arr Γ P (trivialAlg T)) : f = g :=
  Subtype.ext (toUnit_unique _ _)

section Initial

variable [Distributive V]

def init (Γ : V) (Q : T.toMonad.Algebra) : Arr Γ (T.toMonad.free.obj Distributive.zero) Q :=
  (generators ..).symm Distributive.abort

theorem init_ext (f g : Arr Γ (T.toMonad.free.obj Distributive.zero) Q) : f = g :=
  (generators ..).injective (Distributive.abort_ext _ _)

/-- Joint free generators, modulo the relations of the two summands. -/
theorem binaryCoproducts (T : StrongMonad V) [HasCoequalizers T.toMonad.Algebra] :
    HasBinaryCoproducts T.toMonad.Algebra :=
  Proofs.binaryCoproducts T

end Initial

/-- One sufficient condition on the base and the underlying endofunctor. -/
theorem coequalizersOfPreserves (T : StrongMonad V) [HasCoequalizers V]
    [PreservesColimitsOfShape WalkingParallelPair T.toFunctor] :
    HasCoequalizers T.toMonad.Algebra :=
  ⟨fun D => Monad.forget_creates_colimits_of_monad_preserves D⟩

section Products

/-- Binary products exist because the forgetful functor creates them. -/
scoped instance algebraProducts : HasBinaryProducts T.toMonad.Algebra :=
  ⟨fun D => Monad.hasLimit_of_comp_forget_hasLimit D⟩

variable [HasCoequalizers T.toMonad.Algebra]

theorem comp_out (f : copower Γ P ⟶ Q) (g : Q ⟶ R) :
    comp (outOfCopower Γ P Q f) (const Γ g) = outOfCopower Γ P R (f ≫ g) := by
  apply Subtype.ext
  simp [outOfCopower_apply]

/-- Reduce to the ordinary product by applying the copower universal property. -/
noncomputable def pair (f : Arr Γ P Q) (g : Arr Γ P R) : Arr Γ P (Q ⨯ R) :=
  outOfCopower Γ P _ (prod.lift ((outOfCopower ..).symm f) ((outOfCopower ..).symm g))

@[simp] theorem pair_fst (f : Arr Γ P Q) (g : Arr Γ P R) :
    comp (pair f g) (const Γ prod.fst) = f := by
  simp [pair, comp_out]

@[simp] theorem pair_snd (f : Arr Γ P Q) (g : Arr Γ P R) :
    comp (pair f g) (const Γ prod.snd) = g := by
  simp [pair, comp_out]

theorem pair_ext {f g : Arr Γ P (Q ⨯ R)} (hf : comp f (const Γ prod.fst) = comp g (const Γ prod.fst))
    (hs : comp f (const Γ prod.snd) = comp g (const Γ prod.snd)) : f = g := by
  obtain ⟨f, rfl⟩ := (outOfCopower ..).surjective f
  obtain ⟨g, rfl⟩ := (outOfCopower ..).surjective g
  simp only [comp_out, Equiv.apply_eq_iff_eq] at *; exact prod.hom_ext hf hs

end Products

section Coproducts

variable [MonoidalClosed V]

theorem comp_into (f : P ⟶ Q) (g : Arr Γ Q R) :
    intoPower Γ _ _ (comp (const Γ f) g) = f ≫ intoPower Γ _ _ g := by
  apply Monad.Algebra.Hom.ext
  change MonoidalClosed.curry _ = f.f ≫ MonoidalClosed.curry _
  rw [const_comp, MonoidalClosed.curry_natural_left]

variable [HasBinaryCoproducts T.toMonad.Algebra]

/-- Reduce to the ordinary coproduct by applying the power universal property. -/
noncomputable def copair (f : Arr Γ P R) (g : Arr Γ Q R) : Arr Γ (P ⨿ Q) R :=
  (intoPower ..).symm (coprod.desc (intoPower Γ _ _ f) (intoPower Γ _ _ g))

@[simp] theorem inl_copair (f : Arr Γ P R) (g : Arr Γ Q R) :
    comp (const Γ coprod.inl) (copair f g) = f := by
  apply (intoPower ..).injective
  simp [copair, comp_into]

@[simp] theorem inr_copair (f : Arr Γ P R) (g : Arr Γ Q R) :
    comp (const Γ coprod.inr) (copair f g) = g := by
  apply (intoPower ..).injective
  simp [copair, comp_into]

theorem copair_ext {f g : Arr Γ (P ⨿ Q) R}
    (hl : comp (const Γ coprod.inl) f = comp (const Γ coprod.inl) g)
    (hr : comp (const Γ coprod.inr) f = comp (const Γ coprod.inr) g) : f = g := by
  apply (intoPower ..).injective
  apply coprod.hom_ext <;> simp only [← comp_into, hl, hr]

end Coproducts

end Silmaril.SSA.StrongIndexed.Closed
