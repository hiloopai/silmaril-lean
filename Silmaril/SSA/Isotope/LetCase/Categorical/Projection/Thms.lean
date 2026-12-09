module

public import Silmaril.SSA.Isotope.LetCase.Categorical.Substitution.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Categorical.Projection

/-! # Direct LetCase denotation of one-variable projection paths

In any distributive Freyd model, over the closed one-variable context `x : X`:
- `denote_fst` and `denote_snd`: `let (a, b) = x in a` and
  `let (a, b) = x in b` denote `productIso.hom ≫ fst` and
  `productIso.hom ≫ snd` after reading `x`;
- `denote_seq`: `let y = π in T` (with `T` moved under the binder) denotes
  `f ≫ g` after reading `x`, when `π` denotes `f` and `T` denotes `g`.
-/

public section

namespace Silmaril.Isotope.LetCase.Semantics.Categorical

open CategoryTheory CategoryTheory.Limits CartesianMonoidalCategory
open scoped MonoidalCategory
open Silmaril.Isotope.LetCase.LocallyNameless
open LetIter.Semantics.Categorical (TypeModel InstructionModel boundVar)

variable {τ : Type} [TypeFormers τ] {Φ : Type} [HasTy Φ τ]
  {V : Type*} {C : Type*} [Category V] [Category C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  (J : V ⥤ C) [DistributiveFreydCategory J]
  (M : TypeModel τ V) [InstructionModel J M Φ]

local notation "Γ₀" => (Ctx.nil : Ctx Empty τ)

/-- `let (a, b) = x in a` denotes the first projection. -/
theorem denote_fst {X Y : τ} :
    denote J M (Derivation.let₂ (Φ := Φ) (Γ := Γ₀) (β := BoundCtx.nil.snoc (product X Y))
        (A := X) (B := Y) (.bv (ι := 0)) (.bv (ι := 1))) =
      J.map (boundVar M (Γ := Γ₀) (β := BoundCtx.nil.snoc (product X Y)) 0 ≫
        (M.productIso X Y).hom ≫ fst _ _) :=
  ProjectionProofs.denote_fst J M

/-- `let (a, b) = x in b` denotes the second projection. -/
theorem denote_snd {X Y : τ} :
    denote J M (Derivation.let₂ (Φ := Φ) (Γ := Γ₀) (β := BoundCtx.nil.snoc (product X Y))
        (A := X) (B := Y) (.bv (ι := 0)) (.bv (ι := 0))) =
      J.map (boundVar M (Γ := Γ₀) (β := BoundCtx.nil.snoc (product X Y)) 0 ≫
        (M.productIso X Y).hom ≫ snd _ _) :=
  ProjectionProofs.denote_snd J M

/-- Running a value-map path and then another under the binder composes them. -/
theorem denote_seq {X Y B : τ} {π T : Tm Empty Φ 1}
    (dπ : Derivation Φ Γ₀ (BoundCtx.nil.snoc X) π Y) (dT : Derivation Φ Γ₀ (BoundCtx.nil.snoc Y) T B)
    (f : M.obj X ⟶ M.obj Y) (g : M.obj Y ⟶ M.obj B)
    (hπ : denote J M dπ = J.map (boundVar M (Γ := Γ₀) (β := BoundCtx.nil.snoc X) 0 ≫ f))
    (hT : denote J M dT = J.map (boundVar M (Γ := Γ₀) (β := BoundCtx.nil.snoc Y) 0 ≫ g)) :
    denote J M (.let₁ dπ (dT.underBinder (X := X))) =
      J.map (boundVar M (Γ := Γ₀) (β := BoundCtx.nil.snoc X) 0 ≫ f ≫ g) :=
  ProjectionProofs.denote_seq J M dπ dT f g hπ hT

end Silmaril.Isotope.LetCase.Semantics.Categorical
