module

public import Mathlib.CategoryTheory.Monoidal.Category

/-! # Duoidal categories

See Richard Garner and Ignacio López Franco, *Commutativity*, §2.1, Definition 1
([arXiv:1507.08710v2](https://arxiv.org/abs/1507.08710v2)). Their lax presentation
uses `∗` for the sequential tensor and `◦` for the parallel tensor in our convention.
The PDF at `https://arxiv.org/pdf/1507.08710v2` has SHA-256
`e2587b3c4ea560bd6d8c281752daf57c3694af0aaf67099bbc7e443eb94456e5`.
-/

@[expose] public section

namespace Silmaril.Semantics.Categories.Duoidal

open CategoryTheory

universe v u

variable {C : Type u} [Category.{v} C]

section

variable (seq par : MonoidalCategory C)

local infixr:70 " ⋆ " => seq.tensorObj
local infixr:70 " ⊗ " => par.tensorObj
local infixr:70 " ⋆ₘ " => seq.tensorHom
local infixr:70 " ⊗ₘ " => par.tensorHom
local notation "I" => seq.tensorUnit
local notation "J" => par.tensorUnit

/-- A duoidal structure on two explicitly chosen monoidal structures on `C`.

The parallel tensor and its unit are lax monoidal with respect to the sequential
tensor. The parallel associator and unitors are monoidal natural transformations.
The fields give the components of these requirements. The two `MonoidalCategory`
arguments supply the ordinary associators, unitors, naturality, pentagons and triangles.
-/
structure Structure where
  /-- Interchange from a sequential composite of parallel tensors to a parallel
  tensor of sequential composites. -/
  χ (A B X Y : C) : ((A ⊗ B) ⋆ (X ⊗ Y)) ⟶ ((A ⋆ X) ⊗ (B ⋆ Y))
  /-- Sequential multiplication of the parallel unit. -/
  μ : (J ⋆ J) ⟶ J
  /-- Parallel comultiplication of the sequential unit. -/
  δ : I ⟶ (I ⊗ I)
  /-- The lax unit comparison. -/
  u : I ⟶ J

  /-- Naturality of the tensor comparison in all four objects. -/
  χ_natural {A A' B B' X X' Y Y' : C}
      (f : A ⟶ A') (g : B ⟶ B') (h : X ⟶ X') (k : Y ⟶ Y') :
    ((f ⊗ₘ g) ⋆ₘ (h ⊗ₘ k)) ≫ χ A' B' X' Y' =
      χ A B X Y ≫ ((f ⋆ₘ h) ⊗ₘ (g ⋆ₘ k))
  /-- Lax associativity for the parallel tensor as a functor out of `C × C`. -/
  χ_seq_assoc (A B X Y Z W : C) :
    (χ A B X Y ⋆ₘ 𝟙 (Z ⊗ W)) ≫ χ (A ⋆ X) (B ⋆ Y) Z W ≫
        ((seq.associator A X Z).hom ⊗ₘ (seq.associator B Y W).hom) =
      (seq.associator (A ⊗ B) (X ⊗ Y) (Z ⊗ W)).hom ≫
        (𝟙 (A ⊗ B) ⋆ₘ χ X Y Z W) ≫ χ A B (X ⋆ Z) (Y ⋆ W)
  /-- Left lax unit law for the parallel tensor. -/
  χ_seq_leftUnit (A B : C) :
    (δ ⋆ₘ 𝟙 (A ⊗ B)) ≫ χ I I A B ≫
        ((seq.leftUnitor A).hom ⊗ₘ (seq.leftUnitor B).hom) =
      (seq.leftUnitor (A ⊗ B)).hom
  /-- Right lax unit law for the parallel tensor. -/
  χ_seq_rightUnit (A B : C) :
    (𝟙 (A ⊗ B) ⋆ₘ δ) ≫ χ A B I I ≫
        ((seq.rightUnitor A).hom ⊗ₘ (seq.rightUnitor B).hom) =
      (seq.rightUnitor (A ⊗ B)).hom

  /-- Lax associativity for the constant functor at the parallel unit. -/
  μ_assoc :
    (μ ⋆ₘ 𝟙 J) ≫ μ = (seq.associator J J J).hom ≫ (𝟙 J ⋆ₘ μ) ≫ μ
  /-- Left lax unit law for the parallel unit. -/
  μ_leftUnit : (u ⋆ₘ 𝟙 J) ≫ μ = (seq.leftUnitor J).hom
  /-- Right lax unit law for the parallel unit. -/
  μ_rightUnit : (𝟙 J ⋆ₘ u) ≫ μ = (seq.rightUnitor J).hom

  /-- Tensor compatibility of the parallel associator. -/
  χ_par_assoc (A B E X Y Z : C) :
    χ (A ⊗ B) E (X ⊗ Y) Z ≫ (χ A B X Y ⊗ₘ 𝟙 (E ⋆ Z)) ≫
        (par.associator (A ⋆ X) (B ⋆ Y) (E ⋆ Z)).hom =
      ((par.associator A B E).hom ⋆ₘ (par.associator X Y Z).hom) ≫
        χ A (B ⊗ E) X (Y ⊗ Z) ≫ (𝟙 (A ⋆ X) ⊗ₘ χ B E Y Z)
  /-- Unit compatibility of the parallel associator. -/
  δ_assoc :
    δ ≫ (δ ⊗ₘ 𝟙 I) ≫ (par.associator I I I).hom = δ ≫ (𝟙 I ⊗ₘ δ)
  /-- Tensor compatibility of the parallel left unitor. -/
  χ_par_leftUnitor (A B : C) :
    χ J A J B ≫ (μ ⊗ₘ 𝟙 (A ⋆ B)) ≫ (par.leftUnitor (A ⋆ B)).hom =
      ((par.leftUnitor A).hom ⋆ₘ (par.leftUnitor B).hom)
  /-- Tensor compatibility of the parallel right unitor. -/
  χ_par_rightUnitor (A B : C) :
    χ A J B J ≫ (𝟙 (A ⋆ B) ⊗ₘ μ) ≫ (par.rightUnitor (A ⋆ B)).hom =
      ((par.rightUnitor A).hom ⋆ₘ (par.rightUnitor B).hom)
  /-- Unit compatibility of the parallel left unitor. -/
  δ_leftCounit : δ ≫ (u ⊗ₘ 𝟙 I) ≫ (par.leftUnitor I).hom = 𝟙 I
  /-- Unit compatibility of the parallel right unitor. -/
  δ_rightCounit : δ ≫ (𝟙 I ⊗ₘ u) ≫ (par.rightUnitor I).hom = 𝟙 I

namespace Structure

/-- On a thin category the four comparison morphisms determine duoidal coherence.
The monoidal arguments can have arbitrary associator and unitor isomorphisms. -/
def ofThin [Quiver.IsThin C]
    (χ : ∀ A B X Y : C, ((A ⊗ B) ⋆ (X ⊗ Y)) ⟶ ((A ⋆ X) ⊗ (B ⋆ Y)))
    (μ : (J ⋆ J) ⟶ J) (δ : I ⟶ (I ⊗ I)) (u : I ⟶ J) : Structure seq par := by
  refine ⟨χ, μ, δ, u, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    intros
    exact Subsingleton.elim _ _

end Structure

/-- The extra laws required for a duoidal structure enriched in posets. The
chosen hom partial orders are shared by composition and both tensors. A
`Structure seq par` together with `Pos seq par` gives a Pos-enriched duoidal
category. The comparison and coherence morphisms act monotonically by composition.
-/
structure Pos [∀ X Y : C, PartialOrder (X ⟶ Y)] : Prop where
  comp_mono {X Y Z : C} {f f' : X ⟶ Y} {g g' : Y ⟶ Z} :
    f ≤ f' → g ≤ g' → f ≫ g ≤ f' ≫ g'
  seq_mono {X X' Y Y' : C} {f f' : X ⟶ X'} {g g' : Y ⟶ Y'} :
    f ≤ f' → g ≤ g' → f ⋆ₘ g ≤ f' ⋆ₘ g'
  par_mono {X X' Y Y' : C} {f f' : X ⟶ X'} {g g' : Y ⟶ Y'} :
    f ≤ f' → g ≤ g' → f ⊗ₘ g ≤ f' ⊗ₘ g'

end

end Silmaril.Semantics.Categories.Duoidal
