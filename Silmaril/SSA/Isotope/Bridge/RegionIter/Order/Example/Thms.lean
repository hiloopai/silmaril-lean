module

public import Silmaril.SSA.Isotope.Bridge.RegionIter.Order.Thms
public import Silmaril.SSA.Isotope.Bridge.RegionIter.Example.Certified.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.RegionIter.Order.Example

/-! # Regression: the nested cross-level region in an ordered model

`nested_le_direct`: in every hom-ordered model over free type codes (composition
monotone, central unit, shared tensor comparisons, LetIter typing coherence,
pure primitive interpretations), the nested region of #7745 and the direct
exit refine each other natively. The native inequalities are obtained through
`denoteRegion_le_iff_freeCodes` from the compiled programs, whose arrows
agree by LetIter soundness applied to `nested_cert`.
-/

public section

namespace Silmaril.Isotope.Morphism.SSAIter.Example

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory
open LambdaSSA.Semantics.Categorical (denoteRegion)

theorem nested_le_direct {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] (pe : ε)
    {V C : Type 1} [Category.{0} V] [Category.{0} C]
    [CartesianMonoidalCategory V] [SymmetricCategory V]
    [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
    [HasFiniteCoproducts V] [HasFiniteCoproducts C]
    [DistributiveTensor V] [DistributivePremonoidalCategory C]
    [Iteration C] [ElgotCategory C] (J : V ⥤ C) [StrongElgotFreydCategory J] [FreydCategory.CentralUnit J]
    [∀ X Y : C, Preorder (X ⟶ Y)]
    (comp_mono : ∀ {X Y Z : C} {f f' : X ⟶ Y} {g g' : Y ⟶ Z}, f ≤ f' → g ≤ g' → f ≫ g ≤ f' ≫ g')
    (M : LetIter.Semantics.Categorical.TypeModel (Ty α) V) [LetIter.Semantics.Categorical.InstructionModel J M Φ]
    (coh : LetIter.Semantics.Categorical.TypingCoherent (ν := Empty) J M Φ)
    (shared : ∀ R S : V, ∃ e : J.obj R ⊗ J.obj S = J.obj (R ⊗ S),
      Functor.StrongPremonoidal.tensorIso (J := J) R S = eqToIso e)
    (pure : ∀ f : Φ, IsPure pe f → ∃ p : M.obj (instrSrc f) ⟶ M.obj (instrTrg f),
      LetIter.Semantics.Categorical.InstructionModel.denote (J := J) (M := M) f = J.map p) :
    denoteRegion J M (nested_typed (α := α) (Φ := Φ)) ≤ denoteRegion J M (direct_typed (α := α) (Φ := Φ)) ∧
      denoteRegion J M (direct_typed (α := α) (Φ := Φ)) ≤ denoteRegion J M (nested_typed (α := α) (Φ := Φ)) :=
  nested_le_direct_proof pe J comp_mono M coh shared pure

end Silmaril.Isotope.Morphism.SSAIter.Example
