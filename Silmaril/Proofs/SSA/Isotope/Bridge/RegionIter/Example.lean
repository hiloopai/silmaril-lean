module

public import Silmaril.SSA.Isotope.Bridge.RegionIter.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.RegionIter.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Categorical.Coherence.FreeCodes.Thms

/-! # Proofs: the nested regression -/

public section

namespace Silmaril.Isotope.Morphism.SSAIter.Example

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory
open SSA.FiniteSum (sumTy)

variable {α Φ : Type} [HasTy Φ (Ty α)]

theorem nested_denoteRegion_proof {L : Fin 1 → Ty α}
    {hr : LambdaSSA.Region.HasType ([] : List (Ty α)) (nested Φ) (List.ofFn L)}
    {hs : (nested Φ).Scoped 1 0}
    (d : LetIter.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α)) .nil
      (encodeRegion (nested Φ) hs) (sumTy L)) :
    ∀ {V C : Type 1} [Category.{0} V] [Category.{0} C]
      [CartesianMonoidalCategory V] [SymmetricCategory V]
      [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
      [HasFiniteCoproducts V] [HasFiniteCoproducts C]
      [DistributiveTensor V] [DistributivePremonoidalCategory C]
      [Iteration C] [ElgotCategory C] (J : V ⥤ C)
      [StrongElgotFreydCategory J] [FreydCategory.CentralUnit J]
      (M : LetIter.Semantics.Categorical.TypeModel (Ty α) V) [LetIter.Semantics.Categorical.InstructionModel J M Φ],
      LetIter.Semantics.Categorical.TypingCoherent (ν := Empty) J M Φ →
      (∀ R S : V, ∃ e : J.obj R ⊗ J.obj S = J.obj (R ⊗ S),
        Functor.StrongPremonoidal.tensorIso (J := J) R S = eqToIso e) →
      LambdaSSA.Semantics.Categorical.denoteRegion J M hr =
        J.map (LambdaSSA.Acyclic.contextMap M (.nil : BoundCtx (Ty α) 0)) ≫
          LetIter.Semantics.Categorical.denote J M d ≫ J.map (decSum M L) := by
  intro V C _ _ _ _ _ _ _ _ _ _ _ _ J _ _ M _ coh shared
  have := LambdaSSA.Semantics.Categorical.RegionTypingCoherent.freeCodes (Φ := Φ) J M
  refine denoteRegion_encodeRegion J M (fun X => ?_) coh (β := .nil) hs hr d
  obtain ⟨e, he⟩ := shared X X
  exact LetIter.Semantics.Categorical.duplicate_central_of_tensor_eqToIso J _ e he

end Silmaril.Isotope.Morphism.SSAIter.Example
