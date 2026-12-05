module

public import Silmaril.SSA.Isotope.Bridge.RegionIter.Order.Thms
public import Silmaril.SSA.Isotope.Bridge.RegionIter.Example.Certified.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.Soundness.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.Context.Thms

/-! # Proofs: the nested regression in an ordered model -/

public section

namespace Silmaril.Isotope.Morphism.SSAIter.Example

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory
open LambdaSSA.Semantics.Categorical (denoteRegion)

theorem nested_le_direct_proof {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] (pe : ε)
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
      denoteRegion J M (direct_typed (α := α) (Φ := Φ)) ≤ denoteRegion J M (nested_typed (α := α) (Φ := Φ)) := by
  have central : ∀ X : V, PremonoidalCategory.IsCentral
      (J.map (LetIter.ProofRelevant.Semantics.Categorical.duplicate X) ≫
        (Functor.StrongPremonoidal.tensorIso (J := J) X X).inv) := fun X => by
    obtain ⟨e, he⟩ := shared X X
    exact LetIter.Semantics.Categorical.duplicate_central_of_tensor_eqToIso J _ e he
  obtain ⟨d⟩ := encodeRegion_derivation (τ := Ty α) (β := .nil) nested_scoped (nested_typed (α := α) (Φ := Φ))
  obtain ⟨d'⟩ := encodeRegion_derivation (τ := Ty α) (β := .nil) direct_scoped (direct_typed (α := α) (Φ := Φ))
  have cert := (nested_cert (α := α) (Φ := Φ) pe).trans
    (LetIter.LocallyNameless.Equiv.refl (encodeRegion_hasType direct_scoped (direct_typed (α := α) (Φ := Φ))))
  have e := LetIter.Semantics.Categorical.denote_equiv_of_coherent_shared_tensor J M coh shared pure cert d d'
  exact ⟨(denoteRegion_le_iff_freeCodes J M comp_mono central coh nested_scoped direct_scoped
      (β := .nil) (nested_typed (α := α) (Φ := Φ)) (direct_typed (α := α) (Φ := Φ)) d d').2 (e ▸ le_rfl),
    (denoteRegion_le_iff_freeCodes J M comp_mono central coh direct_scoped nested_scoped
      (β := .nil) (direct_typed (α := α) (Φ := Φ)) (nested_typed (α := α) (Φ := Φ)) d' d).2 (e ▸ le_rfl)⟩

end Silmaril.Isotope.Morphism.SSAIter.Example
