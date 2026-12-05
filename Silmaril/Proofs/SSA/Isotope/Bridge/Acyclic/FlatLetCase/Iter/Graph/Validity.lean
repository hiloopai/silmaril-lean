module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Graph.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.Syntactic.AbortSequence.Category.Model.LocallySmallValidity.Defs
public import Silmaril.SSA.Isotope.LetIter.Categorical.Context.Thms

/-! # Proofs: validity of compiled flat graphs -/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory
open LambdaSSA.Semantics.Categorical (RegionTypingCoherent denoteRegion ctxObj)
open LetIter.Semantics.Categorical.Syntactic (RepairedLocallySmallValidity)

variable {τ Φ ε : Type} [TypeFormers τ] [HasTy Φ τ] [HasEff Φ ε] (pe : ε)
  {n n' exits c : Nat} {g : FiniteCFG Φ (n + 1) exits c} {g' : FiniteCFG Φ (n' + 1) exits c}
  {β : BoundCtx τ c} {R : Fin (n + 1) → τ} {R' : Fin (n' + 1) → τ} {D : Fin exits → τ}

theorem denoteRegion_eq_of_valid_proof (w : Witness g β R D) (w' : Witness g' β R' D)
    (h : RepairedLocallySmallValidity pe w.graphD w'.graphD) :
    ∀ {V C : Type 1} [Category.{0} V] [Category.{0} C]
      [CartesianMonoidalCategory V] [SymmetricCategory V]
      [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
      [HasFiniteCoproducts V] [HasFiniteCoproducts C]
      [DistributiveTensor V] [DistributivePremonoidalCategory C]
      [Iteration C] [ElgotCategory C] (J : V ⥤ C)
      [StrongElgotFreydCategory J] [FreydCategory.CentralUnit J]
      (M : LetIter.Semantics.Categorical.TypeModel τ V) [LetIter.Semantics.Categorical.InstructionModel J M Φ]
      [RegionTypingCoherent (Φ := Φ) J M],
      LetIter.Semantics.Categorical.TypingCoherent (ν := Empty) J M Φ →
      (∀ R S : V, ∃ e : J.obj R ⊗ J.obj S = J.obj (R ⊗ S),
        Functor.StrongPremonoidal.tensorIso (J := J) R S = eqToIso e) →
      (∀ f : Φ, IsPure pe f → ∃ p : M.obj (instrSrc f) ⟶ M.obj (instrTrg f),
        LetIter.Semantics.Categorical.InstructionModel.denote (J := J) (M := M) f = J.map p) →
      denoteRegion J M w.hasType.erase = denoteRegion J M w'.hasType.erase := by
  intro V C _ _ _ _ _ _ _ _ _ _ _ _ J _ _ M _ _ coh shared pure
  obtain ⟨e, he⟩ := shared (ctxObj M β.toList) (ctxObj M β.toList)
  have central := LetIter.Semantics.Categorical.duplicate_central_of_tensor_eqToIso J _ e he
  rw [w.denoteRegion_graphD J M central, w'.denoteRegion_graphD J M central, h J M coh shared pure]

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
