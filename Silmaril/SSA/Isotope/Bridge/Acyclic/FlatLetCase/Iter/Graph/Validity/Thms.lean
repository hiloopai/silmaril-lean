module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Graph.Thms
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.ANF.Unfold.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.Syntactic.AbortSequence.Category.Model.LocallySmallValidity.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Graph.Validity

/-! # Validity of compiled cyclic flat graphs

For typed finite flat graphs `g`, `g'` with the same captured context and
ordered exits (each with at least one block; cycles allowed):

- `Witness.graph_valid_iff_iterAbortEquiv`: repaired validity of the compiled
  loops (`Witness.graphD`) is exactly LetIter abort equivalence of
  `graphTm g R` and `graphTm g' R'` (`abortEquiv_iff_repairedLocallySmallValidity`).
  The rules include `iter` congruence, fixpoint unfolding and uniformity. This
  is an equational characterization, not a decision procedure.
- `Witness.graph_valid_iff_abortEquiv`: with finite unfolding certificates
  `ua`, `ub` (native LetIter equations to embedded finite LetCase terms) and
  `PureInhabited`, validity is LetCase `AbortEquiv` of the finite terms
  (`ANF.Unfold.unfold_validAt_iff`). Unlike positional tables, flat code can
  carry constant tags, so such a certificate can traverse a reachable cycle.
- `Witness.denoteRegion_eq_of_valid`: validity implies that the original
  `.cfg` regions have equal `denoteRegion` in every repaired-class model that
  is also `RegionTypingCoherent` (via `Witness.denoteRegion_graphD`; centrality
  of the context diagonal comes from the class's shared tensor comparison).
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory
open LambdaSSA.Region (packedExitType)
open LambdaSSA.Semantics.Categorical (RegionTypingCoherent denoteRegion)
open LetIter.Semantics.Categorical.Syntactic (RepairedLocallySmallValidity)

section General

variable {τ Φ ε : Type} [TypeFormers τ] [HasTy Φ τ] [HasEff Φ ε] (pe : ε)
  {n n' exits c : Nat} {g : FiniteCFG Φ (n + 1) exits c} {g' : FiniteCFG Φ (n' + 1) exits c}
  {β : BoundCtx τ c} {R : Fin (n + 1) → τ} {R' : Fin (n' + 1) → τ} {D : Fin exits → τ}

theorem Witness.graph_valid_iff_iterAbortEquiv (w : Witness g β R D) (w' : Witness g' β R' D) :
    RepairedLocallySmallValidity pe w.graphD w'.graphD ↔
      LetIter.LocallyNameless.AbortEquiv pe (Ctx.nil : Ctx Empty τ) β (graphTm g R) (graphTm g' R')
        (packedExitType (List.ofFn D)) :=
  (LetIter.Semantics.Categorical.Syntactic.abortEquiv_iff_repairedLocallySmallValidity pe _ _).symm

theorem Witness.denoteRegion_eq_of_valid (w : Witness g β R D) (w' : Witness g' β R' D)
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
      denoteRegion J M w.hasType.erase = denoteRegion J M w'.hasType.erase :=
  denoteRegion_eq_of_valid_proof pe w w' h

end General

section Certified

open LetCase.Structural.Finite.Stop.PureAtom (PureInhabited unfold_validAt_iff)
open LetCase.LocallyNameless (AbortEquiv)
open LetCase.Structural.Reply (Γ₀)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}
  {n n' exits c : Nat} {g : FiniteCFG Φ (n + 1) exits c} {g' : FiniteCFG Φ (n' + 1) exits c}
  {β : BoundCtx (Ty α) c} {R : Fin (n + 1) → Ty α} {R' : Fin (n' + 1) → Ty α} {D : Fin exits → Ty α}

theorem Witness.graph_valid_iff_abortEquiv (hpi : PureInhabited (α := α) (Φ := Φ) pe)
    (w : Witness g β R D) (w' : Witness g' β R' D)
    {t u : LetCase.LocallyNameless.Tm Empty Φ c}
    (dt : LetCase.LocallyNameless.Derivation Φ Γ₀ β t (packedExitType (List.ofFn D)))
    (du : LetCase.LocallyNameless.Derivation Φ Γ₀ β u (packedExitType (List.ofFn D)))
    (ua : LetIter.LocallyNameless.Equiv pe (Ctx.nil : Ctx Empty (Ty α)) β (graphTm g R)
      (Morphism.CaseIter.embed t) (packedExitType (List.ofFn D)))
    (ub : LetIter.LocallyNameless.Equiv pe (Ctx.nil : Ctx Empty (Ty α)) β (graphTm g' R')
      (Morphism.CaseIter.embed u) (packedExitType (List.ofFn D))) :
    RepairedLocallySmallValidity pe w.graphD w'.graphD ↔ AbortEquiv pe Γ₀ β t u (packedExitType (List.ofFn D)) :=
  unfold_validAt_iff hpi w.graphD w'.graphD dt du ua ub

end Certified

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
