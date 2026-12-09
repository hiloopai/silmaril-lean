module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Cyclic.Certified.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Graph.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Positional.Iter.Region.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.ANF.Unfold.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Cyclic.Certified

/-! # A reachable cycle certified by finite unfolding, through the general bridge

The flat graph `loopT` has a reachable back edge (`Cyclic.unranked`). Here it
goes through the general cyclic flat-graph bridge (`Witness.graphD`,
`Witness.graphD_denotes`) and the finite-unfolding criterion
(`ANF.Unfold.unfold_validAt_iff`):

- `loopT_cert`: a native LetIter equation from the compiled program
  `graphTm (loopT Φ)` to the packed residual `inl ()`, by two `fixpoint`
  unfoldings and case/let reductions. It follows the actual run (state
  `inl ()`, then `inr ()`, then exit `0`).
- `loopT_valid`: the compiled loop is valid against the residual in the
  repaired class, given `PureInhabited`.
- `loopT_regionDenotes`: hence, in every repaired-class model, the
  original `.cfg` region of `loopT` structurally denotes the residual's
  arrow after `contextMap` and `unpackLabel`. This agrees with the direct
  Elgot computation `Cyclic.loopT_denotes`, which needs no repaired class.

This is one certified bounded run. It is not a completeness statement for
loops without a finite certificate.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.Cyclic

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory
open LambdaSSA.Region (packedExitType)
open LetCase.Structural.Finite.Stop.PureAtom (PureInhabited)
open LetIter.Semantics.Categorical.Syntactic (RepairedLocallySmallValidity)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] (pe : ε)

theorem loopT_cert :
    LetIter.LocallyNameless.Equiv pe (Ctx.nil : Ctx Empty (Ty α)) .nil (graphTm (loopT Φ) (rowTypes α))
      (Morphism.CaseIter.embed (residualTm (Φ := Φ))) (packedExitType (List.ofFn (exitTypes α))) :=
  Cert.cert pe

theorem loopT_valid (hpi : PureInhabited (α := α) (Φ := Φ) pe) :
    RepairedLocallySmallValidity pe (loopWitness (α := α) (Φ := Φ)).graphD
      (Positional.Iter.embedD (residualD (α := α) (Φ := Φ))) :=
  loopT_valid_proof pe hpi

theorem loopT_regionDenotes (hpi : PureInhabited (α := α) (Φ := Φ) pe) :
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
      (∀ f : Φ, IsPure pe f → ∃ p : M.obj (instrSrc f) ⟶ M.obj (instrTrg f),
        LetIter.Semantics.Categorical.InstructionModel.denote (J := J) (M := M) f = J.map p) →
      LambdaSSA.Semantics.Categorical.RegionDenotes J M (loopWitness (α := α) (Φ := Φ)).hasType.erase
        (J.map (contextMap M (.nil : BoundCtx (Ty α) 0)) ≫
          LetIter.Semantics.Categorical.denote J M (Positional.Iter.embedD (residualD (α := α) (Φ := Φ))) ≫
          J.map (LambdaSSA.Semantics.Categorical.unpackLabel M (List.ofFn (exitTypes α)))) :=
  loopT_regionDenotes_proof pe hpi

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.Cyclic
