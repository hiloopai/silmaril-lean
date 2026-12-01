module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.Model.Readback.Witness.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Categorical.Coherence.Cardinal.Defs
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WitnessReadbackCardinal

/-! # The cardinal swap is coherent in every chosen model

`Categorical.Cardinal` shows that the two typings of `swapTerm` at input
`[4]` and result `4`, through `4 = 2 × 2` and `4 = 1 × 4`, denote different
arrows in the standard finite-set model. That model is excluded from `Valid`.

In the chosen model of every presentation with the distributor fact, every
exact witness of `swapTerm`, through any decomposition of `4`, is the second
projection followed by the class of the literal braid region
`let₂ (var 0) (br 0 (pair (var 0) (var 1)))`. The chosen product comparisons
are identities, and the chosen swap of the factors is that class at every
decomposition. Any two witnesses are therefore equal. This covers the final
`WithBinaryLetReturn` closure, whose distributor fact is
`binaryLetReturn_distributorReturns`.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WitnessReadback.Cardinal

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory
open Semantics.Categorical
open Semantics.Categorical.Cardinal (Card code swapTerm swapTerm_typed_two_two)

attribute [local instance] Values.Presented.valueCartesian Values.Presented.valueHasFiniteCoproducts
  Values.Presented.valueBraided

/-- The destructure closure derives the distributor return in the final
binary-let-return closure, at every type algebra. -/
theorem binaryLetReturn_distributorReturns {τ : Type*} [TypeFormers τ] {Φ : Type*} [HasTy Φ τ]
    {ε : Type*} [HasEff Φ ε] (pe : ε) :
    Values.Presented.DistributorReturns
      (WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.presentation
        (τ := τ) (Φ := Φ) pe) :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WitnessReadbackCardinal.binaryLetReturn_distributorReturns pe

variable {ε : Type} [HasEff Empty ε] {pe : ε}
  (p : WithInstructionFreeUniformity.Presentation (τ := Card) (Φ := Empty) pe)
  (d : Values.Presented.DistributorReturns p)

local instance : Fact (Paper.Extension.Singleton.StructuralValues.IncludesUnitEta p.Eqv) := ⟨p.includesUnitEta⟩
attribute [local instance] Paper.Extension.Singleton.StructuralValues.computationPremonoidal
  Paper.Extension.Singleton.StructuralValues.computationSymmetric
  Paper.Extension.Singleton.StructuralValues.computationDistributive
  Paper.Extension.Singleton.guardedIteration Paper.Extension.Singleton.guardedElgot

/-- Every chosen-model witness of the swap is the braid class after the
second projection of the input record. -/
theorem swap_witness_eq {f} :
    letI := Values.Presented.valueDistributive p d
    letI := Values.Presented.strongElgotOfDistributorReturns p d
    letI := Values.Presented.instructions p
    Denotes (Values.Presented.inclusion p) (Values.Presented.typeModel p) swapTerm_typed_two_two f →
      f = (Values.Presented.inclusion p).map (CartesianMonoidalCategory.snd _ _) ≫
        (Paper.Extension.Singleton.projection p.Eqv).map
          (Paper.TypeCategory.ofRegion (Paper.TypeCategory.braidBranches (Φ := Empty) (code 2) (code 2))) :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WitnessReadbackCardinal.swap_witness_eq p d

/-- Any two chosen-model witnesses of the swap are equal. -/
theorem swap_witnesses_eq {f g} :
    letI := Values.Presented.valueDistributive p d
    letI := Values.Presented.strongElgotOfDistributorReturns p d
    letI := Values.Presented.instructions p
    Denotes (Values.Presented.inclusion p) (Values.Presented.typeModel p) swapTerm_typed_two_two f →
      Denotes (Values.Presented.inclusion p) (Values.Presented.typeModel p) swapTerm_typed_two_two g → f = g :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WitnessReadbackCardinal.swap_witnesses_eq p d

set_option hygiene false in
local notation "P" => WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.presentation
  (τ := Card) (Φ := Empty) pe

/-- The swap is coherent in the chosen model of the final binary-let-return closure. -/
theorem binaryLetReturn_swap_witnesses_eq {f g} :
    letI := Values.Presented.valueDistributive (P) (binaryLetReturn_distributorReturns pe)
    letI := Values.Presented.strongElgotOfDistributorReturns (P) (binaryLetReturn_distributorReturns pe)
    letI := Values.Presented.instructions (P)
    Denotes (Values.Presented.inclusion (P)) (Values.Presented.typeModel (P)) swapTerm_typed_two_two f →
      Denotes (Values.Presented.inclusion (P)) (Values.Presented.typeModel (P)) swapTerm_typed_two_two g →
        f = g :=
  swap_witnesses_eq (P) (binaryLetReturn_distributorReturns pe)

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WitnessReadback.Cardinal
