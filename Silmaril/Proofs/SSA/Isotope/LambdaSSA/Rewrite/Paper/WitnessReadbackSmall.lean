module

public import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WitnessReadbackCfg
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.Values.Presentation.ObjectLift.Denotation.Thms

/-! # Reflection of the binary-let-return closure at small universes -/

public section

namespace Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WitnessReadbackSmall

open Silmaril Silmaril.Isotope.LambdaSSA Silmaril.Isotope.LambdaSSA.Region
open CategoryTheory
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn (presentation Eqv)
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.Values.Presented (DistributorReturns)
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WitnessReadback (RegionReadback)
open Silmaril.Isotope.LambdaSSA.Semantics.Categorical

universe w

variable {T Ψ : Type} [TypeFormers T] [HasTy Ψ T] {ε : Type w} [HasEff Ψ ε] (pe : ε)
  {Γ : VCtx T} {L : LCtx T} {r s : Region Ψ}

open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.Values.Presented (valueCartesian valueHasFiniteCoproducts valueBraided valueDistributive
  strongElgotOfDistributorReturns instructions)
open Paper.Extension.Singleton.StructuralValues (computationPremonoidal computationSymmetric computationDistributive)
open Paper.Extension.Singleton (guardedIteration guardedElgot)

attribute [local instance] valueCartesian valueHasFiniteCoproducts valueBraided
local instance : Fact (Paper.Extension.Singleton.StructuralValues.IncludesUnitEta (presentation (τ := T) (Φ := Ψ) pe).Eqv) :=
  ⟨Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.Presentation.includesUnitEta _⟩
attribute [local instance] computationPremonoidal computationSymmetric computationDistributive guardedIteration guardedElgot

set_option backward.isDefEq.respectTransparency false in
/-- At small universes and arbitrary type formers, `Valid` is instantiated in
the object lift of the chosen model and transported back exactly; per-witness
readback then concludes. -/
theorem eqv_iff_valid_small (hr : HasType Γ r L) (hs : HasType Γ s L) :
    Eqv pe Γ r s L ↔ Paper.WithAdministrativeReturns.WithGuardedTablePacking.Valid hr hs := by
  refine ⟨fun h => PairTermClosure.valid_of_eqv pe h hr hs, fun h => (PairTermClosure.pack_eq_iff pe hr hs).mp ?_⟩
  have : Fact (DistributorReturns (presentation (τ := T) (Φ := Ψ) pe)) := ⟨PairTermClosure.distributorReturns pe⟩
  have e := Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.Values.Presented.ObjectLift.denote_eq_of_valid_original
    (presentation pe) (WitnessReadbackCfg.binaryLetReturn_regionTypingCoherent pe) hr hs h
  let := valueDistributive (presentation pe) (PairTermClosure.distributorReturns (τ := T) (Φ := Ψ) pe)
  let := strongElgotOfDistributorReturns (presentation pe) (PairTermClosure.distributorReturns (τ := T) (Φ := Ψ) pe)
  let := instructions (presentation (τ := T) (Φ := Ψ) pe)
  have rr := WitnessReadbackCfg.binaryLetReturn_regionReadback pe (denoteRegion_spec _ _ hr)
  have rs := WitnessReadbackCfg.binaryLetReturn_regionReadback pe (denoteRegion_spec _ _ hs)
  unfold RegionReadback at rr rs
  change Paper.Extension.Singleton.packedBoundArrow _ hr = Paper.Extension.Singleton.packedBoundArrow _ hs
  rw [rr, rs]
  exact congrArg (fun f => _ ≫ f ≫ _) e

end Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WitnessReadbackSmall
