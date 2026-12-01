module

public import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedRegionGeneration
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.Values.Presentation.ObjectLift.Denotation.Thms

/-! # Region completeness of the binary-let-return closure at small free codes -/

public section

namespace Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedRegionSmallCodes

open Silmaril Silmaril.Isotope.LambdaSSA Silmaril.Isotope.LambdaSSA.Region
open CategoryTheory
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn (presentation Eqv pack)
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.Values.Presented (DistributorReturns)

universe w

variable {κ : Type} {Ψ : Type} [HasTy Ψ (Ty κ)] {ε : Type w} [HasEff Ψ ε] (pe : ε)
  {Γ : VCtx (Ty κ)} {L : LCtx (Ty κ)} {r s : Region Ψ}

/-- The binary-let-return presentation has the instruction-free distributor return. -/
theorem distributorFact : Fact (DistributorReturns (presentation (τ := Ty κ) (Φ := Ψ) pe)) :=
  ⟨PairTermClosure.distributorReturns pe⟩

set_option backward.isDefEq.respectTransparency false in
/-- At small free codes, `Valid` is instantiated in the object lift of the
chosen model and transported back exactly; generation then reads back. -/
theorem eqv_iff_valid (hr : HasType Γ r L) (hs : HasType Γ s L) :
    Eqv pe Γ r s L ↔ Paper.WithAdministrativeReturns.WithGuardedTablePacking.Valid hr hs := by
  refine ⟨fun h => PairTermClosure.valid_of_eqv pe h hr hs, fun h => (PairTermClosure.pack_eq_iff pe hr hs).mp ?_⟩
  have := distributorFact (κ := κ) (Ψ := Ψ) pe
  have e := Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.Values.Presented.ObjectLift.denote_eq_of_valid_original (presentation pe)
    (PairTermClosure.coherent pe) hr hs h
  rw [PairTermClosure.readback_of_generated pe hr (PackedRegionGeneration.generated_pack pe hr),
    PairTermClosure.readback_of_generated pe hs (PackedRegionGeneration.generated_pack pe hs)]
  exact congrArg (fun f => _ ≫ f ≫ _) e

end Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedRegionSmallCodes
