module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.Example.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.Region.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.Model.Readback.LetComposition.Case.Thms
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedCaseExample

/-! # Case dispatch on a computed effectful sum

The `pick` call is retained exactly once. The capture record `unit × Y` is
distributed over its `unit + unit` result. The effectful left arm and the
older-capture right arm are copaired at their extended records and leave
through distinct ordered exits. The case is derived equal to its bound form
from the two equal factorizations. Both forms are generated, and over free
codes the extension agrees with `Valid` on them.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.Example

open CategoryTheory
open Paper.Extension.Singleton (ofRegion)
open Paper.Extension.Singleton.ValueCoproducts (exactCopair)
open Paper.Extension.Singleton.Generation (Generated)
open CfgEta.TypeCategory.Retained (distributorRegion_typed)

universe u

variable {τ : Type u} [TypeFormers τ] (pe : Bool) (Y : τ)

local notation "U" => (Silmaril.unit : τ)
local notation "Exits" => [Y, Silmaril.product U U]

theorem pickCall : CaptureSumTerm [U, Y] (.op Dispatch.pick (.var 0) : Tm Dispatch) (Silmaril.coprod U U) :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedCaseExample.pickCall Y

theorem emitArm_region : CaseRegion [U, U, Y] emitArm Exits := Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedCaseExample.emitArm_region Y
theorem captureArm_region : CaseRegion [U, U, Y] captureArm Exits := Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedCaseExample.captureArm_region Y
theorem dispatch_region : CaseRegion [U, Y] dispatch Exits := Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedCaseExample.dispatch_region Y
theorem boundDispatch_region : CaseRegion [U, Y] boundDispatch Exits := Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedCaseExample.boundDispatch_region Y

/-- The bound form is the generic `boundCase` of the two arms. -/
theorem boundDispatch_eq :
    (boundDispatch : Region Dispatch) = .let₁ (.op .pick (.var 0)) (Paper.RetainedCase.boundCase emitArm captureArm) :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedCaseExample.boundDispatch_eq

/-- Exactly one retained `pick`, the forward distributor of the capture
record, then the copair of the packed arms. -/
theorem pack_dispatch :
    pack pe (dispatch_region Y).typed =
      ofRegion (Eqv pe) (LetComposition.retainRegion_typed (pickCall Y).typed) ≫
        ofRegion (Eqv pe) (distributorRegion_typed (Φ := Dispatch) (packedInputType [U, Y]) U U) ≫
          exactCopair (Eqv pe) (pack pe (emitArm_region Y).typed) (pack pe (captureArm_region Y).typed) :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedCaseExample.pack_dispatch pe Y

theorem pack_boundDispatch :
    pack pe (boundDispatch_region Y).typed =
      ofRegion (Eqv pe) (LetComposition.retainRegion_typed (pickCall Y).typed) ≫
        ofRegion (Eqv pe) (distributorRegion_typed (Φ := Dispatch) (packedInputType [U, Y]) U U) ≫
          exactCopair (Eqv pe) (pack pe (emitArm_region Y).typed) (pack pe (captureArm_region Y).typed) :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedCaseExample.pack_boundDispatch pe Y

theorem dispatch_eqv : Eqv pe [U, Y] dispatch boundDispatch Exits := Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedCaseExample.dispatch_eqv pe Y

/-- The conversion holds in every coherent model. -/
theorem dispatch_valid : Valid (dispatch_region Y).typed (boundDispatch_region Y).typed :=
  valid_of_eqv true (dispatch_eqv true Y) _ _

theorem dispatch_generated : Generated (Eqv (τ := τ) pe) (pack pe (dispatch_region Y).typed) :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedCaseExample.dispatch_generated pe Y

theorem boundDispatch_generated : Generated (Eqv (τ := τ) pe) (pack pe (boundDispatch_region Y).typed) :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedCaseExample.boundDispatch_generated pe Y

theorem dispatch_eqv_iff_valid {κ : Type 1} (pe : Bool) (Y : Ty κ) :
    Eqv pe [Silmaril.unit, Y] dispatch boundDispatch [Y, Silmaril.product Silmaril.unit Silmaril.unit] ↔
      Valid (dispatch_region Y).typed (boundDispatch_region Y).typed :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedCaseExample.dispatch_eqv_iff_valid pe Y

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.Example
