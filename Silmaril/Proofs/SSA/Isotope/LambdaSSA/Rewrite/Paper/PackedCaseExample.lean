module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.Example.Defs
public import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedCaseGeneration

/-! # Effectful case dispatch fixture -/

public section

namespace Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedCaseExample

open Silmaril Silmaril.Isotope.LambdaSSA Silmaril.Isotope.LambdaSSA.Region
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing (CaptureSumTerm)
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind (CaseRegion presentation)
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.Example
open Paper.Extension.Singleton (ofRegion packedBoundArrow)
open Paper.Extension.Singleton.ValueCoproducts (exactCopair)
open Paper.Extension.Singleton.Generation (Generated)
open Paper.RetainedCase (boundCase boundCase_hasType)
open CfgEta.TypeCategory.Retained (distributorRegion_typed)
open PackedLetComposition
open CategoryTheory

universe u

variable {τ : Type u} [TypeFormers τ] (pe : Bool) (Y : τ)

set_option hygiene false in
local notation "S" => Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.Eqv (τ := τ) (Φ := Dispatch) pe
set_option hygiene false in
local notation "P" => presentation (τ := τ) (Φ := Dispatch) pe

local notation "U" => (Silmaril.unit : τ)
local notation "Exits" => [Y, Silmaril.product U U]

theorem pickCall : CaptureSumTerm [U, Y] (.op Dispatch.pick (.var 0) : Tm Dispatch) (Silmaril.coprod U U) :=
  .call Dispatch.pick (i := 0) rfl

theorem emitArm_region : CaseRegion [U, U, Y] emitArm Exits :=
  .br (rfl : At Exits 1 _) (.pair (.var (i := 0) rfl) (.call Dispatch.emit (i := 0) rfl))

theorem captureArm_region : CaseRegion [U, U, Y] captureArm Exits :=
  .br (rfl : At Exits 0 Y) (.var (i := 2) rfl)

theorem dispatch_region : CaseRegion [U, Y] dispatch Exits :=
  .case (pickCall Y) (emitArm_region Y) (captureArm_region Y)

theorem boundDispatch_region : CaseRegion [U, Y] boundDispatch Exits :=
  .let₁ (pickCall Y) (.case (.var (i := 0) rfl)
    (.br (rfl : At Exits 1 _) (.pair (.var (i := 0) rfl) (.call Dispatch.emit (i := 0) rfl)))
    (.br (rfl : At Exits 0 Y) (.var (i := 3) rfl)))

theorem boundDispatch_eq : (boundDispatch : Region Dispatch) = .let₁ (.op .pick (.var 0)) (boundCase emitArm captureArm) :=
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The pick call is retained exactly once; the capture record `unit × Y` is
distributed over its sum result; the two packed arms are copaired at their
extended records. -/
theorem pack_dispatch :
    packedBoundArrow S (dispatch_region Y).typed =
      ofRegion S (retainRegion_typed (pickCall Y).typed) ≫
        ofRegion S (distributorRegion_typed (Φ := Dispatch) (packedInputType [U, Y]) U U) ≫
          exactCopair S (packedBoundArrow S (emitArm_region Y).typed) (packedBoundArrow S (captureArm_region Y).typed) :=
  PackedCaseComposition.pack_case P (PairCaseClosure.of_caseBind pe) (pickCall Y).typed
    (emitArm_region Y).typed (captureArm_region Y).typed

set_option backward.isDefEq.respectTransparency false in
theorem pack_boundDispatch :
    packedBoundArrow S (boundDispatch_region Y).typed =
      ofRegion S (retainRegion_typed (pickCall Y).typed) ≫
        ofRegion S (distributorRegion_typed (Φ := Dispatch) (packedInputType [U, Y]) U U) ≫
          exactCopair S (packedBoundArrow S (emitArm_region Y).typed) (packedBoundArrow S (captureArm_region Y).typed) := by
  change packedBoundArrow S (HasType.let₁ (pickCall Y).typed
    (boundCase_hasType (emitArm_region Y).typed (captureArm_region Y).typed)) = _
  rw [pack_let P (pickCall Y).typed (boundCase_hasType (emitArm_region Y).typed (captureArm_region Y).typed),
    PackedCaseComposition.pack_caseHead P (emitArm_region Y).typed (captureArm_region Y).typed]

/-- The case on the computed sum is the bound form, derived from the two
equal packed factorizations. -/
theorem dispatch_eqv : S [U, Y] dispatch boundDispatch Exits :=
  (pack_eq_iff P (dispatch_region Y).typed (boundDispatch_region Y).typed).1
    ((pack_dispatch pe Y).trans (pack_boundDispatch pe Y).symm)

theorem dispatch_generated : Generated S (packedBoundArrow S (dispatch_region Y).typed) :=
  PackedCaseGeneration.generated_pack pe (dispatch_region Y)

theorem boundDispatch_generated : Generated S (packedBoundArrow S (boundDispatch_region Y).typed) :=
  PackedCaseGeneration.generated_pack pe (boundDispatch_region Y)

theorem dispatch_eqv_iff_valid {κ : Type 1} (pe : Bool) (Y : Ty κ) :
    Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.Eqv pe [Silmaril.unit, Y] dispatch boundDispatch [Y, Silmaril.product Silmaril.unit Silmaril.unit] ↔
      Paper.WithAdministrativeReturns.WithGuardedTablePacking.Valid (dispatch_region Y).typed (boundDispatch_region Y).typed :=
  PairCaseClosure.eqv_iff_valid_of_generated pe _ _ (dispatch_generated pe Y) (boundDispatch_generated pe Y)

end Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedCaseExample
