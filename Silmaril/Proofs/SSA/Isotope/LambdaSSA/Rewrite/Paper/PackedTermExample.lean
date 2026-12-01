module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.Example.Defs
public import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedTermGeneration

/-! # Returned effectful case and binary-let term fixtures -/

public section

namespace Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedTermExample

open Silmaril Silmaril.Isotope.LambdaSSA Silmaril.Isotope.LambdaSSA.Region
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.Example (Dispatch)
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn (CfgFree presentation)
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.Example
open Paper.Extension.Singleton (packedBoundArrow)
open Paper.Extension.Singleton.Generation (Generated)

universe u

variable {τ : Type u} [TypeFormers τ] (pe : Bool) (Y : τ)

set_option hygiene false in
local notation "S" => Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.Eqv (τ := τ) (Φ := Dispatch) pe
set_option hygiene false in
local notation "P" => presentation (τ := τ) (Φ := Dispatch) pe

local notation "U" => (Silmaril.unit : τ)

theorem choose_typed : Tm.HasType [U, Y] choose (Silmaril.product U Y) :=
  .case (.op (f := Dispatch.pick) (.var (i := 0) rfl))
    (.pair (.op (f := Dispatch.emit) (.var (i := 0) rfl)) (.var (i := 2) rfl))
    (.pair (.var (i := 0) rfl) (.var (i := 2) rfl))

theorem chooseRegion_typed : HasType [U, Y] chooseRegion [Silmaril.product U Y] :=
  .case (.op (f := Dispatch.pick) (.var (i := 0) rfl))
    (.let₁ (.pair (.op (f := Dispatch.emit) (.var (i := 0) rfl)) (.var (i := 2) rfl)) (.br rfl (.var (i := 0) rfl)))
    (.let₁ (.pair (.var (i := 0) rfl) (.var (i := 2) rfl)) (.br rfl (.var (i := 0) rfl)))

theorem chooseRegion_cfgFree : CfgFree (chooseRegion : Region Dispatch) :=
  .case _ (.let₁ _ (.br _ _)) (.let₁ _ (.br _ _))

/-- The returned case is its return distributed over the arms; the pick call
is evaluated once. -/
theorem choose_eqv : S [U, Y] (.br 0 choose) chooseRegion [Silmaril.product U Y] :=
  PackedTermGeneration.returned P (choose_typed Y) (chooseRegion_typed Y)
    (PackedTermGeneration.of_administrative P (Paper.WithAdministrativeReturns.let₁_case pe
      (.op (f := Dispatch.pick) (.var (i := 0) rfl))
      (.pair (.op (f := Dispatch.emit) (.var (i := 0) rfl)) (.var (i := 2) rfl))
      (.pair (.var (i := 0) rfl) (.var (i := 2) rfl)) (.br rfl (.var (i := 0) rfl))))

theorem choose_generated :
    Generated S (packedBoundArrow S (HasType.br (L := [Silmaril.product U Y]) (ℓ := 0) rfl (choose_typed Y))) :=
  PackedTermGeneration.generated_pack pe (choose_typed Y)

theorem chooseRegion_generated : Generated S (packedBoundArrow S (chooseRegion_typed Y)) :=
  PackedTermGeneration.generated_pack_cfgFree pe (chooseRegion_typed Y) chooseRegion_cfgFree

theorem emitPair_typed : Tm.HasType [U, Y] emitPair (Silmaril.product U U) :=
  .pair (.op (f := Dispatch.emit) (.var (i := 0) rfl))
    (.op (f := Dispatch.emit) (.op (f := Dispatch.emit) (.var (i := 0) rfl)))

theorem swapCalls_typed : Tm.HasType [U, Y] swapCalls (Silmaril.product U U) :=
  .let₂ (emitPair_typed Y) (.pair (.var (i := 0) rfl) (.var (i := 1) rfl))

theorem swapRegion_typed : HasType [U, Y] swapRegion [Silmaril.product U U] :=
  .let₂ (emitPair_typed Y) (.let₁ (.pair (.var (i := 0) rfl) (.var (i := 1) rfl)) (.br rfl (.var (i := 0) rfl)))

theorem swapRegion_cfgFree : CfgFree (swapRegion : Region Dispatch) :=
  .let₂ _ (.let₁ _ (.br _ _))

/-- The returned binary let destructures the pair of calls once, in the
region, and returns the swapped fields. -/
theorem swapCalls_eqv : S [U, Y] (.br 0 swapCalls) swapRegion [Silmaril.product U U] :=
  PackedTermGeneration.returned P (swapCalls_typed Y) (swapRegion_typed Y)
    (PairTermClosure.of_let₂Return pe (.fuse rfl (emitPair_typed Y) (.pair (.var (i := 0) rfl) (.var (i := 1) rfl))))

theorem swapCalls_generated :
    Generated S (packedBoundArrow S (HasType.br (L := [Silmaril.product U U]) (ℓ := 0) rfl (swapCalls_typed Y))) :=
  PackedTermGeneration.generated_pack pe (swapCalls_typed Y)

theorem swapRegion_generated : Generated S (packedBoundArrow S (swapRegion_typed Y)) :=
  PackedTermGeneration.generated_pack_cfgFree pe (swapRegion_typed Y) swapRegion_cfgFree

section ExactValidity

variable {κ : Type 1} (pe : Bool) (Y : Ty κ)

theorem choose_eqv_iff_valid :
    Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.Eqv pe [Silmaril.unit, Y] (.br 0 choose) chooseRegion [Silmaril.product Silmaril.unit Y] ↔
      Paper.WithAdministrativeReturns.WithGuardedTablePacking.Valid
        (HasType.br (L := [Silmaril.product Silmaril.unit Y]) (ℓ := 0) rfl (choose_typed Y)) (chooseRegion_typed Y) :=
  PairTermClosure.eqv_iff_valid_of_generated pe _ _ (choose_generated pe Y) (chooseRegion_generated pe Y)

theorem swapCalls_eqv_iff_valid :
    Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.Eqv pe [Silmaril.unit, Y] (.br 0 swapCalls) swapRegion [Silmaril.product Silmaril.unit Silmaril.unit] ↔
      Paper.WithAdministrativeReturns.WithGuardedTablePacking.Valid
        (HasType.br (L := [Silmaril.product Silmaril.unit Silmaril.unit]) (ℓ := 0) rfl (swapCalls_typed Y))
        (swapRegion_typed Y) :=
  PairTermClosure.eqv_iff_valid_of_generated pe _ _ (swapCalls_generated pe Y) (swapRegion_generated pe Y)

end ExactValidity

end Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedTermExample
