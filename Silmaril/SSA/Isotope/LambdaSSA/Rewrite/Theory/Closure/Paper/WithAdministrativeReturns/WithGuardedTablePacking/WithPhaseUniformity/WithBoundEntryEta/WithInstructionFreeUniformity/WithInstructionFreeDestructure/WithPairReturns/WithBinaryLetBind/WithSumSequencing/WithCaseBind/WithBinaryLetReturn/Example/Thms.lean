module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.Example.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.Term.Thms
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedTermExample

/-! # Returned effectful case and binary-let terms

The returned term-level case is derived equal to its return distributed over
the arms, with the `pick` call evaluated once. The returned term-level binary
let is derived equal to its region destructuring, with the pair of `emit`
calls, including one on a computed operand, evaluated once. All four forms are
generated, so the extension agrees with `Valid` on both equations.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.Example

open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.Example (Dispatch)
open Paper.Extension.Singleton.Generation (Generated)

universe u

variable {τ : Type u} [TypeFormers τ] (pe : Bool) (Y : τ)

local notation "U" => (Silmaril.unit : τ)

theorem choose_typed : Tm.HasType [U, Y] choose (Silmaril.product U Y) := Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedTermExample.choose_typed Y
theorem chooseRegion_typed : HasType [U, Y] chooseRegion [Silmaril.product U Y] := Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedTermExample.chooseRegion_typed Y
theorem chooseRegion_cfgFree : CfgFree (chooseRegion : Region Dispatch) := Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedTermExample.chooseRegion_cfgFree

theorem choose_eqv : Eqv pe [U, Y] (.br 0 choose) chooseRegion [Silmaril.product U Y] := Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedTermExample.choose_eqv pe Y

theorem choose_valid :
    Valid (HasType.br (L := [Silmaril.product U Y]) (ℓ := 0) rfl (choose_typed Y)) (chooseRegion_typed Y) :=
  valid_of_eqv true (choose_eqv true Y) _ _

theorem choose_generated :
    Generated (Eqv (τ := τ) pe) (pack pe (HasType.br (L := [Silmaril.product U Y]) (ℓ := 0) rfl (choose_typed Y))) :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedTermExample.choose_generated pe Y

theorem chooseRegion_generated : Generated (Eqv (τ := τ) pe) (pack pe (chooseRegion_typed Y)) :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedTermExample.chooseRegion_generated pe Y

theorem emitPair_typed : Tm.HasType [U, Y] emitPair (Silmaril.product U U) := Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedTermExample.emitPair_typed Y
theorem swapCalls_typed : Tm.HasType [U, Y] swapCalls (Silmaril.product U U) := Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedTermExample.swapCalls_typed Y
theorem swapRegion_typed : HasType [U, Y] swapRegion [Silmaril.product U U] := Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedTermExample.swapRegion_typed Y
theorem swapRegion_cfgFree : CfgFree (swapRegion : Region Dispatch) := Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedTermExample.swapRegion_cfgFree

theorem swapCalls_eqv : Eqv pe [U, Y] (.br 0 swapCalls) swapRegion [Silmaril.product U U] := Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedTermExample.swapCalls_eqv pe Y

theorem swapCalls_valid :
    Valid (HasType.br (L := [Silmaril.product U U]) (ℓ := 0) rfl (swapCalls_typed Y)) (swapRegion_typed Y) :=
  valid_of_eqv true (swapCalls_eqv true Y) _ _

theorem swapCalls_generated :
    Generated (Eqv (τ := τ) pe) (pack pe (HasType.br (L := [Silmaril.product U U]) (ℓ := 0) rfl (swapCalls_typed Y))) :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedTermExample.swapCalls_generated pe Y

theorem swapRegion_generated : Generated (Eqv (τ := τ) pe) (pack pe (swapRegion_typed Y)) :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedTermExample.swapRegion_generated pe Y

theorem choose_eqv_iff_valid {κ : Type 1} (pe : Bool) (Y : Ty κ) :
    Eqv pe [Silmaril.unit, Y] (.br 0 choose) chooseRegion [Silmaril.product Silmaril.unit Y] ↔
      Valid (HasType.br (L := [Silmaril.product Silmaril.unit Y]) (ℓ := 0) rfl (choose_typed Y)) (chooseRegion_typed Y) :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedTermExample.choose_eqv_iff_valid pe Y

theorem swapCalls_eqv_iff_valid {κ : Type 1} (pe : Bool) (Y : Ty κ) :
    Eqv pe [Silmaril.unit, Y] (.br 0 swapCalls) swapRegion [Silmaril.product Silmaril.unit Silmaril.unit] ↔
      Valid (HasType.br (L := [Silmaril.product Silmaril.unit Silmaril.unit]) (ℓ := 0) rfl (swapCalls_typed Y))
        (swapRegion_typed Y) :=
  Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedTermExample.swapCalls_eqv_iff_valid pe Y

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.WithCaseBind.WithBinaryLetReturn.Example
