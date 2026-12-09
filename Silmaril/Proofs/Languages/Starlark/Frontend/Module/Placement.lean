module

public import Silmaril.Languages.Starlark.Frontend.Module.Defs
import all Silmaril.Languages.Starlark.Frontend.Module.Defs

public section

namespace Silmaril.Proofs.Languages.Starlark.Frontend.Module

open Silmaril.Languages.Starlark
open Silmaril.Languages.Starlark.Frontend
open Silmaril.Languages.Starlark.Frontend.Module

theorem lowerPlacement_of_lowerOperand (operand : CallOperand) (value : LoweredOperand)
    (ran : lowerOperand operand = .ok value) :
    lowerPlacement operand = .ok (.inl value.expression, value.applications) := by
  cases operand with
  | group span body =>
    rw [lowerPlacement_group]
    exact lowerPlacement_of_lowerOperand body value (by simpa only [lowerOperand.eq_6] using ran)
  | lambda => simp [lowerOperand] at ran
  | _ => simp [lowerPlacement, lowerPlacementWith, ran, pure, Except.pure]
termination_by sizeOf operand

theorem lowerIndexedAssignment_ordinary {Assignment : Type}
    (plain : Functions.Lowering.Resolve.SourceExpr → Functions.Lowering.Resolve.SourceExpr →
      Functions.Lowering.Resolve.SourceExpr → Assignment)
    (placed : Modules.Resolve.CompExpr → Modules.Resolve.CompExpr → Modules.Resolve.CompExpr → Assignment)
    (receiver subscript value : CallOperand) (target key rhs : LoweredOperand)
    (rhsLowered : lowerOperand value = .ok rhs) (targetLowered : lowerOperand receiver = .ok target)
    (keyLowered : lowerOperand subscript = .ok key) :
    lowerIndexedAssignment plain placed receiver subscript value =
      .ok (plain target.expression key.expression rhs.expression,
        target.applications ++ key.applications ++ rhs.applications) := by
  simp [lowerIndexedAssignment, finishIndexedAssignment, lowerPlacement_of_lowerOperand _ _ rhsLowered,
    lowerPlacement_of_lowerOperand _ _ targetLowered, lowerPlacement_of_lowerOperand _ _ keyLowered,
    bind, Except.bind, pure, Except.pure]

theorem lowerIndexedAugmentation_ordinary {Assignment : Type}
    (plain : Functions.Lowering.Resolve.SourceExpr → Functions.Lowering.Resolve.SourceExpr →
      Functions.Lowering.Resolve.SourceExpr → Assignment)
    (placed : Modules.Resolve.CompExpr → Modules.Resolve.CompExpr → Modules.Resolve.CompExpr → Assignment)
    (receiver subscript value : CallOperand) (target key rhs : LoweredOperand)
    (targetLowered : lowerOperand receiver = .ok target) (keyLowered : lowerOperand subscript = .ok key)
    (rhsLowered : lowerOperand value = .ok rhs) :
    lowerIndexedAugmentation plain placed receiver subscript value =
      .ok (plain target.expression key.expression rhs.expression,
        target.applications ++ key.applications ++ rhs.applications) := by
  simp [lowerIndexedAugmentation, finishIndexedAssignment, lowerPlacement_of_lowerOperand _ _ targetLowered,
    lowerPlacement_of_lowerOperand _ _ keyLowered, lowerPlacement_of_lowerOperand _ _ rhsLowered,
    bind, Except.bind, pure, Except.pure]

end Silmaril.Proofs.Languages.Starlark.Frontend.Module
