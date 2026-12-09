module

public import Silmaril.Languages.Starlark.Functions.FloorDivisionZero.Defs
public import Silmaril.Languages.Starlark.Functions.Lowering.Denotation.Thms
public import Silmaril.Languages.Starlark.Functions.Lowering.Thms
public import Silmaril.Languages.Starlark.Lists.Thms
import Silmaril.Numeric.Ieee754.SignedRationalRounding
import all Silmaril.Languages.Starlark.Binary64.Arithmetic.Defs

public section

namespace Silmaril.Proofs.Languages.Starlark.Functions.FloorDivisionZero

open Silmaril.Languages.Starlark
open Silmaril.Languages.Starlark.Functions
open Silmaril.Languages.Starlark.Functions.FloorDivisionZero (Operands)
open Silmaril.Languages.Starlark.Functions.Lowering
open Lists (State Outcome ScalarOp)

theorem rejects {left right : Value} (numeric : Operands left right) :
    applyBinary .floorDiv left right = .error (.zeroDivisor .floorDiv) := by
  cases numeric with
  | integers => rfl
  | floats left right zero =>
    change checkedFloatDivisor .floorDiv Binary64.floorDiv left right = _
    simp [checkedFloatDivisor, zero]
  | intFloat left right coerced coerces zero =>
    simp only [applyBinary, applyFloatOperation, floatOperation, coerces]
    change checkedFloatDivisor .floorDiv Binary64.floorDiv coerced right = _
    simp [checkedFloatDivisor, zero]
  | floatInt left =>
    have finite : Binary64.intToFinite? 0 = some 0 := by
      unfold Binary64.intToFinite?
      let z := Silmaril.Numeric.Ieee754.RationalRounding.roundPositive 0
      change (if z = 0x7ff0000000000000 then none
        else some (Silmaril.Numeric.Ieee754.Binary64Signs.withSign false z)) = _
      exact (congrArg (fun bits : UInt64 => if bits = 0x7ff0000000000000 then none
        else some (Silmaril.Numeric.Ieee754.Binary64Signs.withSign false bits))
        Silmaril.Numeric.Ieee754.RationalRounding.roundPositive_zero).trans (by decide)
    have coerces : coerceFloat 0 = .ok 0 := by simp [coerceFloat, finite]
    simp only [applyBinary, applyFloatOperation, floatOperation, coerces]
    change checkedFloatDivisor .floorDiv Binary64.floorDiv left 0 = _
    have zero : Binary64.truth 0 = false := by decide
    simp [checkedFloatDivisor, zero]

theorem applyExact {left right : Value} (numeric : Operands left right) (reached : State) :
    ScalarOp.apply (.binary .floorDiv) [.scalar left, .scalar right] reached =
      .error (.scalarOperation (.zeroDivisor .floorDiv)) reached := by
  simp only [ScalarOp.apply, ScalarOp.evalBinary, rejects numeric]
  rfl

theorem executes {program : Program} {available : List DeclarationId}
    {left right : Value} (numeric : Operands left right)
    {lhs rhs : Expr} {initial reached : State}
    (operands : ([lhs, rhs].mapM (denoteExpr program available)) initial =
      .ok [.scalar left, .scalar right] reached) (out : Outcome Lists.Value) :
    ExecExpr program available initial (.scalarOp (.binary .floorDiv) [lhs, rhs]) out ↔
      .error (.scalarOperation (.zeroDivisor .floorDiv)) reached = out := by
  rw [execExpr_scalarOp_iff_denoteExpr, operands, Outcome.resume, applyExact numeric]

theorem staged {program : Program} {available : List DeclarationId} {initial reached : State}
    {lhs rhs : Expr} {left right : Value} (numeric : Operands left right)
    (operands : EvaluatesMany program available initial [lhs, rhs] (.ok [.scalar left, .scalar right] reached))
    (free : ScratchFree initial) (destination : Binding) (visible : ¬ Scratch 0 destination) (start : Nat) :
    ∃ targetState, denoteBody program available
        (lower (.scalarOp (.binary .floorDiv) [lhs, rhs]) destination start).code initial =
          .error (.scalarOperation (.zeroDivisor .floorDiv)) targetState ∧ StateMatch 0 reached targetState := by
  have ran := (ScalarOp.runs_iff_apply (.binary .floorDiv) (.ok [.scalar left, .scalar right] reached) _).mpr
    (applyExact numeric reached)
  exact lower_preserves (.scalarOp operands ran) free destination visible start

end Silmaril.Proofs.Languages.Starlark.Functions.FloorDivisionZero
