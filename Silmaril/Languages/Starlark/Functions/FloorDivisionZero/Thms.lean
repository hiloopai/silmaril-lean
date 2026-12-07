module

public import Silmaril.Languages.Starlark.Functions.FloorDivisionZero.Defs
public import Silmaril.Languages.Starlark.Functions.Lowering.Denotation.Thms
public import Silmaril.Languages.Starlark.Functions.Lowering.Thms
import Silmaril.Proofs.Languages.Starlark.Functions.FloorDivisionZero

public section

namespace Silmaril.Languages.Starlark.Functions.FloorDivisionZero

open Lists (State Outcome ScalarOp)
open Lowering (EvaluatesMany denoteExpr lower ScratchFree Scratch StateMatch)

/-- The admitted numeric pairs reach the zero check without a type or coercion fault. -/
theorem rejects {left right : Value} (numeric : Operands left right) :
    applyBinary .floorDiv left right = .error (.zeroDivisor .floorDiv) :=
  Proofs.Languages.Starlark.Functions.FloorDivisionZero.rejects numeric

/-- Running the primitive on reached values leaves the entire state unchanged. -/
theorem applyExact {left right : Value} (numeric : Operands left right) (reached : State) :
    ScalarOp.apply (.binary .floorDiv) [.scalar left, .scalar right] reached =
      .error (.scalarOperation (.zeroDivisor .floorDiv)) reached :=
  Proofs.Languages.Starlark.Functions.FloorDivisionZero.applyExact numeric reached

/-- Once both operands have succeeded in order, direct expression execution
has this exact error in their reached state, with no further effects. -/
theorem execExpr_iff {program : Program} {available : List DeclarationId}
    {left right : Value} (numeric : Operands left right)
    {lhs rhs : Lowering.Expr} {initial reached : State}
    (operands : ([lhs, rhs].mapM (denoteExpr program available)) initial =
      .ok [.scalar left, .scalar right] reached) (out : Outcome Lists.Value) :
    ExecExpr program available initial (.scalarOp (.binary .floorDiv) [lhs, rhs]) out ↔
      .error (.scalarOperation (.zeroDivisor .floorDiv)) reached = out :=
  Proofs.Languages.Starlark.Functions.FloorDivisionZero.executes numeric operands out

/-- A native assignment propagates the fault without writing its destination. -/
theorem assign_error {program : Program} {available : List DeclarationId}
    {left right : Value} (numeric : Operands left right) (destination : Binding)
    {lhs rhs : Lowering.Expr} {initial reached : State}
    (operands : ([lhs, rhs].mapM (denoteExpr program available)) initial =
      .ok [.scalar left, .scalar right] reached) :
    Exec program available initial (.assignExpr destination (.scalarOp (.binary .floorDiv) [lhs, rhs]))
      (.error (.scalarOperation (.zeroDivisor .floorDiv)) reached) :=
  .assignExpr ((execExpr_iff numeric operands _).mpr rfl)

/-- Staging simulates the same fault and retains the reached nonscratch state,
including the destination's reached value and the caller's iterator guards. -/
theorem lower_error {program : Program} {available : List DeclarationId} {initial reached : State}
    {lhs rhs : Lowering.Expr} {left right : Value} (numeric : Operands left right)
    (operands : EvaluatesMany program available initial [lhs, rhs] (.ok [.scalar left, .scalar right] reached))
    (free : ScratchFree initial) (destination : Binding) (visible : ¬ Scratch 0 destination) (start : Nat := 0) :
    ∃ targetState, denoteBody program available
        (lower (.scalarOp (.binary .floorDiv) [lhs, rhs]) destination start).code initial =
          .error (.scalarOperation (.zeroDivisor .floorDiv)) targetState ∧ StateMatch 0 reached targetState :=
  Proofs.Languages.Starlark.Functions.FloorDivisionZero.staged numeric operands free destination visible start

end Silmaril.Languages.Starlark.Functions.FloorDivisionZero
