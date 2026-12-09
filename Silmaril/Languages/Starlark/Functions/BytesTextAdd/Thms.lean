module

public import Silmaril.Languages.Starlark.Functions.Lowering.Denotation.Thms
public import Silmaril.Languages.Starlark.Functions.Lowering.Thms
public import Silmaril.Languages.Starlark.Lists.BytesTextAdd.Thms

public section

namespace Silmaril.Languages.Starlark.Functions.Lowering

open Lists (State Outcome BytesTextOrder)

/-- In the exact state after both operands, native execution refuses the
mixed pair. Earlier operand failures instead propagate via the strict schedule. -/
theorem execExpr_bytesTextAdd_iff (program : Program) (available : List DeclarationId)
    (lhs rhs : Expr) (initial reached : State) {args : List Lists.Value} {order : BytesTextOrder}
    (mixed : Lists.BytesTextAdd.Operands args order)
    (operands : ([lhs, rhs].mapM (denoteExpr program available)) initial = .ok args reached)
    (out : Outcome Lists.Value) :
    ExecExpr program available initial (.scalarOp (.binary .add) [lhs, rhs]) out ↔
      .error (.bytesTextAdd order) reached = out := by
  rw [execExpr_scalarOp_iff_denoteExpr, operands, Outcome.resume, Lists.BytesTextAdd.apply_error mixed]

/-- Native assignment propagates the expression fault instead of writing. -/
theorem exec_assignBytesTextAdd_error (program : Program) (available : List DeclarationId)
    (lhs rhs : Expr) (destination : Binding) (initial reached : State)
    {args : List Lists.Value} {order : BytesTextOrder} (mixed : Lists.BytesTextAdd.Operands args order)
    (operands : ([lhs, rhs].mapM (denoteExpr program available)) initial = .ok args reached) :
    Exec program available initial (.assignExpr destination (.scalarOp (.binary .add) [lhs, rhs]))
      (.error (.bytesTextAdd order) reached) :=
  .assignExpr ((execExpr_bytesTextAdd_iff program available lhs rhs initial reached mixed operands _).mpr rfl)

/-- Lowering never commits this assignment. The fault preserves the exact
reached state up to scratch projection, including any earlier RHS effects. -/
theorem lower_bytesTextAdd_error {program : Program} {available : List DeclarationId}
    {initial reached : State} {lhs rhs : Expr} {args : List Lists.Value} {order : BytesTextOrder}
    (operands : EvaluatesMany program available initial [lhs, rhs] (.ok args reached))
    (mixed : Lists.BytesTextAdd.Operands args order)
    (free : ScratchFree initial) (destination : Binding) (visible : ¬ Scratch 0 destination) (start : Nat := 0) :
    ∃ targetState, denoteBody program available
        (lower (.scalarOp (.binary .add) [lhs, rhs]) destination start).code initial =
          .error (.bytesTextAdd order) targetState ∧ StateMatch 0 reached targetState :=
  lower_preserves (.scalarOp operands (Lists.BytesTextAdd.runs_error mixed reached)) free destination visible start

end Silmaril.Languages.Starlark.Functions.Lowering
