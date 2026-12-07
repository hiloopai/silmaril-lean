module

public import Silmaril.Languages.Starlark.Functions.Lowering.Denotation.Thms
public import Silmaril.Languages.Starlark.Functions.Lowering.Thms
public import Silmaril.Languages.Starlark.Lists.BinaryConcat.Thms

public section

namespace Silmaril.Languages.Starlark.Functions.Lowering

open Lists (State Outcome)

/-- On delivery of two bytes values, native execution gives the octet judgment
in the state left by both ordered operand evaluations. Operand failures instead
propagate unchanged by `execExpr_scalarOp_iff_denoteExpr`. -/
theorem execExpr_binaryConcat_iff (program : Program) (available : List DeclarationId)
    (lhs rhs : Expr) (initial reached : State) (left right : Array UInt8) (out : Outcome Lists.Value)
    (operands : ([lhs, rhs].mapM (denoteExpr program available)) initial =
      .ok [.bytes left, .bytes right] reached) :
    ExecExpr program available initial (.scalarOp (.binary .add) [lhs, rhs]) out ↔
      Lists.BinaryConcat.Joins reached left right out := by
  rw [execExpr_scalarOp_iff_denoteExpr, operands]
  exact (Lists.BinaryConcat.joins_iff reached left right out).symm

/-- Staging preserves the binary result or exact size fault and the entire
reached state up to the ordinary scratch projection. -/
theorem lower_binaryConcat_preserves {program : Program} {available : List DeclarationId}
    {initial reached : State} {lhs rhs : Expr} {left right : Array UInt8} {out : Outcome Lists.Value}
    (operands : EvaluatesMany program available initial [lhs, rhs] (.ok [.bytes left, .bytes right] reached))
    (joined : Lists.BinaryConcat.Joins reached left right out)
    (free : ScratchFree initial) (destination : Binding) (visible : ¬ Scratch 0 destination) (start : Nat := 0) :
    match out with
    | .ok value s => ∃ t, denoteBody program available
        (lower (.scalarOp (.binary .add) [lhs, rhs]) destination start).code initial = .ok .next t ∧
        StateMatch 0 (s.write destination value) t
    | .error error s => ∃ t, denoteBody program available
        (lower (.scalarOp (.binary .add) [lhs, rhs]) destination start).code initial = .error error t ∧
        StateMatch 0 s t := by
  have ran := (Lists.BinaryConcat.runs_iff reached left right out).mpr joined
  exact (by cases out <;> exact lower_preserves (.scalarOp operands ran) free destination visible start)

end Silmaril.Languages.Starlark.Functions.Lowering
