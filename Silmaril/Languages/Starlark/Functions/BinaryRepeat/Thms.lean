module

public import Silmaril.Languages.Starlark.Functions.Lowering.Denotation.Thms
public import Silmaril.Languages.Starlark.Functions.Lowering.Thms
public import Silmaril.Languages.Starlark.Lists.BinaryRepeat.Thms

public section

namespace Silmaril.Languages.Starlark.Functions.Lowering

open Lists (State Outcome)
open Lists.BinaryRepeat (Operands Copies)

/-- Delivery runs the left and right expressions once in order. Repetition
then acts in the reached state, irrespective of which operand was the count. -/
theorem execExpr_binaryRepeat_iff (program : Program) (available : List DeclarationId)
    (lhs rhs : Expr) (initial reached : State) {payload : Array UInt8} {count : Int} {args : List Lists.Value}
    (types : Operands payload count args)
    (operands : ([lhs, rhs].mapM (denoteExpr program available)) initial = .ok args reached)
    (out : Outcome Lists.Value) :
    ExecExpr program available initial (.scalarOp (.binary .mul) [lhs, rhs]) out ↔
      Copies reached payload count out := by
  rw [execExpr_scalarOp_iff_denoteExpr, operands]
  exact (Lists.BinaryRepeat.apply_iff types reached out).symm

/-- The direct denotation agrees on the octets or exact failure and state. -/
theorem denoteExpr_binaryRepeat_iff (program : Program) (available : List DeclarationId)
    (lhs rhs : Expr) (initial reached : State) {payload : Array UInt8} {count : Int} {args : List Lists.Value}
    (types : Operands payload count args)
    (operands : ([lhs, rhs].mapM (denoteExpr program available)) initial = .ok args reached)
    (out : Outcome Lists.Value) :
    denoteExpr program available (.scalarOp (.binary .mul) [lhs, rhs]) initial = out ↔
      Copies reached payload count out := by
  rw [← Functions.execExpr_iff_denoteExpr]
  exact execExpr_binaryRepeat_iff program available lhs rhs initial reached types operands out

/-- No destination write occurs on a reached repetition failure. -/
theorem exec_assignBinaryRepeat_error (program : Program) (available : List DeclarationId)
    (lhs rhs : Expr) (initial reached : State) {payload : Array UInt8} {count : Int} {args : List Lists.Value}
    (types : Operands payload count args)
    (operands : ([lhs, rhs].mapM (denoteExpr program available)) initial = .ok args reached)
    (destination : Binding) (error : Lists.Error) (failed : Copies reached payload count (.error error reached)) :
    Exec program available initial (.assignExpr destination (.scalarOp (.binary .mul) [lhs, rhs]))
      (.error error reached) :=
  .assignExpr ((execExpr_binaryRepeat_iff program available lhs rhs initial reached types operands _).mpr failed)

/-- An earlier operand fault is the result of native evaluation, even when the
other operand would make repetition empty or make the count invalid. -/
theorem execExpr_binaryRepeat_operand_error (program : Program) (available : List DeclarationId)
    (lhs rhs : Expr) (initial reached : State) (e : Lists.Error)
    (operands : ([lhs, rhs].mapM (denoteExpr program available)) initial = .error e reached) :
    ExecExpr program available initial (.scalarOp (.binary .mul) [lhs, rhs]) (.error e reached) := by
  rw [execExpr_scalarOp_iff_denoteExpr, operands]
  rfl

/-- Staging commits on success only and preserves all nonscratch state. -/
theorem lower_binaryRepeat_preserves {program : Program} {available : List DeclarationId}
    {initial reached : State} {lhs rhs : Expr} {payload : Array UInt8} {count : Int}
    {args : List Lists.Value} {out : Outcome Lists.Value}
    (operands : EvaluatesMany program available initial [lhs, rhs] (.ok args reached))
    (types : Operands payload count args) (copied : Copies reached payload count out)
    (free : ScratchFree initial) (destination : Binding) (visible : ¬ Scratch 0 destination) (start : Nat := 0) :
    match out with
    | .ok value s => ∃ t, denoteBody program available
        (lower (.scalarOp (.binary .mul) [lhs, rhs]) destination start).code initial = .ok .next t ∧
        StateMatch 0 (s.write destination value) t
    | .error error s => ∃ t, denoteBody program available
        (lower (.scalarOp (.binary .mul) [lhs, rhs]) destination start).code initial = .error error t ∧
        StateMatch 0 s t := by
  have ran := (Lists.BinaryRepeat.runs_iff types reached out).mpr copied
  cases out <;> exact lower_preserves (.scalarOp operands ran) free destination visible start

/-- Lowering also stops on an operand fault, without writing the destination. -/
theorem lower_binaryRepeat_operand_error {program : Program} {available : List DeclarationId}
    {initial reached : State} {lhs rhs : Expr} {error : Lists.Error}
    (operands : EvaluatesMany program available initial [lhs, rhs] (.error error reached))
    (free : ScratchFree initial) (destination : Binding) (visible : ¬ Scratch 0 destination) (start : Nat := 0) :
    ∃ t, denoteBody program available (lower (.scalarOp (.binary .mul) [lhs, rhs]) destination start).code initial =
        .error error t ∧ StateMatch 0 reached t :=
  lower_preserves (.scalarOp operands .operandError) free destination visible start

end Silmaril.Languages.Starlark.Functions.Lowering
