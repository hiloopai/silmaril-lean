module

public import Silmaril.Languages.Starlark.Functions.Builtins.BytesElems.Invocation.Thms
public import Silmaril.Languages.Starlark.Functions.Lowering.Denotation.Thms
public import Silmaril.Languages.Starlark.Functions.Lowering.Thms
import Silmaril.Proofs.Languages.Starlark.Functions.BytesElems

public section

namespace Silmaril.Languages.Starlark.Functions.Lowering

open Lists (State Outcome Error)
open Builtins.BytesElems (Calls)

/-- The receiver is evaluated once; successful selection binds its original
payload in the reached state, before evaluating any call operands. -/
theorem execExpr_bytesElemsField_iff (program : Program) (available : List DeclarationId)
    (receiver : Expr) (payload : Array UInt8) (initial reached : State) (out : Outcome Lists.Value)
    (evaluated : ([receiver].mapM (denoteExpr program available)) initial = .ok [.bytes payload] reached) :
    ExecExpr program available initial (.scalarOp (.select .elems) [receiver]) out ↔
      .ok (.builtin (.bytesElems payload)) reached = out := by
  rw [execExpr_scalarOp_iff_denoteExpr, evaluated]
  rfl

/-- After once-only ordered delivery and spread validation, dispatch uses
the bytes view call rule in the reached state, including keyword/arity faults. -/
theorem denote_bytesElemsCall {program : Program} {available : List DeclarationId}
    {initial delivered expanded : State} {callee : Expr} {positional : List Expr} {keywords : List (String × Expr)}
    {star starStar : Option Expr} {values : List Lists.Value} {payload : Array UInt8} {actual : Actual}
    {out : Outcome Lists.Value}
    (operands : EvaluatesMany program available initial (sourceOperands callee positional keywords star starStar)
      (.ok (.builtin (.bytesElems payload) :: values) delivered))
    (expansion : Expands ((argumentShape positional keywords star starStar).collect values) delivered (.ok actual expanded))
    (call : Calls payload expanded actual out) :
    denoteExpr program available (.call callee positional keywords star starStar) initial = out :=
  denoteExpr_eq_of_evaluates (Proofs.Languages.Starlark.Functions.BytesElems.evaluatesCall operands expansion call)

/-- Staging the ordinary call preserves the result or fault and every
nonscratch effect, with a write only on success. -/
theorem lower_bytesElemsCall {program : Program} {available : List DeclarationId}
    {initial delivered expanded : State} {callee : Expr} {positional : List Expr} {keywords : List (String × Expr)}
    {star starStar : Option Expr} {values : List Lists.Value} {payload : Array UInt8} {actual : Actual}
    {out : Outcome Lists.Value}
    (operands : EvaluatesMany program available initial (sourceOperands callee positional keywords star starStar)
      (.ok (.builtin (.bytesElems payload) :: values) delivered))
    (expansion : Expands ((argumentShape positional keywords star starStar).collect values) delivered (.ok actual expanded))
    (call : Calls payload expanded actual out)
    (free : ScratchFree initial) (destination : Binding) (visible : ¬ Scratch 0 destination) (start : Nat := 0) :
    match out with
    | .ok value s => ∃ target, denoteBody program available
        (lower (.call callee positional keywords star starStar) destination start).code initial = .ok .next target ∧
        StateMatch 0 (s.write destination value) target
    | .error error s => ∃ target, denoteBody program available
        (lower (.call callee positional keywords star starStar) destination start).code initial = .error error target ∧
        StateMatch 0 s target := by
  have ran := Proofs.Languages.Starlark.Functions.BytesElems.evaluatesCall operands expansion call
  cases out <;> exact lower_preserves ran free destination visible start

/-- A receiver, lookup or operand fault in a call skips expansion and method
invocation. The lowering propagates it without a destination write. -/
theorem lower_bytesElems_operand_error {program : Program} {available : List DeclarationId}
    {initial reached : State} {receiver : Expr} {positional : List Expr} {keywords : List (String × Expr)}
    {star starStar : Option Expr} {error : Error}
    (operands : EvaluatesMany program available initial
      (sourceOperands (.scalarOp (.select .elems) [receiver]) positional keywords star starStar) (.error error reached))
    (free : ScratchFree initial) (destination : Binding) (visible : ¬ Scratch 0 destination) (start : Nat := 0) :
    ∃ target, denoteBody program available (lower
        (.call (.scalarOp (.select .elems) [receiver]) positional keywords star starStar)
        destination start).code initial = .error error target ∧ StateMatch 0 reached target :=
  lower_preserves (.callError operands) free destination visible start

end Silmaril.Languages.Starlark.Functions.Lowering
