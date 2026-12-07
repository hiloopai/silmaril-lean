module

public import Silmaril.Languages.Starlark.Functions.Builtins.Thms
public import Silmaril.Languages.Starlark.Functions.Lowering.Denotation.Thms
public import Silmaril.Languages.Starlark.Functions.Lowering.Thms
import Silmaril.Proofs.Languages.Starlark.Functions.FrozenListAppend

public section

namespace Silmaril.Languages.Starlark.Functions.Lowering

open Lists (Address State Outcome Error)

/-- Once bound append has a single positional argument and no keywords, the
frozen cell refuses the write and preserves the entire reached state. -/
theorem invoke_frozenListAppend {state : State} {address : Address} {rows : List Lists.Value}
    (value : Lists.Value) (found : state.heap[address]? = some ⟨.list rows, true⟩) :
    Builtins.invoke (.listAppend address) ⟨[value], []⟩ state = .error (.frozenListAppend address) state :=
  (Builtins.invokes_iff_invoke ..).mp (Proofs.Languages.Starlark.Functions.FrozenListAppend.reached value found)

/-- Receiver/lookup and arguments run in order, then expansion and dispatch.
The refusal preserves the exact state after all those reached effects. -/
theorem execExpr_frozenListAppend_iff {program : Program} {available : List DeclarationId}
    {initial delivered expanded : State} {callee : Expr} {positional : List Expr}
    {keywords : List (String × Expr)} {star starStar : Option Expr} {out : Outcome Lists.Value}
    {values rows : List Lists.Value} {address : Address} {value : Lists.Value}
    (operands : EvaluatesMany program available initial (sourceOperands callee positional keywords star starStar)
      (.ok (.builtin (.listAppend address) :: values) delivered))
    (expansion : Expands ((argumentShape positional keywords star starStar).collect values) delivered
      (.ok ⟨[value], []⟩ expanded))
    (found : expanded.heap[address]? = some ⟨.list rows, true⟩) :
    ExecExpr program available initial (.call callee positional keywords star starStar) out ↔
      .error (.frozenListAppend address) expanded = out := by
  rw [execExpr_iff_denoteExpr]
  change denoteExpr program available (.call callee positional keywords star starStar) initial = out ↔ _
  rw [denoteExpr_eq_of_evaluates
    (Proofs.Languages.Starlark.Functions.FrozenListAppend.evaluatesCall operands expansion found)]

/-- Staging the reached refusal writes no destination and preserves every
nonscratch observation, including the original frozen cell and outer guards. -/
theorem lower_frozenListAppend {program : Program} {available : List DeclarationId}
    {initial delivered expanded : State} {callee : Expr} {positional : List Expr}
    {keywords : List (String × Expr)} {star starStar : Option Expr}
    {values rows : List Lists.Value} {address : Address} {value : Lists.Value}
    (operands : EvaluatesMany program available initial (sourceOperands callee positional keywords star starStar)
      (.ok (.builtin (.listAppend address) :: values) delivered))
    (expansion : Expands ((argumentShape positional keywords star starStar).collect values) delivered
      (.ok ⟨[value], []⟩ expanded))
    (found : expanded.heap[address]? = some ⟨.list rows, true⟩)
    (free : ScratchFree initial) (destination : Binding) (visible : ¬ Scratch 0 destination) (start : Nat := 0) :
    ∃ target, denoteBody program available
        (lower (.call callee positional keywords star starStar) destination start).code initial =
        .error (.frozenListAppend address) target ∧ StateMatch 0 expanded target :=
  lower_preserves (Proofs.Languages.Starlark.Functions.FrozenListAppend.evaluatesCall operands expansion found)
    free destination visible start

/-- A receiver, method-selection or argument evaluation fault wins before
any expansion, append dispatch or staged destination write. -/
theorem lower_append_operand_error {program : Program} {available : List DeclarationId}
    {initial reached : State} {receiver : Expr} {positional : List Expr} {keywords : List (String × Expr)}
    {star starStar : Option Expr} {error : Error}
    (operands : EvaluatesMany program available initial
      (sourceOperands (.scalarOp (.select .append) [receiver]) positional keywords star starStar) (.error error reached))
    (free : ScratchFree initial) (destination : Binding) (visible : ¬ Scratch 0 destination) (start : Nat := 0) :
    ∃ target, denoteBody program available (lower
        (.call (.scalarOp (.select .append) [receiver]) positional keywords star starStar)
        destination start).code initial = .error error target ∧ StateMatch 0 reached target :=
  lower_preserves (.callError operands) free destination visible start

end Silmaril.Languages.Starlark.Functions.Lowering
