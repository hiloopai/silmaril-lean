module

public import Silmaril.Languages.Starlark.Functions.Builtins.Thms
public import Silmaril.Languages.Starlark.Functions.Lowering.Denotation.Thms
public import Silmaril.Languages.Starlark.Functions.Lowering.Thms

public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists (State Outcome)
open Lowering

/-- After expansion a keyword takes precedence over both positional arity and type. -/
theorem splitLines_keyword (receiver name : String) (value : Lists.Value)
    (args : List Lists.Value) (keywords : List (String × Lists.Value)) (state : State) :
    invoke (.stringSplitLines receiver) ⟨args, (name, value) :: keywords⟩ state =
      .error (.builtinKeyword (.stringSplitLines receiver) name) state := rfl

/-- With no keywords, extra positionals precede checking the first value's type. -/
theorem splitLines_arity (receiver : String) (first second : Lists.Value)
    (rest : List Lists.Value) (state : State) :
    invoke (.stringSplitLines receiver) ⟨first :: second :: rest, []⟩ state =
      .error (.builtinArity (.stringSplitLines receiver) 0 1 (rest.length + 2)) state := rfl

/-- Actual booleans are the only accepted explicit argument. A reached type
fault precedes scanning or list allocation, even for an empty receiver. -/
theorem splitLines_type (receiver : String) (value : Lists.Value)
    (wrong : ∀ b, value ≠ .scalar (.bool b)) (state : State) :
    invoke (.stringSplitLines receiver) ⟨[value], []⟩ state =
      .error (.stringSplitLinesKeepEndsType value) state :=
  (invokes_iff_invoke ..).mp (.stringSplitLinesKeepEnds (.badKeepEnds (.badType wrong)))

/-- Rejection after ordered callee/operand evaluation and successful expansion.
The caller's reached state is exact; staging preserves it up to scratch. -/
theorem splitLines_call_rejects {program : Program} {available : List DeclarationId}
    {initial delivered reached : State} {callee : Lowering.Expr} {positional : List Lowering.Expr}
    {keywords : List (String × Lowering.Expr)} {star starStar : Option Lowering.Expr}
    {values : List Lists.Value} {receiver : String} {value : Lists.Value}
    (operands : EvaluatesMany program available initial (sourceOperands callee positional keywords star starStar)
      (.ok (.builtin (.stringSplitLines receiver) :: values) delivered))
    (expansion : Expands ((argumentShape positional keywords star starStar).collect values) delivered (.ok ⟨[value], []⟩ reached))
    (wrong : ∀ b, value ≠ .scalar (.bool b))
    (free : ScratchFree initial) (destination : Binding) (visible : ¬ Scratch 0 destination) (start : Nat := 0) :
    let call := Lowering.Expr.call callee positional keywords star starStar
    let out : Outcome Lists.Value := .error (.stringSplitLinesKeepEndsType value) reached
    denoteExpr program available call initial = out ∧ ExecExpr program available initial call out ∧
      ∃ staged, denoteBody program available (lower call destination start).code initial =
        .error (.stringSplitLinesKeepEndsType value) staged ∧ StateMatch 0 reached staged :=
  let eval := Evaluates.call operands (.expanded expansion (.builtin rfl
    (.primitive (by intro h; cases h) rfl rfl
      (.legacy rfl (.stringSplitLinesKeepEnds (.badKeepEnds (.badType wrong)))))))
  let agrees := denoteExpr_eq_of_evaluates eval
  ⟨agrees, (execExpr_iff_denoteExpr ..).mpr agrees, lower_preserves eval free destination visible start⟩

end Silmaril.Languages.Starlark.Functions.Builtins
