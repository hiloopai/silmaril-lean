module

public import Silmaril.Languages.Starlark.Functions.Lowering.Thms
public import Silmaril.Languages.Starlark.Functions.Lowering.Denotation.Thms
import Silmaril.Proofs.Languages.Starlark.Functions.NamedDuplicateArgument

public section

namespace Silmaril.Languages.Starlark.Functions.Lowering

open Lists (Address Closure State)

/-- The binder's reached duplicate refuses activation, slot allocation, pack
allocation, and body entry. The source declaration, not the expression used
as callee, supplies the name. The whole reached state is unchanged. -/
theorem prepareExpanded_namedDuplicate {program : Program} {available : List DeclarationId}
    {actual : Actual} {state : State} {address : Address} {closure : Closure}
    {declaration : Declaration} {name parameter : String}
    (cell : getClosure address state = .ok closure state)
    (found : program[closure.declaration]? = some declaration)
    (allowed : closure.declaration ∈ available) (named : declaration.sourceName = some name)
    (duplicate : bindArguments declaration.signature closure.defaults actual = .error (.multipleArgumentValues parameter)) :
    prepareExpanded program available actual (.function address) state =
      .error (.namedDuplicateArgument name parameter) state :=
  Proofs.Languages.Starlark.Functions.NamedDuplicateArgument.prepareExact cell found allowed named duplicate

/-- After successful ordered operands and expansion, the failing direct call
has exactly the expanded state; staging agrees on nonscratch observations. -/
theorem call_namedDuplicate {program : Program} {available : List DeclarationId}
    {initial delivered reached : State} {callee : Expr} {positional : List Expr}
    {keywords : List (String × Expr)} {star starStar : Option Expr}
    {values : List Lists.Value} {actual : Actual} {address : Address} {closure : Closure}
    {declaration : Declaration} {name parameter : String}
    (operands : EvaluatesMany program available initial (sourceOperands callee positional keywords star starStar)
      (.ok (.function address :: values) delivered))
    (expansion : Expands ((argumentShape positional keywords star starStar).collect values) delivered (.ok actual reached))
    (cell : getClosure address reached = .ok closure reached)
    (found : program[closure.declaration]? = some declaration)
    (allowed : closure.declaration ∈ available) (named : declaration.sourceName = some name)
    (duplicate : bindArguments declaration.signature closure.defaults actual = .error (.multipleArgumentValues parameter))
    (free : ScratchFree initial) (destination : Binding) (visible : ¬ Scratch 0 destination) (start : Nat := 0) :
    ExecExpr program available initial (.call callee positional keywords star starStar)
        (.error (.namedDuplicateArgument name parameter) reached) ∧
      ∃ staged, denoteBody program available (lower (.call callee positional keywords star starStar) destination start).code initial =
        .error (.namedDuplicateArgument name parameter) staged ∧ StateMatch 0 reached staged :=
  let eval := Proofs.Languages.Starlark.Functions.NamedDuplicateArgument.evaluatesCall operands expansion cell found allowed named duplicate
  ⟨(execExpr_iff_denoteExpr ..).mpr (denoteExpr_eq_of_evaluates eval), lower_preserves eval free destination visible start⟩

end Silmaril.Languages.Starlark.Functions.Lowering
