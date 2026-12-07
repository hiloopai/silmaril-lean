module

public import Silmaril.Languages.Starlark.Functions.Lowering.Thms
public import Silmaril.Languages.Starlark.Functions.Lowering.Denotation.Thms
import Silmaril.Proofs.Languages.Starlark.Functions.NamedMissingArguments

public section

namespace Silmaril.Languages.Starlark.Functions.Lowering

open Lists (Address Closure State)

/-- Missing names follow declaration order, looking at reached positional
and keyword bindings and then saved defaults. This case requires successful
arity and keyword checks, not just the presence of some unfilled slot. -/
theorem bind_namedMissing {declaration : Declaration} {saved bound : List (Binding × Lists.Value)}
    {extras : List (String × Lists.Value)} {actual : Actual} {name : String}
    (named : declaration.sourceName = some name)
    (fits : (!(actual.positional.drop declaration.signature.positional.length).isEmpty &&
      declaration.signature.varargs.isNone) = false)
    (keywords : actual.keywords.foldlM (bindKeyword declaration.signature)
      ((declaration.signature.positional.map Parameter.slot).zip actual.positional, []) = .ok (bound, extras))
    (missing : List String)
    (ordered : declaration.signature.named.filterMap (fun parameter =>
      if ((List.lookup parameter.slot bound).orElse fun () => List.lookup parameter.slot saved).isNone
      then some parameter.slot.name else none) = missing)
    (nonempty : missing ≠ []) :
    declaration.bind saved actual = .error (.namedMissingArguments name missing) :=
  Proofs.Languages.Starlark.Functions.NamedMissingArguments.bindMissing named fits keywords missing ordered nonempty

/-- The binder's reached missing-parameter fault refuses activation, slot allocation,
argument packing, and body entry. The source declaration, not the expression used
as callee, supplies the name. The whole reached state is unchanged. -/
theorem prepareExpanded_namedMissing {program : Program} {available : List DeclarationId}
    {actual : Actual} {state : State} {address : Address} {closure : Closure}
    {declaration : Declaration} {name : String} {missing : List String}
    (cell : getClosure address state = .ok closure state)
    (found : program[closure.declaration]? = some declaration)
    (allowed : closure.declaration ∈ available) (named : declaration.sourceName = some name)
    (failure : bindArguments declaration.signature closure.defaults actual = .error (.missingArguments missing)) :
    prepareExpanded program available actual (.function address) state =
      .error (.namedMissingArguments name missing) state :=
  Proofs.Languages.Starlark.Functions.NamedMissingArguments.prepareExact cell found allowed named failure

/-- After successful ordered operands and expansion, the failing direct call
has exactly the expanded state; staging agrees on nonscratch observations. -/
theorem call_namedMissing {program : Program} {available : List DeclarationId}
    {initial delivered reached : State} {callee : Expr} {positional : List Expr}
    {keywords : List (String × Expr)} {star starStar : Option Expr}
    {values : List Lists.Value} {actual : Actual} {address : Address} {closure : Closure}
    {declaration : Declaration} {name : String} {missing : List String}
    (operands : EvaluatesMany program available initial (sourceOperands callee positional keywords star starStar)
      (.ok (.function address :: values) delivered))
    (expansion : Expands ((argumentShape positional keywords star starStar).collect values) delivered (.ok actual reached))
    (cell : getClosure address reached = .ok closure reached)
    (found : program[closure.declaration]? = some declaration)
    (allowed : closure.declaration ∈ available) (named : declaration.sourceName = some name)
    (failure : bindArguments declaration.signature closure.defaults actual = .error (.missingArguments missing))
    (free : ScratchFree initial) (destination : Binding) (visible : ¬ Scratch 0 destination) (start : Nat := 0) :
    ExecExpr program available initial (.call callee positional keywords star starStar)
        (.error (.namedMissingArguments name missing) reached) ∧
      ∃ staged, denoteBody program available (lower (.call callee positional keywords star starStar) destination start).code initial =
        .error (.namedMissingArguments name missing) staged ∧ StateMatch 0 reached staged :=
  let eval := Proofs.Languages.Starlark.Functions.NamedMissingArguments.evaluatesCall operands expansion cell found allowed named failure
  ⟨(execExpr_iff_denoteExpr ..).mpr (denoteExpr_eq_of_evaluates eval), lower_preserves eval free destination visible start⟩

end Silmaril.Languages.Starlark.Functions.Lowering
