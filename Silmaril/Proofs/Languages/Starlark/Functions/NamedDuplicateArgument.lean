module

public import Silmaril.Languages.Starlark.Functions.Lowering.Thms
public import Silmaril.Languages.Starlark.Functions.Lowering.Denotation.Thms

public section

namespace Silmaril.Proofs.Languages.Starlark.Functions.NamedDuplicateArgument

open Silmaril.Languages.Starlark.Lists
open Silmaril.Languages.Starlark.Functions
open Silmaril.Languages.Starlark.Functions.Lowering

theorem prepareExact {program : Program} {available : List DeclarationId}
    {actual : Actual} {state : State} {address : Address} {closure : Closure}
    {declaration : Declaration} {name parameter : String}
    (cell : getClosure address state = .ok closure state)
    (found : program[closure.declaration]? = some declaration)
    (allowed : closure.declaration ∈ available) (named : declaration.sourceName = some name)
    (duplicate : bindArguments declaration.signature closure.defaults actual = .error (.multipleArgumentValues parameter)) :
    prepareExpanded program available actual (.function address) state =
      .error (.namedDuplicateArgument name parameter) state := by
  simp [prepareExpanded, bind, EStateM.bind, cell, found, allowed, Declaration.bind, duplicate,
    Except.mapError, Declaration.bindingError, named, fromExcept]
  rfl

theorem evaluatesCall {program : Program} {available : List DeclarationId}
    {initial delivered reached : State} {callee : Lowering.Expr} {positional : List Lowering.Expr}
    {keywords : List (String × Lowering.Expr)} {star starStar : Option Lowering.Expr}
    {values : List Value} {actual : Actual} {address : Address} {closure : Closure}
    {declaration : Declaration} {name parameter : String}
    (operands : EvaluatesMany program available initial (sourceOperands callee positional keywords star starStar)
      (.ok (.function address :: values) delivered))
    (expansion : Expands ((argumentShape positional keywords star starStar).collect values) delivered (.ok actual reached))
    (cell : getClosure address reached = .ok closure reached)
    (found : program[closure.declaration]? = some declaration)
    (allowed : closure.declaration ∈ available) (named : declaration.sourceName = some name)
    (duplicate : bindArguments declaration.signature closure.defaults actual = .error (.multipleArgumentValues parameter)) :
    Evaluates program available initial (.call callee positional keywords star starStar)
      (.error (.namedDuplicateArgument name parameter) reached) :=
  .call operands (.expanded expansion (.reject (prepareExact cell found allowed named duplicate)))

end Silmaril.Proofs.Languages.Starlark.Functions.NamedDuplicateArgument
