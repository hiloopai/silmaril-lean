module

public import Silmaril.Languages.Starlark.Functions.Lowering.Thms
public import Silmaril.Languages.Starlark.Functions.Lowering.Denotation.Thms

public section

namespace Silmaril.Proofs.Languages.Starlark.Functions.NamedMissingArguments

open Silmaril.Languages.Starlark (Binding)
open Silmaril.Languages.Starlark.Lists
open Silmaril.Languages.Starlark.Functions
open Silmaril.Languages.Starlark.Functions.Lowering

theorem bindMissing {declaration : Declaration} {saved bound : List (Binding × Value)}
    {extras : List (String × Value)} {actual : Actual} {name : String}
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
    declaration.bind saved actual = .error (.namedMissingArguments name missing) := by
  have same : ((declaration.signature.named.map fun p => (p.slot,
      (List.lookup p.slot bound).orElse fun () => List.lookup p.slot saved)).filterMap
      fun pair => if pair.2.isNone then some pair.1.name else none) = missing := by
    rw [List.filterMap_map]
    exact ordered
  have present : missing.isEmpty = false := by
    cases missing with
    | nil => exact (nonempty rfl).elim
    | cons => rfl
  simp only [Declaration.bind, bindArguments, List.length_map, fits, Bool.false_eq_true,
    ↓reduceIte, bind, Except.bind, keywords, same, present, Bool.not_false]
  simp [Except.mapError, Declaration.bindingError, named]
  rfl

theorem prepareExact {program : Program} {available : List DeclarationId}
    {actual : Actual} {state : State} {address : Address} {closure : Closure}
    {declaration : Declaration} {name : String} {missing : List String}
    (cell : getClosure address state = .ok closure state)
    (found : program[closure.declaration]? = some declaration) (allowed : closure.declaration ∈ available)
    (named : declaration.sourceName = some name)
    (failure : bindArguments declaration.signature closure.defaults actual = .error (.missingArguments missing)) :
    prepareExpanded program available actual (.function address) state =
      .error (.namedMissingArguments name missing) state := by
  simp [prepareExpanded, bind, EStateM.bind, cell, found, allowed, Declaration.bind, failure,
    Except.mapError, Declaration.bindingError, named, fromExcept]
  rfl

theorem evaluatesCall {program : Program} {available : List DeclarationId}
    {initial delivered reached : State} {callee : Lowering.Expr} {positional : List Lowering.Expr}
    {keywords : List (String × Lowering.Expr)} {star starStar : Option Lowering.Expr}
    {values : List Value} {actual : Actual} {address : Address} {closure : Closure}
    {declaration : Declaration} {name : String} {missing : List String}
    (operands : EvaluatesMany program available initial (sourceOperands callee positional keywords star starStar)
      (.ok (.function address :: values) delivered))
    (expansion : Expands ((argumentShape positional keywords star starStar).collect values) delivered (.ok actual reached))
    (cell : getClosure address reached = .ok closure reached)
    (found : program[closure.declaration]? = some declaration) (allowed : closure.declaration ∈ available)
    (named : declaration.sourceName = some name)
    (failure : bindArguments declaration.signature closure.defaults actual = .error (.missingArguments missing)) :
    Evaluates program available initial (.call callee positional keywords star starStar)
      (.error (.namedMissingArguments name missing) reached) :=
  .call operands (.expanded expansion (.reject (prepareExact cell found allowed named failure)))

end Silmaril.Proofs.Languages.Starlark.Functions.NamedMissingArguments
