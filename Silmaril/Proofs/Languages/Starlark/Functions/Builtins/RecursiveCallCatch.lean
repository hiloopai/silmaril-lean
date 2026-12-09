module

public import Silmaril.Languages.Starlark.Functions.Builtins.Catch.RecursiveCall.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.Catch.Thms

public section

namespace Silmaril.Proofs.Languages.Starlark.Functions.Builtins.RecursiveCallCatch

open Silmaril.Languages.Starlark.Lists
open Silmaril.Languages.Starlark.Functions
open Silmaril.Languages.Starlark.Functions.Builtins.Catch

theorem prepare_reentry (program : Program) (available : List DeclarationId) (actual : Actual)
    (state : State) (address : Address) (closure : Closure) (declaration : Declaration)
    (cell : getClosure address state = .ok closure state)
    (linked : program[closure.declaration]? = some declaration)
    (denied : closure.declaration ∉ available)
    (unmarked : program.size + closure.declaration ∉ available) :
    prepareExpanded program available actual (.function address) state = .error (.recursiveCall closure.declaration) state := by
  simp [prepareExpanded, activationPermit, bind, EStateM.bind, cell, linked, denied, unmarked, fromExcept]
  rfl

theorem observe_default (program : Program) (state : State) (disabled : state.recursiveCallDiagnostic = false) :
    linkedErrorBytes? program state = errorBytes? := by
  funext fault
  cases fault <;> first | rfl | simp [linkedErrorBytes?, disabled, errorBytes?]

end Silmaril.Proofs.Languages.Starlark.Functions.Builtins.RecursiveCallCatch
