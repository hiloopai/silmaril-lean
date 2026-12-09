module

public import Silmaril.Languages.Starlark.Functions.Builtins.BytesElems.Operational.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.Defs

public section

namespace Silmaril.Proofs.Languages.Starlark.Functions.Builtins.BytesElems

open Silmaril.Languages.Starlark.Lists
open Silmaril.Languages.Starlark.Functions
open Silmaril.Languages.Starlark.Functions.Builtins
open Silmaril.Languages.Starlark.Functions.Builtins.BytesElems (Calls)

theorem calls_iff (state : State) (payload : Array UInt8) (actual : Actual) (out : Outcome Value) :
    Calls payload state actual out ↔ invoke (.bytesElems payload) actual state = out := by
  have badArity (positional : List Value) (nonempty : positional ≠ []) :
      invoke (.bytesElems payload) ⟨positional, []⟩ state =
        .error (.builtinArity (.bytesElems payload) 0 0 positional.length) state := by
    cases positional with
    | nil => exact (nonempty rfl).elim
    | cons first rest => cases rest <;> rfl
  constructor
  · intro ran
    cases ran with
    | view | keyword => rfl
    | arity h => exact badArity _ h
  · intro eq
    obtain ⟨positional, keywords⟩ := actual
    cases keywords with
    | cons item rest => obtain ⟨name, value⟩ := item; exact eq ▸ Calls.keyword
    | nil =>
      cases positional with
      | nil => exact eq ▸ Calls.view
      | cons first rest => rw [badArity _ (by simp)] at eq; exact eq ▸ Calls.arity (by simp)

end Silmaril.Proofs.Languages.Starlark.Functions.Builtins.BytesElems
