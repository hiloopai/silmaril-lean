module

public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.MethodFreevars.Defs

@[expose] public section
namespace Silmaril.Proofs.Languages.Python.Compile.ModuleEntry.Functions.MethodFreevars

open Silmaril.Languages.Python
open Core.Closure
open Source (Scope Name)
open Compile.ModuleEntry.Functions.MethodFreevars

theorem inspect_reachedCode {scope : Scope} (table : Executor.CodeTable) (heap : Heap)
    (read : Name → Except Failure Value) (test : Test scope) (value : Value) (fn : Function)
    (receiver : read test.receiver = .ok value) (reached : unbound heap value test.member = .ok fn) :
    inspect table heap read test =
      ((Executor.readFreevars table (.function fn)).mapError Error.metadata).map (fun names => (fn, names)) := by
  unfold inspect
  rw [receiver]
  change (do
    let method ← (unbound heap value test.member).mapError Error.receiver
    let names ← (Executor.readFreevars table (.function method)).mapError Error.metadata
    return (method, names)) = _
  rw [reached]
  change (do
    let names ← (Executor.readFreevars table (.function fn)).mapError Error.metadata
    pure (fn, names)) = _
  cases Executor.readFreevars table (.function fn) <;> rfl

end Silmaril.Proofs.Languages.Python.Compile.ModuleEntry.Functions.MethodFreevars
