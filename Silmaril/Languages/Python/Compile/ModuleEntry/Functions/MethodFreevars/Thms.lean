module

public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.MethodFreevars.Defs
import Silmaril.Proofs.Languages.Python.Compile.ModuleEntry.Functions.MethodFreevars

@[expose] public section
namespace Silmaril.Languages.Python.Compile.ModuleEntry.Functions.MethodFreevars

open Core.Closure
open Source (Scope Name ScopeTree)

theorem attach_names (tree : ScopeTree) (block : Compile.Closure.Link.Block) (names : List Name)
    (checked : directNames? tree block = some names) :
    (attach tree block).entry.definition.freevars = some names := by
  unfold attach
  rw [checked]

theorem inspect_receiverFailure {scope : Scope} (table : Executor.CodeTable) (heap : Heap)
    (read : Name → Except Failure Value) (test : Test scope) (failure : Failure)
    (missing : read test.receiver = .error failure) :
    inspect table heap read test = .error (.receiver failure) := by
  unfold inspect
  rw [missing]
  rfl

theorem inspect_reachedCode {scope : Scope} (table : Executor.CodeTable) (heap : Heap)
    (read : Name → Except Failure Value) (test : Test scope) (value : Value) (fn : Function)
    (receiver : read test.receiver = .ok value) (reached : unbound heap value test.member = .ok fn) :
    inspect table heap read test =
      ((Executor.readFreevars table (.function fn)).mapError Error.metadata).map (fun names => (fn, names)) :=
  Proofs.Languages.Python.Compile.ModuleEntry.Functions.MethodFreevars.inspect_reachedCode
    table heap read test value fn receiver reached

end Silmaril.Languages.Python.Compile.ModuleEntry.Functions.MethodFreevars
