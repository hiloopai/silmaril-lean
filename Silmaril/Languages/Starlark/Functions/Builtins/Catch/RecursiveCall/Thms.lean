module

public import Silmaril.Languages.Starlark.Functions.Builtins.Catch.RecursiveCall.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.Catch.Thms
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.RecursiveCallCatch

public section

namespace Silmaril.Languages.Starlark.Functions.Builtins.Catch

open Lists
open Lists.Iteration (restoreIterators)

/-- An unmarked linked declaration still rejects re-entry before binding or activation.
The typed fault retains the same declaration ID and full operand state. -/
theorem prepare_reentry (program : Program) (available : List DeclarationId) (actual : Actual)
    (state : State) (address : Address) (closure : Closure) (declaration : Declaration)
    (cell : getClosure address state = .ok closure state)
    (linked : program[closure.declaration]? = some declaration)
    (denied : closure.declaration ∉ available)
    (unmarked : program.size + closure.declaration ∉ available) :
    prepareExpanded program available actual (.function address) state = .error (.recursiveCall closure.declaration) state :=
  Proofs.Languages.Starlark.Functions.Builtins.RecursiveCallCatch.prepare_reentry program available actual state address
    closure declaration cell linked denied unmarked

theorem linkedErrorBytes_default (program : Program) (state : State) (disabled : state.recursiveCallDiagnostic = false) :
    linkedErrorBytes? program state = errorBytes? :=
  Proofs.Languages.Starlark.Functions.Builtins.RecursiveCallCatch.observe_default program state disabled

theorem linkedErrorBytes_reentry {program : Program} {state : State} {id : DeclarationId}
    {declaration : Declaration} {name : String} (enabled : state.recursiveCallDiagnostic = true)
    (linked : program[id]? = some declaration) (named : declaration.callableSourceName = some name)
    (bounded : name.utf8ByteSize ≤ 128)
    (source : (declaration.lambdaSource || Frontend.isAsciiIdentifierWith .pinnedGo name) = true) :
    linkedErrorBytes? program state (.recursiveCall id) = some (recursiveCallMessage name) := by
  simp [linkedErrorBytes?, enabled, linked, named, bounded]
  intro notLambda
  simpa [notLambda] using source

/-- A reached re-entry is observed without replacing its fault in the callback.
The relation and executable handler restore the same caller iterator stack. -/
theorem recursiveCatch_iff (program : Program) (caller : State) (reached : Outcome Lists.Value)
    (out : Outcome Lists.Value) :
    FinishesWith (linkedErrorBytes? program caller) (restoreIterators caller.iterators reached) out ↔
      finishWith (linkedErrorBytes? program caller) (restoreIterators caller.iterators reached) = out :=
  finishesWith_iff ..

/-- If the linked diagnostic fits, the existing handler returns exactly its
bytes and retains all effects, restoring only the enclosing iterator stack. -/
theorem recursiveCatch_delivers {program : Program} {caller reached : State} {id : DeclarationId} {name : String}
    (message : linkedErrorBytes? program caller (.recursiveCall id) = some (recursiveCallMessage name))
    (fits : (recursiveCallMessage name).size ≤ sequenceSizeLimit) :
    finishWith (linkedErrorBytes? program caller) (restoreIterators caller.iterators (.error (.recursiveCall id) reached)) =
      .ok (Lists.Value.ofStringBytes (recursiveCallMessage name)) {reached with iterators := caller.iterators} :=
  (recursiveCatch_iff ..).mp (.delivered message fits)

end Silmaril.Languages.Starlark.Functions.Builtins.Catch
