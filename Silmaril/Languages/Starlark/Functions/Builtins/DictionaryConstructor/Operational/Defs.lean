module

public import Silmaril.Languages.Starlark.Functions.Builtins.DictionaryConstructor.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.DictionaryUpdate.Operational.Defs

public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists

/-- Construction uses the update rules on an unpublished receiver. No rule
commits the builder on a fault, even after a successful prefix of rows. -/
inductive ConstructsDict (state : State) (actual : Actual) : Outcome Lists.Value → Prop where
  | arity : 1 < actual.positional.length →
      ConstructsDict state actual (.error (.builtinArity .dict 0 1 actual.positional.length) state)
  | writeFault {error : Error} {built : State} : actual.positional.length ≤ 1 →
      DictUpdates state.heap.size (dictBuilder state) actual (.error error built) →
      ConstructsDict state actual (.error (dictConstructorError error) state)
  | success {answer : Lists.Value} {built read : State} {rows : List Entry} : actual.positional.length ≤ 1 →
      DictUpdates state.heap.size (dictBuilder state) actual (.ok answer built) →
      dictEntries state.heap.size built = .ok rows read → ConstructsDict state actual (allocateDict rows state)

end Silmaril.Languages.Starlark.Functions.Builtins
