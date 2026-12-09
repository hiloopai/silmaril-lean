module

public import Silmaril.Languages.Starlark.Functions.Builtins.DictionaryUpdate.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists

/-- Start the update engine with an unpublished empty receiver at the next
heap address. No operand or callback is evaluated in this private state. -/
def dictBuilder (state : State) : State :=
  { state with heap := state.heap.push ⟨.dict [], false⟩ }

/-- Translate only the invalid outer-source diagnostic. Row and key faults
from the update engine keep their ordinary payloads. -/
def dictConstructorError : Error → Error
  | .builtinType (.dictUpdate _) value => .builtinType .dict value
  | error => error

/-- Commit only the builder's rows. Failed builds leave no empty or partial
receiver in the caller's heap, and successful builds extend it by one cell. -/
def commitDictBuilder (state : State) : Outcome Lists.Value → Outcome Lists.Value
  | .error error _ => .error (dictConstructorError error) state
  | .ok _ built =>
    match dictEntries state.heap.size built with
    | .error error _ => .error error state
    | .ok rows _ => allocateDict rows state

/-- After ordinary operand expansion, construct from at most one source
(mapping or iterable pairs), then overlay keywords in their received order. -/
def constructDict (actual : Actual) : Meaning Lists.Value := fun state =>
  if actual.positional.length > 1 then .error (.builtinArity .dict 0 1 actual.positional.length) state
  else commitDictBuilder state (updateCall state.heap.size actual (dictBuilder state))

end Silmaril.Languages.Starlark.Functions.Builtins
