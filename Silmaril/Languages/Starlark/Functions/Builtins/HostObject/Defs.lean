module

public import Silmaril.Languages.Starlark.Lists.Core.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Functions.Builtins.HostObject

open Lists

/-- Allocate a fresh, initially empty and unfrozen host object. The caller
has already expanded and checked arguments. No store capability is installed. -/
def allocateEmpty (kind : HostObjectKind) : Meaning Lists.Value := fun state =>
  .ok (.moduleObj state.heap.size) { state with heap := state.heap.push ⟨.hostObject kind [], false⟩ }

end Silmaril.Languages.Starlark.Functions.Builtins.HostObject
