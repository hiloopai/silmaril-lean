module

public import Silmaril.Languages.Starlark.Frontend.Module.Defs
public import Silmaril.Languages.Starlark.Modules.Continuation.Nested.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Frontend.Module.Continuation.Nested

/-- Explicit opt-in, single host-free source, with the legacy byte and resolve
profiles. No fallback on a stopped execution. -/
def runUtf8 (budget : Nat) (source : ByteArray) :
    Except IntakeError (Modules.Continuation.Nested.Step (Modules.Result Modules.Published)) := do
  let parsed ← (Module.parseUtf8With .legacy source).mapError .frontend
  let resolved ← (Modules.Resolve.resolve parsed.toCommands).mapError .validation
  pure (Modules.Continuation.Nested.initializeModule resolved.program budget resolved.source {})

end Silmaril.Languages.Starlark.Frontend.Module.Continuation.Nested
