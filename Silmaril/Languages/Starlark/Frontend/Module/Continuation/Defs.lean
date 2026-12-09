module

public import Silmaril.Languages.Starlark.Frontend.Module.Defs
public import Silmaril.Languages.Starlark.Modules.Continuation.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Frontend.Module.Continuation

/-- Explicit, host-free single-source entry point. Parsing and linking are
unchanged; the alternate evaluator refuses loads, builtins and other forms
outside its continuation slice, without falling back on the ordinary path. -/
def runUtf8 (source : ByteArray) :
    Except IntakeError (Functions.Continuation.Progress (Modules.Result Modules.Published)) := do
  let parsed ← (Module.parseUtf8With .legacy source).mapError .frontend
  let resolved ← (Modules.Resolve.resolve parsed.toCommands).mapError .validation
  pure (Modules.Continuation.initializeModule resolved.program resolved.source {})

end Silmaril.Languages.Starlark.Frontend.Module.Continuation
