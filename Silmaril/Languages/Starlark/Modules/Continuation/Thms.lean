module

public import Silmaril.Languages.Starlark.Modules.Continuation.Defs
import Silmaril.Proofs.Languages.Starlark.Modules.Continuation

public section

namespace Silmaril.Languages.Starlark.Modules.Continuation

open Functions Functions.Continuation

/-- Loads are not admitted. For reached language outcomes the entire result,
including the restored caller's state and any publication, is unchanged. -/
theorem initializeModule_sound (program : Program) (source : Source) (host : Catalog)
    (caller : Lists.State) (out : Result Published)
    (ran : initializeModule program source caller = .done out) :
    Modules.initializeModule program host source caller = out :=
  Proofs.Languages.Starlark.Modules.Continuation.initializeModule_sound program source host caller out ran

end Silmaril.Languages.Starlark.Modules.Continuation
