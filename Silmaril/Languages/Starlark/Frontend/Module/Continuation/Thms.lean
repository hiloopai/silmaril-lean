module

public import Silmaril.Languages.Starlark.Frontend.Module.Continuation.Defs
import Silmaril.Proofs.Languages.Starlark.Frontend.Module.Continuation

public section

namespace Silmaril.Languages.Starlark.Frontend.Module.Continuation

/-- Agreement from the original bytes, not a fixture-specific IR translation.
Both publication and language faults include the identical residual state. -/
theorem runUtf8_sound (source : ByteArray) (out : Modules.Result Modules.Published)
    (ran : runUtf8 source = .ok (.done out)) : Module.runUtf8 source = .ok out :=
  Proofs.Languages.Starlark.Frontend.Module.Continuation.runUtf8_sound source out ran

end Silmaril.Languages.Starlark.Frontend.Module.Continuation
