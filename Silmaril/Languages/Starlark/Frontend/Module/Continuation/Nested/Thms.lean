module

public import Silmaril.Languages.Starlark.Frontend.Module.Continuation.Nested.Defs
import Silmaril.Proofs.Languages.Starlark.Frontend.Module.Continuation.Nested

public section

namespace Silmaril.Languages.Starlark.Frontend.Module.Continuation.Nested

/-- Agreement from the original bytes, not a fixture-specific IR translation.
Both publication and language faults include the identical residual state. -/
theorem runUtf8_sound (budget : Nat) (source : ByteArray) (out : Modules.Result Modules.Published)
    (ran : runUtf8 budget source = .ok (.done out)) : Module.runUtf8 source = .ok out :=
  Proofs.Languages.Starlark.Frontend.Module.Continuation.Nested.runUtf8_sound budget source out ran

end Silmaril.Languages.Starlark.Frontend.Module.Continuation.Nested
