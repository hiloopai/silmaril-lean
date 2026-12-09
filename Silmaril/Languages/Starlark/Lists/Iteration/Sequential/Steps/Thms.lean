module

public import Silmaril.Languages.Starlark.Lists.Iteration.Sequential.Defs
import Silmaril.Proofs.Languages.Starlark.Lists.Iteration.Sequential.Steps

public section

namespace Silmaril.Languages.Starlark.Lists.Iteration

theorem sequentialSteps_iff (cursor : SequentialCursor) (out : Option (Value × SequentialCursor)) :
    SequentialSteps cursor out ↔ cursor.advance = out :=
  Proofs.Languages.Starlark.Lists.Iteration.sequentialSteps_iff cursor out

end Silmaril.Languages.Starlark.Lists.Iteration
