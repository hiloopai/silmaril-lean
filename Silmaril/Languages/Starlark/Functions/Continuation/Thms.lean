module

public import Silmaril.Languages.Starlark.Functions.Continuation.Defs
import Silmaril.Proofs.Languages.Starlark.Functions.Continuation

public section

namespace Silmaril.Languages.Starlark.Functions.Continuation

/-- All actual language outcomes of the explicit slice agree exactly with
ordinary denotation, including faults and the reached runtime state.
Unsupported paths and accounting faults are not claims of language execution. -/
theorem runBody_sound (program : Program) (body : Body) (state : Lists.State)
    (out : Lists.Outcome Lists.Iteration.Flow)
    (ran : runBody program body state = .done out) : Functions.run program body state = out :=
  Proofs.Languages.Starlark.Functions.Continuation.runBody_sound program body state out ran

end Silmaril.Languages.Starlark.Functions.Continuation
