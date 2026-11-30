module

public import Silmaril.SSA.RVSDG.ActionScript.Imports.Defs
import Silmaril.Proofs.SSA.RVSDG.ActionScript.Imports.Agreement

public section

namespace Silmaril.SSA.RVSDG.ActionScript.Imports

variable {Action State Observation Fault : Type}

/-- The numbered graph reproduces the model's sequential step replay, including
the full observation prefix and the original fault on rejection, or the final
state on success. -/
theorem Adapter.run_eq_replay (adapter : Adapter Action State Observation Fault)
    (state : State) (actions : List Action) :
    adapter.run state actions = replay adapter.step state actions :=
  Proofs.run_eq_replay adapter state actions

end Silmaril.SSA.RVSDG.ActionScript.Imports
