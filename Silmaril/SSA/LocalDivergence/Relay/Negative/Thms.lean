module

public import Silmaril.SSA.LocalDivergence.Relay.Start.Defs
public import Silmaril.SSA.LocalDivergence.Relay.Machine.Defs
import Silmaril.Proofs.SSA.LocalDivergence.Relay.Negative

/-!
# Nondivergence of the projected relay loop

In Neel Krishnaswami's pool calculus the target chooses only finite
credentials. The first bounds the number of rounds the parent can
complete. Each new worker also has a finite budget of its own.
See NOTICES/KrishnaswamiSSA for attribution and source revision.
-/

public section
namespace SSA.LocalDivergence.Relay

/-- From the initial channel beside the motionless environment, no
schedule of the iterated target witnesses local divergence. -/
theorem target_not_divAt :
    ¬ Pool.DivAt engine sem still params (start (Tree.dagger target (project initial))) () () :=
  Proofs.Negative.target_not_divAt

end SSA.LocalDivergence.Relay
