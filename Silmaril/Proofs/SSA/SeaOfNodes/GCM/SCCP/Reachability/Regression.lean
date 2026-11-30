module

import Silmaril.SSA.SeaOfNodes.GCM.SCCP.Reachability.Example.Defs
meta import Silmaril.SSA.SeaOfNodes.GCM.SCCP.Reachability.Example.Defs

namespace Silmaril.Proofs.SSA.SeaOfNodes.GCM.SCCP.Reachability.Regression

open Silmaril.SSA.SeaOfNodes.GCM.SCCP.Reachability
open Silmaril.SSA.SeaOfNodes.GCM.SCCP.Reachability.Example

-- Positions in `blocks`: 0 left, 1 right, 2 header, 3 latch, 4 exit, 5 dead.
-- `left`/`right`/`header` form the diamond; `header`/`latch` are the
-- backedge; `dead` has no incoming edge in the whole CFG.

example : solve cfg blocks none = true := by decide
example : solve cfg blocks (some ⟨0, by decide⟩) = true := by decide
example : solve cfg blocks (some ⟨1, by decide⟩) = true := by decide
example : solve cfg blocks (some ⟨2, by decide⟩) = true := by decide
example : solve cfg blocks (some ⟨3, by decide⟩) = true := by decide
example : solve cfg blocks (some ⟨4, by decide⟩) = true := by decide
example : solve cfg blocks (some ⟨5, by decide⟩) = false := by decide

-- The positions line up with the intended labels.
example : blocks.get (⟨5, by decide⟩ : Fin blocks.length) = target .dead := by decide

-- Stabilization and leastness apply directly to this concrete instance;
-- both are generic facts, reused here, not reproved.
example : transfer cfg blocks (solve cfg blocks) = solve cfg blocks := solve_fixed
example : IsLeast {x | transfer cfg blocks x = x} (solve cfg blocks) := solve_isLeast

-- The checkable sweep-until-stable loop agrees with the fixed-budget solve.
example :
    Silmaril.Semantics.Dataflow.iterateUntilStable (transferHom cfg blocks)
        ((heightBound blocks).bound + 1) ⊥ = some (solve cfg blocks) :=
  solve_iterateUntilStable

end Silmaril.Proofs.SSA.SeaOfNodes.GCM.SCCP.Reachability.Regression
