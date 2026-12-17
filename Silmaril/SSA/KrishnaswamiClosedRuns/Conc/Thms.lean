module

public import Silmaril.SSA.KrishnaswamiClosedRuns.Conc.DetOrder.Thms
public import Silmaril.SSA.KrishnaswamiClosedRuns.Conc.EffOrderGen.Thms
public import Silmaril.SSA.KrishnaswamiClosedRuns.Conc.EqPoolHolesRuns.Thms

/-!
# Closed runs for a general SC machine

These are the thread and concurrent results in Neel Krishnaswami's *ssa-v2*
increment at `990f4482dfe327f5a27021e26ae4f34469b577f9`.
This import retains the boundary check from `lean/SSA/SC.lean`.
Use `Silmaril.SSA.KrishnaswamiClosedRuns.Thms` for the standard heap as well.
-/

assert_not_exists SSA.RAV.Over SSA.RA.View
