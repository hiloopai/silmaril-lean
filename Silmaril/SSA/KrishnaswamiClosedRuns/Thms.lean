module

public import Silmaril.SSA.KrishnaswamiClosedRuns.Conc.Thms
public import Silmaril.SSA.KrishnaswamiClosedRuns.Std.EqPoolHolesRuns.Thms

/-!
# Neel Krishnaswami's SC contextual equality on runs

This import collects the *ssa-v2* increment at
`990f4482dfe327f5a27021e26ae4f34469b577f9`, including the six additions to
`lean/SSA/SC.lean`. In `SSA.V4b3f8f5b.SC`, `CEqRegRuns.ctxEqRuns` uses
an open pool equation. `Std.CEq.ctxEqR_std_order_laws` uses a standard
derivation with checks for the enabled rules.

For the versioned hypotheses and the independent corollaries for arbitrary
standard derivations, see the [proof index](../../../docs/ssa/ssa-v2/comparisons/krishnaswami-closed-order.md).
The general `Conc.Thms` import keeps the SC import guard.
-/
