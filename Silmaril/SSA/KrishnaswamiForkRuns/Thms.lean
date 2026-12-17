module

public import Silmaril.SSA.KrishnaswamiForkRuns.Thread.PoolLawForkRuns.Thms
public import Silmaril.SSA.KrishnaswamiForkRuns.Thread.PoolLawForkFirstR.Thms
public import Silmaril.SSA.KrishnaswamiForkRuns.Thread.PoolLawForkPastR.Thms
public import Silmaril.SSA.KrishnaswamiForkRuns.Thread.PoolValidFirst.Thms
public import Silmaril.SSA.KrishnaswamiForkRuns.Std.EffOrderForkRuns.Thms

/-!
# Neel Krishnaswami’s SC fork laws on valid runs

`SSA.SC.Pool.EquivR.fork_fork_runs` swaps successive forks at any indexed stop post.
At the empty stop post, `fork_join_runs` inlines a child, `fork_first_runs` serializes
a local child and `fork_past_runs` delays a fork across a local parent prefix.

The [concurrent and standard laws](../../../docs/ssa/ssa-v2/comparisons/krishnaswami-fork-assembly.md)
include `SSA.V4b3f8f5b.SC.Std.satOrder_std_laws` and guarded standard soundness.

See the guides to [two forks](../../../docs/ssa/ssa-v2/comparisons/krishnaswami-fork-runs.md)
and [fork scheduling](../../../docs/ssa/ssa-v2/comparisons/krishnaswami-fork-scheduling.md)
for the premises, versions and clients.
-/
