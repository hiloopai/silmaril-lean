module

public import Silmaril.SSA.Krishnaswami4e6bef02.Thms
public import Silmaril.SSA.KrishnaswamiFreeShown.Thms
public import Silmaril.SSA.KrishnaswamiForwardStep.Thms
public import Silmaril.SSA.KrishnaswamiForwardHeap.Thms
public import Silmaril.SSA.KrishnaswamiStageInvariant.Thms
public import Silmaril.SSA.KrishnaswamiFwdEnvRest.Thms
public import Silmaril.SSA.KrishnaswamiFwdEnvRest.Comparison.Thms
public import Silmaril.SSA.KrishnaswamiForwardNames.Thms
public import Silmaril.SSA.KrishnaswamiForwardThreads.Thms
public import Silmaril.SSA.KrishnaswamiSplitS3.Thms
public import Silmaril.SSA.KrishnaswamiSplitTransitions.Thms

/-!
# Neel Krishnaswami's SSA-v2 through `f590ad4c`

Use `SSA.Vf590ad4c.SC.Pool` for the split forward relation and the
guarded step and continuation theorems. The earlier relations keep
their own names. For example, `FwdAt.iff_previous` characterizes when
a state related at `3d458426` satisfies the new strong relation.

Silmaril supplies that comparison and the historical fork and join
examples in `KrishnaswamiFwdEnvRest.Comparison`. The separate
`StageLink` development has its own import.

The [edition guide](../../../docs/ssa/ssa-v2/krishnaswami-f590ad4c.md)
lists the intervening revisions and the outstanding move and run hypotheses.
-/
