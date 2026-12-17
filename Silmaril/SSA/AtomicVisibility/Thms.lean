module

public import Silmaril.SSA.AtomicVisibility.Runs.Thms
public import Silmaril.SSA.AtomicVisibility.Example.Thms
public import Silmaril.SSA.AtomicVisibility.Unlock.Thms
public import Silmaril.SSA.AtomicVisibility.Guarded.Thms
public import Silmaril.SSA.AtomicVisibility.Mixed.Thms
public import Silmaril.SSA.AtomicVisibility.HalfUnlock.Thms

/-!
# Prior atomic visibility in Neel Krishnaswami's *ssa-v2*

`SSA.AtomicVisibility` proves (RA-V) for initialized runs of the
protocol world. `Example` splits and recovers a token through fork and
join. The §7.1 unlock theorems cover fractional owners, including
the stage with ghost actions. See `docs/ssa/ssa-v2/comparisons/atomic-visibility.md`
and `docs/ssa/ssa-v2/comparisons/guard-transfer.md`.
-/
