module

public import Silmaril.SSA.KrishnaswamiStartedTotal.Thread.PoolLocalEnds.Thms
public import Silmaril.SSA.KrishnaswamiStartedTotal.Conc.TotClEnd.Thms
public import Silmaril.SSA.KrishnaswamiStartedTotal.Conc.TotClSafety.Thms
public import Silmaril.SSA.KrishnaswamiStartedTotal.Conc.TotClRo.Thms
public import Silmaril.SSA.KrishnaswamiStartedTotal.Compatibility.Thms

/-!
**Neel Krishnaswami**’s guarded hereditary SC total semantics and read-only inference.
In G1 the exit ignores the lockset and the rule can frame the obligation token.
Silmaril’s [fork/join client](../../../tests/ssa/started-total/ForkJoin.lean)
uses a pointwise proof for the stronger exit that includes `obs(⊤, ∅)`.
See the [version guide](../../../docs/ssa/ssa-v2/krishnaswami-started-total.md)
and the [SSA notice](../../../NOTICES/KrishnaswamiSSA/README.md).
-/
