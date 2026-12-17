module

public import Silmaril.SSA.KrishnaswamiErasure.Thread.PoolLeRLoop.Thms
public import Silmaril.SSA.RunCong.Bind.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.Thread.PoolValidLoop.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolBridgeFin.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLeRLoopRuns.lean
   Revision 19b93989c0e5fa834f9d6f55e99d1fc3b8feda3f.
   See docs/ssa/ssa-v2/comparisons/run-cong-interface.md. -/

/-! The loop comparison uses the existing pool predicates.
This leaf stays independent of the infinite-run proof and the SC instance. -/
