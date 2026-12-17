module

public import Silmaril.SSA.Refinement.Uniform.Labels.Thms
public import Silmaril.SSA.KrishnaswamiFixUnifRuns.Thread.PoolUnifEqRuns.Thms
public import Silmaril.SSA.KrishnaswamiPoolContexts.Thread.PoolUnifEqR.Thms
public import Silmaril.SSA.KrishnaswamiPoolOrders.Compatibility.Orders.Thms

/-!
# Two SC orders for the same history model

For **Neel Krishnaswami**'s *ssa-v2*, `notes/concurrent/refinement.md`,
“`Unif` at the pool” at `8f748f171b5da6d8445bcfbf3fd90d1a9a075193`.
See `NOTICES/KrishnaswamiSSA` and
`docs/ssa/ssa-v2/comparisons/history-uniformity.md`.
-/

@[expose] public section

namespace SSA.Refinement.Uniform.HistoryRuns
open Nom Pool
open scoped ProdAlg PoolTraces.Uniformity

/-- All five run observations, with the original safety triples (S). -/
noncomputable abbrev stageOne := PoolOrders.SC.EqSem.pool thr equivariant noInvent w1 localAct

/-- The same observations, with triples expressed by validity on runs (R). -/
noncomputable abbrev onRuns := SC.EqSemRuns.pool thr equivariant noInvent w1 localAct

/-- The writer has issued two tickets. Beside ticket 1 put ticket 0 at
key `a`, the writer, and a reader at prefix 1 or 2. -/
def linkFrame (a prev : ℤ) (checkBoth : Bool) : World :=
  ⟨(FMap.single a ⟨(0, .inr prev)⟩, ⟨3⟩, ⟨if checkBoth then 2 else 1⟩),
    .inr (by cases checkBoth <;> simp),
    fun k b i x y _ => PoolTraces.Uniformity.validSingle a (0, .inr prev) k b i x y⟩

end SSA.Refinement.Uniform.HistoryRuns
