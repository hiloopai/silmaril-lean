module

public import Silmaril.SSA.Krishnaswami.Std.EqAx.Thms
public import Silmaril.SSA.Krishnaswami.Conc.EffStd.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolLoopCong7.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/EqPool.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The equality of pools of the standard model
(notes/concurrent/theorems.md (T2); (D12))

* `effSem 𝔸`: the predicates of effects of the standard model.
* `poolEq 𝔸`: the equality of pools of the standard model, an instance of the interface of
  equations (`EqSem.pool`).

That it satisfies the laws, and (T2) for it, are in `Std/EqPoolRoCut.lean`.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

open Ref

variable (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸]

/-- The predicates of effects of the standard model. -/
noncomputable abbrev effSem : EffSem (model 𝔸) :=
  EffSem.std equivariant noInvent Heap.w1 localAct

/-- The equality of pools of the standard model. -/
noncomputable def poolEq : EqSem (thr 𝔸) :=
  EqSem.pool (thr 𝔸) equivariant noInvent Heap.w1 localAct

end Std

end SSA
