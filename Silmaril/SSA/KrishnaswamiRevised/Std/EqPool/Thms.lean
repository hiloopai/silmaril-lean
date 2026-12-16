module

public import Silmaril.SSA.Krishnaswami.Std.EqPool.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Std.EqAx.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.EffStd.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolLoopCong7.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/EqPool.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

open Ref

variable (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸]

/-- The equality of pools of the standard model. -/
noncomputable def poolEqRev : EqSemRev (thr 𝔸) :=
  EqSemRev.pool (thr 𝔸) equivariant noInvent Heap.w1 localAct

end Std

end SSA
