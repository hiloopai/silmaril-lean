module

public import Silmaril.SSA.KrishnaswamiDec16.Std.EqPool.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EffStd.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Std.EqAx.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Thread.PoolLoopCong7.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/EqPool.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace SC.Std

open _root_.SSA.Std

open Ref

variable (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸]

/-- The predicates of effects of the standard model. -/
noncomputable abbrev effSem : EffSem (model 𝔸) :=
  EffSem.std equivariantD16 noInventD16 Heap.w1 localActD16

/-- The equality of pools of the standard model. -/
noncomputable def poolEq : EqSem (thr 𝔸) :=
  EqSem.pool (thr 𝔸) equivariantD16 noInventD16 Heap.w1 localActD16

end SC.Std

end SSA.Designated
