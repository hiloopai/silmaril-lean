module

public import Silmaril.SSA.KrishnaswamiDec16.Std.EqPool.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.Conc.EffStd.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.Std.EqAx.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.Thread.PoolLoopCong7.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/EqPool.lean
   Revision 899e2461a94d6d3108c5cbcc73d59fafacb5d69e. See docs/ssa/ssa-v2/krishnaswami-guarded.md. -/

@[expose] public section

namespace SSA.Guarded

open _root_.SSA.Ref

open SC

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

end SSA.Guarded
