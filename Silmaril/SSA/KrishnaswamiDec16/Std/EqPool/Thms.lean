module

public import Silmaril.SSA.KrishnaswamiRevised.Std.EqPool.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Std.EqAx.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.EffStd.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolLoopCong7.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/EqPool.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

open Ref

variable (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸]

/-- The predicates of effects of the standard model. -/
noncomputable abbrev effSemD16 : EffSemD16 (modelD16 𝔸) :=
  EffSemD16.std equivariantD16 noInventD16 Heap.w1 localActD16

/-- The equality of pools of the standard model. -/
noncomputable def poolEqD16 : EqSemD16 (thrD16 𝔸) :=
  EqSemD16.pool (thrD16 𝔸) equivariantD16 noInventD16 Heap.w1 localActD16

end Std

end SSA
