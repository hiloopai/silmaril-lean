module

public import Silmaril.SSA.KrishnaswamiDesignations.Std.EqPool.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.EffStd.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.EqPoolR.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.EqPoolGoals.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/EqPool.lean
   Revision aec6fb553e800aebde68380dab7b86ef6da49fba. See docs/ssa/ssa-v2/krishnaswami-run-order.md. -/

@[expose] public section

namespace SSA.RunOrder

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace SC.Std

open _root_.SSA.Std (equivariantD16 localActD16 noInventD16)
open _root_.SSA.Designated.SC.Std

open _root_.SSA.RunOrder.Ref

variable (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸]

/-- **The equality of pools of the standard model**: equality on runs, with the stuck states. -/
noncomputable def poolEq : EqSem (thr 𝔸) :=
  EqSem.poolR (thr 𝔸) equivariantD16 noInventD16 Heap.w1 localActD16

end SC.Std

end SSA.RunOrder
