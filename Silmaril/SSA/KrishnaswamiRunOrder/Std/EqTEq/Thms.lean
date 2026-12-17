module

public import Silmaril.SSA.KrishnaswamiDesignations.Std.EqTEq.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.EqTEqLaw.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Std.EqPool.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/EqTEq.lean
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

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- **Equality at a type of the standard model satisfies the laws that are not laws of threads
and locks**, with the heap equations as its axioms. -/
theorem sat_teqEq_inner : (teqEq 𝔸).SatRun (effSem 𝔸) (eff 𝔸) (ax 𝔸) false :=
  sat_ofTEq_inner equivariantD16 noInventD16 Heap.w1 localActD16
    fun h hv hv' => teqAt_ax h hv hv'

end SC.Std

end SSA.RunOrder
