module

public import Silmaril.SSA.Krishnaswami9BA.Std.EqTEq.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.AssnLaws.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.EqPoolLaw.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.EqTEqLaw.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Std.Eff.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Thread.PoolLoopCong7.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/EqTEq.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- **Equality at a type of the standard model satisfies the laws that are not laws of threads
and locks**, with the heap equations as its axioms. -/
theorem Graded.sat_teqEq_inner : (teqEqD16 𝔸).SatGraded (effSemD16 𝔸) (Graded.eff 𝔸) (ax9BA 𝔸) false :=
  Graded.sat_ofTEq_inner equivariantD16 noInventD16 Heap.w1 localActD16
    fun h hv hv' => teqAt_ax9BA h hv hv'

end Std

end SSA
