module

public import Silmaril.SSA.KrishnaswamiDesignations.Std.EqTEq.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.EqTEqLaw.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Std.Eff.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/EqTEq.lean
   Revision ff77e9047eafd3ef8dc127ac841d28152639861d. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.Vff77e904

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated.SC
open _root_.SSA.Vff77e904.Ref
open _root_.SSA.Designated.SC.Std
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace SC.Std

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- **Equality at a type of the standard model satisfies the laws that are not laws of threads
and locks**, with the heap equations as its axioms. -/
theorem sat_teqEq_inner : SC.EqSem.Sat (teqEq 𝔸) (effSem 𝔸) (eff 𝔸) (ax 𝔸) false :=
  sat_ofTEq_inner SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16
    fun h hv hv' => teqAt_ax h hv hv'

end SC.Std

end SSA.Vff77e904
