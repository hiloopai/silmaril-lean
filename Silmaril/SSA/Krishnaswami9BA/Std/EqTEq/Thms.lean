module

public import Silmaril.SSA.KrishnaswamiDec16.Std.EqTEq.Thms
public import Silmaril.SSA.Krishnaswami9BA.Std.AxAgree.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.EqTEqLaw.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.EffStd.Thms
public import Silmaril.SSA.Krishnaswami9BA.Std.EqAx.Thms
public import Silmaril.SSA.Krishnaswami9BA.Thread.PoolLoopCong7.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/EqTEq.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- The heap equations, for equality at a type: the two sides of an instance of a heap rule, if
valid, are equal at the type at each part of the precondition. -/
theorem teqAt_ax9BA {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy} {L : LTyRD16 (thrD16 𝔸).parts Γ k}
    {s s' : CTm9BA (thrD16 𝔸) Γ ξ k .reg} {P : CAssnD16 (thrD16 𝔸) Γ} (h : ax9BA 𝔸 L s s' P)
    (hv : CValidReg9BA L s P) (hv' : CValidReg9BA L s' P) : TEqAt9BA L s s' P :=
  (agreeAt_ax9BA h).teqAt equivariantD16 noInventD16 Heap.w1 hv hv'

/-- **Equality at a type of the standard model satisfies the laws that are not laws of threads
and locks**, with the heap equations as its axioms. -/
theorem sat_teqEq_inner9BA : (teqEqD16 𝔸).Sat9BA (effSemD16 𝔸) (eff9BA 𝔸) (ax9BA 𝔸) false :=
  sat_ofTEq_inner9BA equivariantD16 noInventD16 Heap.w1 localActD16
    fun h hv hv' => teqAt_ax9BA h hv hv'

end Std

end SSA
