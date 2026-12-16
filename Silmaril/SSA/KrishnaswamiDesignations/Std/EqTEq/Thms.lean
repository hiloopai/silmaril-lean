module

public import Silmaril.SSA.KrishnaswamiValidity.Std.EqTEq.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqTEqLaw.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Std.EqPool.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/EqTEq.lean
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

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable (𝔸) in
/-- Equality at a type of the standard model. -/
noncomputable def teqEq : EqSem (thr 𝔸) :=
  EqSem.ofTEq (thr 𝔸) equivariantD16 noInventD16 Heap.w1

/-- The heap equations, for equality at a type: the two sides of an instance of a heap rule, if
valid, are equal at the type at each part of the precondition. -/
theorem teqAt_ax {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy} {L : LTyR (thr 𝔸).parts Γ k}
    {s s' : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ} (h : ax 𝔸 L s s' P)
    (hv : CValidReg L s P) (hv' : CValidReg L s' P) : TEqAt L s s' P :=
  (agreeAt_ax h).teqAt equivariantD16 noInventD16 Heap.w1 hv hv'

/-- **Equality at a type of the standard model satisfies the laws that are not laws of threads
and locks**, with the heap equations as its axioms. -/
theorem sat_teqEq_inner : (teqEq 𝔸).Sat (effSem 𝔸) (eff 𝔸) (ax 𝔸) false :=
  sat_ofTEq_inner equivariantD16 noInventD16 Heap.w1 localActD16
    fun h hv hv' => teqAt_ax h hv hv'

end SC.Std

end SSA.Designated
