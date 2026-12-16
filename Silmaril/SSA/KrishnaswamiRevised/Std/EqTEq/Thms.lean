module

public import Silmaril.SSA.Krishnaswami.Std.EqTEq.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Std.AxAgree.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqTEqLaw.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Std.EqPool.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/EqTEq.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable (𝔸) in
/-- Equality at a type of the standard model. -/
noncomputable def teqEqRev : EqSemRev (thr 𝔸) :=
  EqSemRev.ofTEq (thr 𝔸) equivariant noInvent Heap.w1

/-- The heap equations, for equality at a type: the two sides of an instance of a heap rule, if
valid, are equal at the type at each part of the precondition. -/
theorem teqAt_axRev {Γ : Ctx sig} {k : sig.LTy} {L : LTyR (thr 𝔸).parts Γ k}
    {s s' : CTm (thr 𝔸) Γ k .reg} {P : CAssn (thr 𝔸) Γ} (h : ax 𝔸 L s s' P)
    (hv : CValidRegRev L s P) (hv' : CValidRegRev L s' P) : TEqAtRev L s s' P :=
  (agreeAt_axRev h).teqAt equivariant noInvent Heap.w1 hv hv'

/-- **Equality at a type of the standard model satisfies the laws that are not laws of threads
and locks**, with the heap equations as its axioms. -/
theorem sat_teqEq_innerRev : (teqEqRev 𝔸).Sat (effSem 𝔸) (effRev 𝔸) (ax 𝔸) false :=
  sat_ofTEq_innerRev equivariant noInvent Heap.w1 localAct w2
    fun h hv hv' => teqAt_axRev h hv hv'

end Std

end SSA
