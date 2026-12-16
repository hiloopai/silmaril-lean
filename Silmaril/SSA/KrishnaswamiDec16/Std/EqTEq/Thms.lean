module

public import Silmaril.SSA.KrishnaswamiRevised.Std.EqTEq.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Std.AxAgree.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqTEqLaw.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Std.EqPool.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/EqTEq.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable (𝔸) in
/-- Equality at a type of the standard model. -/
noncomputable def teqEqD16 : EqSemD16 (thrD16 𝔸) :=
  EqSemD16.ofTEq (thrD16 𝔸) equivariantD16 noInventD16 Heap.w1

/-- The heap equations, for equality at a type: the two sides of an instance of a heap rule, if
valid, are equal at the type at each part of the precondition. -/
theorem teqAt_axD16 {Γ : Ctx sigD16} {k : sigD16.LTy} {L : LTyRD16 (thrD16 𝔸).parts Γ k}
    {s s' : CTmD16 (thrD16 𝔸) Γ k .reg} {P : CAssnD16 (thrD16 𝔸) Γ} (h : axD16 𝔸 L s s' P)
    (hv : CValidRegD16 L s P) (hv' : CValidRegD16 L s' P) : TEqAtD16 L s s' P :=
  (agreeAt_axD16 h).teqAt equivariantD16 noInventD16 Heap.w1 hv hv'

/-- **Equality at a type of the standard model satisfies the laws that are not laws of threads
and locks**, with the heap equations as its axioms. -/
theorem sat_teqEq_innerD16 : (teqEqD16 𝔸).Sat (effSemD16 𝔸) (effD16 𝔸) (axD16 𝔸) false :=
  sat_ofTEq_innerD16 equivariantD16 noInventD16 Heap.w1 localActD16
    fun h hv hv' => teqAt_axD16 h hv hv'

end Std

end SSA
