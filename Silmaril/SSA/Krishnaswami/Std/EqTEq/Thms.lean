module

public import Silmaril.SSA.Krishnaswami.Std.AxAgree.Thms
public import Silmaril.SSA.Krishnaswami.Conc.EqTEqLaw.Thms
public import Silmaril.SSA.Krishnaswami.Std.EqPool.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/EqTEq.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Equality at a type of the standard model satisfies the laws that are not laws of threads
(notes/concurrent/theorems.md (L1), (L3), (G6); (D12))

At the standard model, with its algebra of effects `eff 𝔸`, its predicates of effects `effSem 𝔸`
and the heap equations `ax 𝔸`, equality at a type is an instance of the interface of equations
that has the laws that are not laws of threads and locks.  That an equation derived with these
laws holds of it is `Std/EqTEqEff.lean`.

* `teqEq 𝔸`: equality at a type of the standard model, as an instance of the interface of
  equations (`EqSem.ofTEq`).  The formulas of the standard model are precise (`thr_precise`).
* `teqAt_ax`: the two sides of a heap equation, if valid, are equal at the type.
* `sat_teqEq_inner`: `teqEq 𝔸` satisfies the laws that are not laws of threads and locks, with
  the heap equations as its axioms.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable (𝔸) in
/-- Equality at a type of the standard model. -/
noncomputable def teqEq : EqSem (thr 𝔸) :=
  EqSem.ofTEq (thr 𝔸) equivariant noInvent Heap.w1 (locksPrecise_of_precise thr_precise)

/-- The heap equations, for equality at a type: the two sides of an instance of a heap rule, if
valid, are equal at the type at each part of the precondition. -/
theorem teqAt_ax {Γ : Ctx sig} {k : sig.LTy} {L : LTyR (thr 𝔸).parts Γ k}
    {s s' : CTm (thr 𝔸) Γ k .reg} {P : CAssn (thr 𝔸) Γ} (h : ax 𝔸 L s s' P)
    (hv : CValidReg L s P) (hv' : CValidReg L s' P) : TEqAt L s s' P :=
  (agreeAt_ax h).teqAt equivariant noInvent Heap.w1 (locksPrecise_of_precise thr_precise) hv hv'

/-- **Equality at a type of the standard model satisfies the laws that are not laws of threads
and locks**, with the heap equations as its axioms. -/
theorem sat_teqEq_inner : (teqEq 𝔸).Sat (effSem 𝔸) (eff 𝔸) (ax 𝔸) false :=
  sat_ofTEq_inner equivariant noInvent Heap.w1 localAct (locksPrecise_of_precise thr_precise) w2
    fun h hv hv' => teqAt_ax h hv hv'

end Std

end SSA
