module

public import Silmaril.SSA.KrishnaswamiRunTriples.Std.EqPoolRLaws.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Std.EqPool.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/EqPoolR.lean
   Revision aec6fb553e800aebde68380dab7b86ef6da49fba. See docs/ssa/ssa-v2/krishnaswami-run-order.md. -/

@[expose] public section

namespace SSA.RunOrder

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace SC.Std

open _root_.SSA.Std (equivariantD16 localActD16 noInventD16 sigD16)
open _root_.SSA.Designated.SC.Std

open _root_.SSA.RunOrder.Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy}
  {L : LTyR (thr 𝔸).parts Γ k} {r r' : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ}

/-- An equation holds of the equality of pools of the standard model if and only if both sides are
valid, their pools show the same, and each is stuck where the other is. -/
theorem ceqReg_poolEq_iff :
    CEqReg (poolEq 𝔸) L r r' P ↔ CValidReg L r P ∧ CValidReg L r' P ∧ PoolEqAtR r r' P :=
  ceqReg_poolR_iff equivariantD16 noInventD16 Heap.w1 localActD16

/-- An equation of the equality of pools of the standard model is one of the order of four
clauses. -/
theorem ceqReg_pool_of_poolEq (h : CEqReg (poolEq 𝔸) L r r' P) :
    CEqReg (EqSem.pool (thr 𝔸) equivariantD16 noInventD16 Heap.w1 localActD16) L r r' P :=
  ceqReg_pool_of_poolR equivariantD16 noInventD16 Heap.w1 localActD16 h

end SC.Std

end SSA.RunOrder
