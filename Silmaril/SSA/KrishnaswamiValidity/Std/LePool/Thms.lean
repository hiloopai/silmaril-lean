module

public import Silmaril.SSA.Krishnaswami9BA.Std.LePool.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.Le.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Std.EqPoolThr.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/LePool.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy}
  {L : LTyRD16 (thrD16 𝔸).parts Γ k} {r r' : CTm9BA (thrD16 𝔸) Γ ξ k .reg} {P : CAssnD16 (thrD16 𝔸) Γ}

variable {R : Bool → CRuleD16 → Prop}

/-- **A derived `r ≤ r'`, with the laws of threads and locks**: `r` and `r'` are valid, and `r`
is below `r'` as pools at each part of the precondition.  The hypotheses are those of (T2)
(`CEq.poolEqAt_std`). -/
theorem Graded.CLe.poolLeAt_std (hDet : R true .det → (poolEqD16 𝔸).DetSound9BA (effSemD16 𝔸))
    (hU : R true .fixUnif → (poolEqD16 𝔸).Unif)
    (h : Graded.CDerOn (specsD16 𝔸) (Graded.eff 𝔸) (ax9BA 𝔸) R (Graded.CJudg.le true L r r' P)) :
    CValidReg9BA L r P ∧ CValidReg9BA L r' P ∧ PoolLeAt r r' P :=
  ceqReg_poolEq_le_iff.1
    ((ceqReg_pool_iff9BA equivariantD16 noInventD16 Heap.w1 localActD16).2 (Graded.CEq.poolEqAt_std hDet hU h))

/-- **A derived `r ≤ r'`, with no law of threads and locks**: `r` and `r'` are valid, and `r` is
below `r'` as pools at each part of the precondition.  There is no hypothesis. -/
theorem Graded.CLe.poolLeAt_std_inner
    (h : Graded.CDerOn (specsD16 𝔸) (Graded.eff 𝔸) (ax9BA 𝔸) R (Graded.CJudg.le false L r r' P)) :
    CValidReg9BA L r P ∧ CValidReg9BA L r' P ∧ PoolLeAt r r' P :=
  ceqReg_poolEq_le_iff.1
    ((ceqReg_pool_iff9BA equivariantD16 noInventD16 Heap.w1 localActD16).2 (Graded.CEq.poolEqAt_std_inner h))

end Std

end SSA
