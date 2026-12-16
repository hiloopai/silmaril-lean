module

public import Silmaril.SSA.KrishnaswamiDesignations.Std.LePool.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.Le.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Std.EqPoolThr.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/LePool.lean
   Revision db2bf41d12833a510b8ee1587ae99ffde24d850b. See docs/ssa/ssa-v2/krishnaswami-op-specs.md. -/

@[expose] public section

namespace SSA.Specified

open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace SC.Std

open _root_.SSA.Std (equivariantD16 localActD16 noInventD16 sigD16)
open _root_.SSA.Designated.SC.Std

open _root_.SSA.Specified.Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy}
  {L : LTyR (thr 𝔸).parts Γ k} {r r' : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ}

variable {R : Bool → CRuleD16 → Prop}

/-- **A derived `r ≤ r'`, with the laws of threads and locks**: `r` and `r'` are valid, and `r`
is below `r'` as pools at each part of the precondition.  The hypotheses are those of (T2)
(`CEq.poolEqAt_std`). -/
theorem CLe.poolLeAt_std (hDet : R true .det → (poolEq 𝔸).DetSound (effSem 𝔸))
    (hU : R true .fixUnif → (poolEq 𝔸).Unif)
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (CJudg.le true L r r' P)) :
    CValidReg L r P ∧ CValidReg L r' P ∧ PoolLeAt r r' P :=
  ceqReg_poolEq_le_iff.1
    ((ceqReg_pool_iff equivariantD16 noInventD16 Heap.w1 localActD16).2 (CEq.poolEqAt_std hDet hU h))

/-- **A derived `r ≤ r'`, with no law of threads and locks**: `r` and `r'` are valid, and `r` is
below `r'` as pools at each part of the precondition.  There is no hypothesis. -/
theorem CLe.poolLeAt_std_inner
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (CJudg.le false L r r' P)) :
    CValidReg L r P ∧ CValidReg L r' P ∧ PoolLeAt r r' P :=
  ceqReg_poolEq_le_iff.1
    ((ceqReg_pool_iff equivariantD16 noInventD16 Heap.w1 localActD16).2 (CEq.poolEqAt_std_inner h))

end SC.Std

end SSA.Specified
