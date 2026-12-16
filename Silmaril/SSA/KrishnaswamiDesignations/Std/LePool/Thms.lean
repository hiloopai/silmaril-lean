module

public import Silmaril.SSA.KrishnaswamiValidity.Std.LePool.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.Le.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.LePool.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Std.EqPoolThr.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/LePool.lean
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

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy}
  {L : LTyR (thr 𝔸).parts Γ k} {r r' : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ}

/-- **Refinement, in the equality of pools of the standard model, is the order of pools.** -/
theorem ceqReg_poolEq_le_iff :
    CEqReg (poolEq 𝔸) L (CTm.choice r r') r' P ↔
      CValidReg L r P ∧ CValidReg L r' P ∧ PoolLeAt r r' P :=
  ceqReg_pool_le_iff equivariantD16 noInventD16 Heap.w1 localActD16

/-- The same, with `Pool.Le`. -/
theorem ceqReg_poolEq_le_iff' :
    CEqReg (poolEq 𝔸) L (CTm.choice r r') r' P ↔
      CValidReg L r P ∧ CValidReg L r' P ∧
        ∀ γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
          Pool.LeRev (model 𝔸).Mt (thr 𝔸).sem D (r.den γ) (r'.den γ) q.1 :=
  ceqReg_pool_le_iff' equivariantD16 noInventD16 Heap.w1 localActD16

/-- **In the equality of pools of the standard model, `r = r'` if and only if `r ≤ r'` and
`r' ≤ r`.** -/
theorem ceqReg_poolEq_iff_le :
    CEqReg (poolEq 𝔸) L r r' P ↔
      CEqReg (poolEq 𝔸) L (CTm.choice r r') r' P ∧ CEqReg (poolEq 𝔸) L (CTm.choice r' r) r P :=
  ceqReg_pool_iff_le equivariantD16 noInventD16 Heap.w1 localActD16

variable {R : Bool → CRuleD16 → Prop}

/-- **A derived `r ≤ r'`, with the laws of threads and locks**: `r` and `r'` are valid, and `r`
is below `r'` as pools at each part of the precondition.  The hypotheses are those of (T2)
(`CEq.poolEqAt_std`). -/
theorem CLe.poolLeAt_std (hDet : R true .det → (poolEq 𝔸).DetSound (effSem 𝔸))
    (hU : R true .fixUnif → (poolEq 𝔸).Unif)
    (h : CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) R (CJudg.le true L r r' P)) :
    CValidReg L r P ∧ CValidReg L r' P ∧ PoolLeAt r r' P :=
  ceqReg_poolEq_le_iff.1
    ((Ref.ceqReg_pool_iff equivariantD16 noInventD16 Heap.w1 localActD16).2 (CEq.poolEqAt_std hDet hU h))

/-- **A derived `r ≤ r'`, with no law of threads and locks**: `r` and `r'` are valid, and `r` is
below `r'` as pools at each part of the precondition.  There is no hypothesis. -/
theorem CLe.poolLeAt_std_inner
    (h : CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) R (CJudg.le false L r r' P)) :
    CValidReg L r P ∧ CValidReg L r' P ∧ PoolLeAt r r' P :=
  ceqReg_poolEq_le_iff.1
    ((Ref.ceqReg_pool_iff equivariantD16 noInventD16 Heap.w1 localActD16).2 (CEq.poolEqAt_std_inner h))

end SC.Std

end SSA.Designated
