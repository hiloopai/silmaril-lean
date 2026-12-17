module

public import Silmaril.SSA.KrishnaswamiStageOps.Std.LePool.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.Le.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Std.EqPoolThr.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/LePool.lean
   Revision aec6fb553e800aebde68380dab7b86ef6da49fba. See docs/ssa/ssa-v2/krishnaswami-run-order.md. -/

@[expose] public section

namespace SSA.RunOrder

open _root_.SSA.Ref (CRuleD16)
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

/-- **Refinement, in the equality of pools of the standard model, is the order on runs.** -/
theorem ceqReg_poolEq_le_iff :
    CEqReg (poolEq 𝔸) L (CTm.choice r r') r' P ↔
      CValidReg L r P ∧ CValidReg L r' P ∧ PoolLeAtR r r' P :=
  ceqReg_poolR_le_iff equivariantD16 noInventD16 Heap.w1 not_blocked localActD16

/-- The same, with `Pool.LeRet`. -/
theorem ceqReg_poolEq_le_iff' :
    CEqReg (poolEq 𝔸) L (CTm.choice r r') r' P ↔
      CValidReg L r P ∧ CValidReg L r' P ∧
        ∀ γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
          Pool.LeRet (model 𝔸).Mt (thr 𝔸).sem D (r.den γ) (r'.den γ) q.1 :=
  ceqReg_poolR_le_iff' equivariantD16 noInventD16 Heap.w1 not_blocked localActD16

/-- **In the equality of pools of the standard model, `r = r'` if and only if `r ≤ r'` and
`r' ≤ r`.** -/
theorem ceqReg_poolEq_iff_le :
    CEqReg (poolEq 𝔸) L r r' P ↔
      CEqReg (poolEq 𝔸) L (CTm.choice r r') r' P ∧ CEqReg (poolEq 𝔸) L (CTm.choice r' r) r P :=
  ceqReg_poolR_iff_le equivariantD16 noInventD16 Heap.w1 not_blocked localActD16

variable {R : Bool → CRuleD16 → Prop}

/-- **A derived `r ≤ r'`, with the laws of threads and locks, on runs**: `r` and `r'` are valid,
and `r` is below `r'` on runs at each part of the precondition.  The hypotheses are those of (T2)
(`CEq.sound_std`). -/
theorem CLe.poolLeAtR_std (hDet : R true .det → (poolEq 𝔸).DetSound (effSem 𝔸))
    (hU : R true .fixUnif → (poolEq 𝔸).Unif)
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (CJudg.le true L r r' P)) :
    CValidReg L r P ∧ CValidReg L r' P ∧ PoolLeAtR r r' P :=
  ceqReg_poolEq_le_iff.1 (CEq.sound_std hDet hU (j := .reg L (CTm.choice r r') r' P) h)

/-- **A derived `r ≤ r'`, with no law of threads and locks, on runs**: `r` and `r'` are valid, and
`r` is below `r'` on runs at each part of the precondition.  There is no hypothesis. -/
theorem CLe.poolLeAtR_std_inner
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (CJudg.le false L r r' P)) :
    CValidReg L r P ∧ CValidReg L r' P ∧ PoolLeAtR r r' P :=
  ceqReg_poolEq_le_iff.1 (CEq.sound_std_inner (j := .reg L (CTm.choice r r') r' P) h)

/-- **A derived `r ≤ r'`, with the laws of threads and locks**: `r` and `r'` are valid, and `r`
is below `r'` as pools at each part of the precondition, in the order of four clauses.  The
hypotheses are those of (T2) (`CEq.sound_std`). -/
theorem CLe.poolLeAt_std (hDet : R true .det → (poolEq 𝔸).DetSound (effSem 𝔸))
    (hU : R true .fixUnif → (poolEq 𝔸).Unif)
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (CJudg.le true L r r' P)) :
    CValidReg L r P ∧ CValidReg L r' P ∧ PoolLeAt r r' P := by
  obtain ⟨hv, hv', hp⟩ := CLe.poolLeAtR_std hDet hU h
  exact ⟨hv, hv', hp.poolLeAt⟩

/-- **A derived `r ≤ r'`, with no law of threads and locks**: `r` and `r'` are valid, and `r` is
below `r'` as pools at each part of the precondition, in the order of four clauses.  There is no
hypothesis. -/
theorem CLe.poolLeAt_std_inner
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (CJudg.le false L r r' P)) :
    CValidReg L r P ∧ CValidReg L r' P ∧ PoolLeAt r r' P := by
  obtain ⟨hv, hv', hp⟩ := CLe.poolLeAtR_std_inner h
  exact ⟨hv, hv', hp.poolLeAt⟩

end SC.Std

end SSA.RunOrder
