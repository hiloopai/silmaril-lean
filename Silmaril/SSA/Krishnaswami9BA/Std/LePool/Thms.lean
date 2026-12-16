module

public import Silmaril.SSA.Krishnaswami9BA.Conc.Le.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.LePool.Thms
public import Silmaril.SSA.Krishnaswami9BA.Std.EqPoolThr.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/LePool.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

/-!
# Refinement at the standard model is the order of pools
(notes/concurrent/equations.md 4.11, "Refinement", (a))

`Conc/LePool.lean` at the standard model, whose equality of pools is `Std.poolEq`.

* `Std.ceqReg_poolEq_le_iff`: **`r ⊕ r' = r'` holds of the equality of pools of the standard
  model if and only if `r` and `r'` are valid and `r` is below `r'` as pools** (`PoolLeAt`), at
  each part of the precondition.  `Std.ceqReg_poolEq_le_iff'`: the same with `Pool.Le`.
* `Std.ceqReg_poolEq_iff_le`: `r = r'` if and only if `r ≤ r'` and `r' ≤ r`.
* `Std.CLe.poolLeAt_std`, `Std.CLe.poolLeAt_std_inner`: a derived `r ≤ r'` (`CJudg.le`,
  `Conc/Le.lean`), with the laws of threads and locks or without them: `r` and `r'` are valid
  and `r` is below `r'` as pools.  It is (T2) (`CEq.poolEqAt_std`, `CEq.poolEqAt_std_inner`)
  and the first theorem.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy}
  {L : LTyRD16 (thrD16 𝔸).parts Γ k} {r r' : CTm9BA (thrD16 𝔸) Γ ξ k .reg} {P : CAssnD16 (thrD16 𝔸) Γ}

/-- **Refinement, in the equality of pools of the standard model, is the order of pools.** -/
theorem ceqReg_poolEq_le_iff :
    CEqReg9BA (poolEqD16 𝔸) L (CTm9BA.choice r r') r' P ↔
      CValidReg9BA L r P ∧ CValidReg9BA L r' P ∧ PoolLeAt r r' P :=
  ceqReg_pool_le_iff equivariantD16 noInventD16 Heap.w1 localActD16

/-- The same, with `Pool.Le`. -/
theorem ceqReg_poolEq_le_iff' :
    CEqReg9BA (poolEqD16 𝔸) L (CTm9BA.choice r r') r' P ↔
      CValidReg9BA L r P ∧ CValidReg9BA L r' P ∧
        ∀ γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
          Pool.LeRev (modelD16 𝔸).Mt (thrD16 𝔸).sem D (r.den γ) (r'.den γ) q.1 :=
  ceqReg_pool_le_iff' equivariantD16 noInventD16 Heap.w1 localActD16

/-- **In the equality of pools of the standard model, `r = r'` if and only if `r ≤ r'` and
`r' ≤ r`.** -/
theorem ceqReg_poolEq_iff_le :
    CEqReg9BA (poolEqD16 𝔸) L r r' P ↔
      CEqReg9BA (poolEqD16 𝔸) L (CTm9BA.choice r r') r' P ∧ CEqReg9BA (poolEqD16 𝔸) L (CTm9BA.choice r' r) r P :=
  ceqReg_pool_iff_le equivariantD16 noInventD16 Heap.w1 localActD16

variable {R : Bool → CRuleD16 → Prop}

/-- **A derived `r ≤ r'`, with the laws of threads and locks**: `r` and `r'` are valid, and `r`
is below `r'` as pools at each part of the precondition.  The hypotheses are those of (T2)
(`CEq.poolEqAt_std`). -/
theorem CLe.poolLeAt_std (hDet : R true .det → (poolEqD16 𝔸).DetSound9BA (effSemD16 𝔸))
    (hU : R true .fixUnif → (poolEqD16 𝔸).Unif)
    (h : CDerOn9BA (specsD16 𝔸) (eff9BA 𝔸) (ax9BA 𝔸) R (CJudg9BA.le true L r r' P)) :
    CValidReg9BA L r P ∧ CValidReg9BA L r' P ∧ PoolLeAt r r' P :=
  ceqReg_poolEq_le_iff.1
    ((ceqReg_pool_iff9BA equivariantD16 noInventD16 Heap.w1 localActD16).2 (CEq9BA.poolEqAt_std hDet hU h))

/-- **A derived `r ≤ r'`, with no law of threads and locks**: `r` and `r'` are valid, and `r` is
below `r'` as pools at each part of the precondition.  There is no hypothesis. -/
theorem CLe.poolLeAt_std_inner
    (h : CDerOn9BA (specsD16 𝔸) (eff9BA 𝔸) (ax9BA 𝔸) R (CJudg9BA.le false L r r' P)) :
    CValidReg9BA L r P ∧ CValidReg9BA L r' P ∧ PoolLeAt r r' P :=
  ceqReg_poolEq_le_iff.1
    ((ceqReg_pool_iff9BA equivariantD16 noInventD16 Heap.w1 localActD16).2 (CEq9BA.poolEqAt_std_inner h))

end Std

end SSA
