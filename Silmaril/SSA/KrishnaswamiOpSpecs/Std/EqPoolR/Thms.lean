module

public import Silmaril.SSA.KrishnaswamiDesignations.Std.EqPool.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Std.ModelBlock.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.LePoolR.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/EqPoolR.lean
   Revision db2bf41d12833a510b8ee1587ae99ffde24d850b. See docs/ssa/ssa-v2/krishnaswami-op-specs.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref
open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace SC.Std

open _root_.SSA.Std

open Ref

variable (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸]

/-- **The equality of pools on runs of the standard model.** -/
noncomputable def poolEqR : EqSem (thr 𝔸) :=
  EqSem.poolR (thr 𝔸) equivariantD16 noInventD16 Heap.w1 localActD16

variable {𝔸} {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy}
  {L : LTyR (thr 𝔸).parts Γ k} {r r' : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ}

/-- An equation holds of the equality of pools on runs of the standard model if and only if both
sides are valid, their pools show the same, and each is stuck where the other is. -/
theorem ceqReg_poolEqR_iff :
    CEqReg (poolEqR 𝔸) L r r' P ↔ CValidReg L r P ∧ CValidReg L r' P ∧ PoolEqAtR r r' P :=
  ceqReg_poolR_iff equivariantD16 noInventD16 Heap.w1 localActD16

/-- An equation of the equality of pools on runs is one of the equality of pools. -/
theorem ceqReg_poolEq_of_poolEqR (h : CEqReg (poolEqR 𝔸) L r r' P) : CEqReg (poolEq 𝔸) L r r' P :=
  ceqReg_pool_of_poolR equivariantD16 noInventD16 Heap.w1 localActD16 h

/-- **Refinement, in the equality of pools on runs of the standard model, is the order on runs.** -/
theorem ceqReg_poolEqR_le_iff :
    CEqReg (poolEqR 𝔸) L (CTm.choice r r') r' P ↔
      CValidReg L r P ∧ CValidReg L r' P ∧ PoolLeAtR r r' P :=
  ceqReg_poolR_le_iff equivariantD16 noInventD16 Heap.w1 not_blocked localActD16

/-- The same, with `Pool.LeRet`. -/
theorem ceqReg_poolEqR_le_iff' :
    CEqReg (poolEqR 𝔸) L (CTm.choice r r') r' P ↔
      CValidReg L r P ∧ CValidReg L r' P ∧
        ∀ γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
          Pool.LeRet (model 𝔸).Mt (thr 𝔸).sem D (r.den γ) (r'.den γ) q.1 :=
  ceqReg_poolR_le_iff' equivariantD16 noInventD16 Heap.w1 not_blocked localActD16

/-- **In the equality of pools on runs of the standard model, `r = r'` if and only if `r ≤ r'` and
`r' ≤ r`.** -/
theorem ceqReg_poolEqR_iff_le :
    CEqReg (poolEqR 𝔸) L r r' P ↔
      CEqReg (poolEqR 𝔸) L (CTm.choice r r') r' P ∧ CEqReg (poolEqR 𝔸) L (CTm.choice r' r) r P :=
  ceqReg_poolR_iff_le equivariantD16 noInventD16 Heap.w1 not_blocked localActD16

end SC.Std

end SSA.Designated
