module

public import Silmaril.SSA.Krishnaswami9BA.Conc.EqTEqDetLe.Thms
public import Silmaril.SSA.Krishnaswami9BA.Thread.SafeDChoice.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.EqPoolBridge.Thms
public import Silmaril.SSA.Krishnaswami9BA.Thread.PoolLoopCong7.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolCong.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/LePool.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

/-!
# Refinement in the equality of pools is the order of pools
(notes/concurrent/equations.md 4.11, "Refinement", (a))

`r ≤ r'` is notation for the equation `r ⊕ r' = r'` (`CJudg.le`, `Conc/Le.lean`).  Here the
equation is read in the equality of pools (`EqSem.pool`), and it is the order of pools.

* `cValidReg_choice_iff`: **`r ⊕ r'` is valid if and only if `r` and `r'` are**: the choice of
  two trees is safe if and only if they are (`Machine.Sched.safeD_choice_iff`,
  `Thread/SafeDChoice.lean`).
* `PoolLeAt r r' P`: at each part of `P`, what the pool of `r` shows, the pool of `r'` shows.
  It is one half of `PoolEqAt` (`poolEqAt_iff_le`); it is reflexive and transitive.
  `PoolLeAt.le`: for valid regions it is `Pool.Le` at each part.
* `poolLeAt_choice_left`, `poolLeAt_choice_right`: each branch is below the choice, with no
  hypothesis of safety.  `PoolLeAt.choice`: if `r` is below `r'`, and both are valid, the choice
  of the two is below `r'`.
* `ceqReg_pool_le_iff`: **`r ≤ r'` holds of the equality of pools if and only if `r` and `r'`
  are valid and `r` is below `r'` as pools**, at each part of the precondition.  Both ways.
  `ceqReg_pool_le_iff'` is the same with `Pool.Le`.
* `ceqReg_pool_iff_le`: so, in the equality of pools, `r = r'` if and only if `r ≤ r'` and
  `r' ≤ r`.
-/

@[expose] public section

noncomputable section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}
  {L : LTyRD16 T.parts Γ l} {r r' r'' : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ}

/-- **`r` is below `r'` as pools, at `P`**: at each part of `P`, knowing the names of the
environment and of the part, or more, what the pool of `r` shows, the pool of `r'` shows. -/
def PoolLeAt (r r' : CTm9BA T Γ ξ l .reg) (P : CAssnD16 T Γ) : Prop :=
  ∀ γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
    Pool.ShowsLe I.Mt T.sem D (r.den γ) (r'.den γ) q.1

end Ref

end SSA
