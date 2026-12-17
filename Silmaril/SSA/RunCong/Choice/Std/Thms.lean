module

public import Silmaril.SSA.RunCong.Choice.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Std.EqPoolR.Thms

/-!
Neel Krishnaswami, *ssa-v2*, notes/concurrent/refinement.md §4.15, row 8,
at 212a869c4e9041f8e76f2ae708ad5dfabe25f039. New Silmaril specializations
of the choice laws to his standard heap, 17 December 2026.
-/

public section

namespace SSA.Designated.SC.Std

open SSA.Std SSA.Designated.Ref
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy}
  {L : LTyR (thr 𝔸).parts Γ k} {r r' : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ}

/-- Typed absorption characterizes the order on run-valid regions of the standard heap. -/
theorem ceqReg_poolEq_runs_le_iff :
    PoolRelRuns.Reg L (CTm.choice r r') r' P ↔
      (scRuns (thr 𝔸)).ValidReg L r P ∧ (scRuns (thr 𝔸)).ValidReg L r' P ∧ PoolLeAtR r r' P :=
  ceqReg_pool_runs_le_iff equivariantD16 noInventD16 Heap.w1 not_blocked localActD16

/-- Use the pointwise order of trees with an empty stop post. -/
theorem ceqReg_poolEq_runs_le_iff' :
    PoolRelRuns.Reg L (CTm.choice r r') r' P ↔
      (scRuns (thr 𝔸)).ValidReg L r P ∧ (scRuns (thr 𝔸)).ValidReg L r' P ∧ RunEffects.RegLe r r' P :=
  ceqReg_pool_runs_le_iff' equivariantD16 noInventD16 Heap.w1 not_blocked localActD16

/-- Mutual absorption characterizes typed equality, including reachable joint deadlock. -/
theorem ceqReg_poolEq_runs_iff_le :
    PoolRelRuns.Reg L r r' P ↔
      PoolRelRuns.Reg L (CTm.choice r r') r' P ∧ PoolRelRuns.Reg L (CTm.choice r' r) r P :=
  ceqReg_pool_runs_iff_le equivariantD16 noInventD16 Heap.w1 not_blocked localActD16

end SSA.Designated.SC.Std
