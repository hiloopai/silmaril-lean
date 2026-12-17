module

public import Silmaril.SSA.LoopConversion.SilentTransfer.Descent.Defs
public import Silmaril.SSA.LoopConversion.SilentTransfer.Thms
public import Silmaril.SSA.LocalDivergence.Runs.Descendants.Thms
import Silmaril.Proofs.SSA.LoopConversion.SilentTransfer.Descent.Rank

/-!
# Loop simulation with loss of names and live descendants

**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/ghost.md`, case (c)
at `40205948d21147ae5b2b42aff969102051e0c930`. Independent application
of contact descent to his standard SC heap. See `NOTICES/KrishnaswamiSSA`
and `docs/ssa/ssa-v2/comparisons/loop-loss-descent.md`.
-/

public section
namespace SSA.LoopConversion.SilentTransfer

open Nom SepAlg Machine Pool Designated.SC Designated.Ref Labels
open Designated.SC.Std
open SSA.Std (sigD16 equivariantD16 noInventD16 localActD16)
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]
  {Γ : Ctx sigD16} {ξ : Comp Γ} {l k m m' : sigD16.LTy}
  {L : LTyR (thr A).parts Γ l} {K : LTyR (thr A).parts Γ k}
  {J : LTyR (thr A).parts Γ m} {J' : LTyR (thr A).parts Γ m'}
  {e : CTm (thr A) Γ ξ l (.lab k)} {h : CTm (thr A) Γ ξ m' (.lab m)}
  {t : CTm (thr A) Γ ξ (.prod k m) (.lab m)} {u : CTm (thr A) Γ ξ (.prod k m') (.lab m')}

universe r

variable {γ : (model A).env Γ} {o : Obs} {x y : Entry A m} {R : Set (Entry A m)}
  {α : Type r} [Preorder α] {cost : Entry A m → α} {stock : Entry A m → Finset A}

/-- Any name erased by the conversion was supported by the original entry. -/
theorem LostName.mem {i : A} (lost : LostName h γ x i) : i ∈ supp x := by
  obtain ⟨_, _, _, hi⟩ := lost
  rw [supp_prod, supp_prod]
  exact Finset.union_subset_union subset_rfl Finset.subset_union_left (Finset.mem_sdiff.mp hi).1

/-- Use safety of one original round with an input-dependent post. -/
theorem Feedback.post (vt : CValidLab (.prod K J) t J) (b : Feedback t γ x y)
    (v : ∀ D, supp γ ∪ supp x ⊆ D → (model A).Mt.SafeDRev (thr A).sem
      (fun _ => sumPost Set.univ R) (fun _ => ∅) D (t.den γ x.1) x.2) : y ∈ R :=
  Proofs.post vt b v

/-- The entry invariant survives each return, even if peers stay live. -/
theorem Feedback.mem (vt : CValidLab (.prod K J) t J) (b : Feedback t γ x y) (hx : x ∈ postD J γ o) :
    y ∈ postD J γ o :=
  Proofs.feedback_mem vt b hx

/-- A whole stage introducing an erased name strictly decreases the rank. -/
theorem LossRank.drops (rank : LossRank J t h γ o cost stock) (vt : CValidLab (.prod K J) t J)
    (loss : NewLoss J t h γ o y x) : cost y < cost x :=
  Proofs.drops vt rank loss

/-- Rank certificates can be chosen separately at each environment and obligation. -/
theorem LossRank.wellFounded [WellFoundedLT α] (rank : LossRank J t h γ o cost stock)
    (vt : CValidLab (.prod K J) t J) : WellFounded (NewLoss J t h γ o) :=
  Proofs.founded_loss vt rank

variable (ve : CValidLab L e K) (vt : CValidLab (.prod K J) t J) (vu : CValidLab (.prod K J') u J')
  (vh : CValidLab J' h J) (ph : Private h) (ends : Terminates J h) (one : Single J h)
  (sq : UniformDer.Square (PoolOrders.SC.Std.poolEq A) K J J' t u h)

include ve vt vu vh ph ends one sq

/-- Reduce case (c) with a single private outcome to Krishnaswami's
pure-map law for the equality valid on runs. This is a conditional reduction. -/
theorem simulation_of_unif (pure : (poolEqRuns A).Unif) :
    CEqLab (PoolOrders.SC.Std.poolEq A) L (.fix e t) (h.ssubst (.fix e u)) J :=
  Proofs.descent ve vt vu vh ph ends one sq (.inl pure)

/-- Well-founded introduction of erased names on the original side
suffices. The target is unrestricted and children need never join. -/
theorem simulation_of_wellFounded (wf : ∀ γ o, WellFounded (NewLoss J t h γ o)) :
    CEqLab (PoolOrders.SC.Std.poolEq A) L (.fix e t) (h.ssubst (.fix e u)) J :=
  Proofs.descent ve vt vu vh ph ends one sq (.inr wf)

/-- Check only individual original returns and conversion exits.
No test refers to a marked execution or the recorded program. -/
theorem simulation_of_rank [WellFoundedLT α] (rank : ∀ γ o, LossRank J t h γ o cost stock) :
    CEqLab (PoolOrders.SC.Std.poolEq A) L (.fix e t) (h.ssubst (.fix e u)) J :=
  simulation_of_wellFounded ve vt vu vh ph ends one sq (fun γ o => (rank γ o).wellFounded vt)

/-- Failure refutes pure-map uniformity and forces infinitely many
stages at fixed environment and obligations, with fresh loss relative
to each batch start. The stages need not form a single execution. -/
theorem chain_of_failure (bad : ¬ CEqLab (PoolOrders.SC.Std.poolEq A) L (.fix e t) (h.ssubst (.fix e u)) J) :
    ¬ (poolEqRuns A).Unif ∧ ∃ γ o, ∃ x : ℕ → Entry A m, ∀ n, NewLoss J t h γ o (x (n + 1)) (x n) :=
  Proofs.chain_of_failure vt ve vu vh ph ends one sq bad

end SSA.LoopConversion.SilentTransfer
