module

public import Silmaril.SSA.KrishnaswamiBridge.Std.Stuck.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Std.UnitPred.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Std.Stuck

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/Stuck.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg Ref

open scoped Pointwise ProdAlg

namespace SC.Std

open _root_.SSA.Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- **(N1) with the fifth clause** (refinement.md 4.3).  At each environment, and whatever names
are known, the precondition `obs(1, ∅) ∗ lock_½(ℓ, x ↦ −)` has a part at which the clause fails of
`acquire ℓ; release ℓ; exit ()` and `exit ()`: beside the environment that holds the lock and does not move,
the first is stuck and the second is not. -/
theorem n1_not_showsStuckS (γ : (model 𝔸).env [Ty.base SBase.lck, Ty.base SBase.loc])
    (D : Finset 𝔸) :
    ∃ q ∈ (n1Pre (𝔸 := 𝔸)).sat γ,
      ¬ Pool.ShowsStuckS (model 𝔸).Mt (thr 𝔸).sem (fun _ => ∅) D (n1L.den γ) (n1R.den γ) q.1 :=
  proof_n1_not_showsStuckS γ D

/-- **`acquire-acquire` with the fifth clause** (refinement.md 4.1, 4.3).  At the standard model, at a half
of each of two locks, the first with the formula `emp`: the clause fails of `acquire ℓ; acquire m; r` and
`acquire m; acquire ℓ; r`, whatever names are known.  Both are in the order of pools where both are safe
(`Pool.EquivS.acquire_acquire`). -/
theorem not_showsStuckS_acquire_acquire_std {ℓ m : 𝔸} (hℓm : ℓ ≠ m) (R' : Fml 𝔸) {X : Type}
    [Nominal 𝔸 X] (r : Tree (thrSigF 𝔸 (Fml 𝔸) (model 𝔸).sig).R X) (s : Finset 𝔸) :
    ¬ Pool.ShowsStuckS (model 𝔸).Mt (thr 𝔸).sem (fun _ => ∅) s
      (Pool.acquireN ℓ (Pool.acquireN m r)) (Pool.acquireN m (Pool.acquireN ℓ r))
      (Pool.cell2 (Heap 𝔸) ℓ (Pool.halfCell false (⟨.emp, 0⟩ : Fml 𝔸)) m
        (Pool.halfCell false R')) :=
  Pool.not_showsStuckS_acquire_acquire (R := (⟨.emp, 0⟩ : Fml 𝔸)) (thr_precise _) (thr_precise _)
    (show (emp : Part 𝔸 (Heap 𝔸) (Fml 𝔸)) ∈ (thr 𝔸).sem ⟨.emp, 0⟩ from Body.mem_sem_emp.2 rfl)
    hℓm r s

end

end SC.Std

end SSA.Designated
