module

public import Silmaril.SSA.KrishnaswamiBridge.Thread.PoolStuckLaw.Thms
public import Silmaril.SSA.Krishnaswami9BA.Std.UnitPred.Thms
import Silmaril.Proofs.SSA.KrishnaswamiBridge.Std.Stuck

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/Stuck.lean
   Revision e62cbca451533ba53a47f62ce5b214cf3ce59a7f. See docs/ssa/ssa-v2/krishnaswami-bridge.md. -/

/-!
# The stuck observation at the standard model
(notes/concurrent/refinement.md 4.1, 4.3, 4.9 (G4))

`SC/Thread/PoolStuckLaw.lean` at the standard model, whose formulas are precise.  With the fifth clause
(`Pool.ShowsStuckS`) two inequations of the equality of pools of today fail.

* `Std.n1_not_showsStuckS`: **(N1) with the fifth clause.**  At the half of a lock,
  `acquire ℓ; release ℓ; exit ()` and `exit ()` are in the order of pools (`Std.n1_le`), and the clause fails
  of them, at a part of the precondition, at each environment and whatever names are known.
* `Std.not_showsStuckS_acquire_acquire_std`: **`acquire-acquire` with the fifth clause.**  At a half of each
  of two locks, the first with the formula `emp`, the clause fails of `acquire ℓ; acquire m; r` and
  `acquire m; acquire ℓ; r`.
-/

@[expose] public section

namespace SSA

open Nom SepAlg Ref

open scoped Pointwise ProdAlg

namespace Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- **(N1) with the fifth clause** (refinement.md 4.3).  At each environment, and whatever names
are known, the precondition `obs(1, ∅) ∗ lock_½(ℓ, x ↦ −)` has a part at which the clause fails of
`acquire ℓ; release ℓ; exit ()` and `exit ()`: beside the environment that holds the lock and does not move,
the first is stuck and the second is not. -/
theorem n1_not_showsStuckS (γ : (modelD16 𝔸).env [Ty.base SBase.lck, Ty.base SBase.loc])
    (D : Finset 𝔸) :
    ∃ q ∈ (n1Pre (𝔸 := 𝔸)).sat γ,
      ¬ Pool.ShowsStuckS (modelD16 𝔸).Mt (thrD16 𝔸).sem (fun _ => ∅) D (n1L.den γ) (n1R.den γ) q.1 :=
  proof_n1_not_showsStuckS γ D

/-- **`acquire-acquire` with the fifth clause** (refinement.md 4.1, 4.3).  At the standard model, at a half
of each of two locks, the first with the formula `emp`: the clause fails of `acquire ℓ; acquire m; r` and
`acquire m; acquire ℓ; r`, whatever names are known.  Both are in the order of pools where both are safe
(`Pool.EquivS.acquire_acquire`). -/
theorem not_showsStuckS_acquire_acquire_std {ℓ m : 𝔸} (hℓm : ℓ ≠ m) (R' : Fml 𝔸) {X : Type}
    [Nominal 𝔸 X] (r : Tree (thrSigF 𝔸 (Fml 𝔸) (modelD16 𝔸).sig).R X) (s : Finset 𝔸) :
    ¬ Pool.ShowsStuckS (modelD16 𝔸).Mt (thrD16 𝔸).sem (fun _ => ∅) s
      (Pool.acquireN ℓ (Pool.acquireN m r)) (Pool.acquireN m (Pool.acquireN ℓ r))
      (Pool.cell2 (Heap 𝔸) ℓ (Pool.halfCell false (⟨.emp, 0⟩ : Fml 𝔸)) m
        (Pool.halfCell false R')) :=
  Pool.not_showsStuckS_acquire_acquire (R := (⟨.emp, 0⟩ : Fml 𝔸)) (thr_preciseD16 _) (thr_preciseD16 _)
    (show (emp : Part 𝔸 (Heap 𝔸) (Fml 𝔸)) ∈ (thrD16 𝔸).sem ⟨.emp, 0⟩ from Body.mem_sem_emp.2 rfl)
    hℓm r s

end

end Std

end SSA
