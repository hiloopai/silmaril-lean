module

public import Silmaril.SSA.ContextsComparison.Feedback.Defs
public import Silmaril.SSA.HeapInterference.Thms

/-! # Finite coverage sees the cell before a silent loop -/

public section

namespace SSA.ContextsComparison.Feedback.Proofs

open Nom Ref SepAlg SSA.Std HeapInterference
open scoped ProdAlg

private theorem keeps {D B N : Finset ℕ} {c c' : Code ℕ} {w w' : Heap ℕ}
    {q q' : (opponent ℕ).Q} (r : (model ℕ).Mt.ARuns (opponent ℕ) D c w q B N c' w' q') :
    c = ⊥ → w' = w := by
  induction r with
  | refl => exact fun _ => rfl
  | move _ _ _ _ _ ih => exact ih
  | step _ h _ _ _ _ => exact fun e => (Machine.not_step_bot _ (e ▸ h)).elim

private theorem excludes (l : ℕ) :
    ¬ (model ℕ).Mt.ACovers (opponent ℕ) {l} (⊥ : Code ℕ) (Heap.single l (.num 0)) (waiting l) (holding l) := by
  intro hc
  obtain ⟨_, _, _, _, r⟩ := Machine.aCovers_iff.1 hc
  obtain ⟨_, j⟩ := r.fits ⟨_, join_emp _⟩
  rw [keeps r rfl] at j
  exact (of_join_single j).2.1 (mem_dom_single _ _)

private theorem den_loop (γ : (model ℕ).env ctx) :
    (CTm.app loop .unit).den γ = Tree.thrF (⊥ : Code ℕ) := by
  let c : Unit → (thr ℕ).Tr (Unit ⊕ Unit) := fun x => Tree.ret (.inr x)
  change Tree.bind (Tree.dagger c ()) Tree.ret = _
  rw [Tree.bind_ret, Tree.dagger_silent (next := id) (fun _ => rfl), Tree.thrF_bot]

private theorem den_hv (γ : (model ℕ).env ctx) :
    (CTm.app (hv loop) .unit).den γ = Tree.thrF (giveUp γ.2 (some 0) (takeBack γ.2 (some 0) ⊥)) := by
  exact den_refill γ (some 0) (some 0) (den_loop γ)

private theorem den_give (γ : (model ℕ).env ctx) :
    (CTm.app (give.ssubst loop) .unit).den γ = Tree.thrF (giveUp γ.2 (some 0) ⊥) := by
  change (CTm.exhale .unit Q.wk (CTm.app loop .unit).wk).den γ = _
  rw [den_exhale, giveUp, Tree.thrF_bind, family_eq]
  congr 1
  funext x
  exact den_loop γ

private theorem separates {k : Code ℕ} {u : Label U} (φ : Fx)
    (hk : Supports (↑({1} : Finset ℕ) : Set ℕ) k)
    (hu : (CTm.app u .unit).den ((), 1) = Tree.thrF (giveUp 1 (some 0) k)) :
    ¬ CEqLab (poolEq ℕ) empty loop u (full φ) := by
  intro e
  have eq := (ceqReg_pool_iff equivariant noInvent Heap.w1 localAct).mp (CEqReg.app e.symm .unit)
  exact release_not_poolEq 1 (some 0) hu (den_loop _) hk (fun π _ => Tree.smul_bot π) (excludes 1) eq.2.2

/-- Even an exact-cell havoc changes finite concurrent coverage. -/
theorem ignores_fails (φ : Fx) : ¬ CEqLab (poolEq ℕ) empty loop (hv loop) (full φ) := by
  exact separates φ (takeBack_support _ _ (fun π _ => Tree.smul_bot π)) (den_hv _)

/-- Exhaling before the second loop cannot simulate the first. -/
theorem simulation_fails (φ : Fx) : ¬ CEqLab (poolEq ℕ) empty loop (give.ssubst loop) (full φ) := by
  exact separates φ (fun π _ => Tree.smul_bot π) (den_give _)

end SSA.ContextsComparison.Feedback.Proofs
