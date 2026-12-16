module

public import Silmaril.SSA.ClosedPoolSafety.Examples.Defs

/-!
# Standard-model progress and actual pool exits

The allocation and transfer in `forkDetach_der` adapt Neel Krishnaswami's
`Std.prog1_der`. The child frees the cell and the parent detaches.
-/

public section

namespace SSA.ClosedPoolSafety.Proofs

open Nom SepAlg Ref SSA.Std
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Ax : CAx (thr 𝔸)}

theorem forkDetach_der (μ : Mode) :
    CDerOn (specs 𝔸) (eff 𝔸) Ax CRule.NoEqEffect
      (.reg μ (.arr .unit ((Ref.obsA (thr 𝔸) [.unit] ⊤ ∅).star Assn.emp) Fx.one)
        forkDetach (Ref.obsA (thr 𝔸) [] ⊤ ∅) detachFx) := by
  unfold forkDetach detachFx
  refine CDerOn.conseq (by decide) μ (CDerOn.op (by decide) μ (f := SEOp.alloc) (numT 0) .unit
    (F := Ref.obsA (thr 𝔸) [] ⊤ ∅) ?_)
    (entails_of_eq (by rw [alloc_preAt, liftA_emp, emp_star]))
  refine CDerOn.conseq (by decide) μ
    (CDerOn.forkObs (fun _ h => h) μ (P := cellF .z 0) (Q := BodyIn.emp.fml 0)
      (F := Ref.obsA (thr 𝔸) _ ⊤ ∅) (φ := Fx.one)
      (fun _ => thr_precise _) (fun _ => thr_noHeld _) ?_ ?_)
    (entails_of_eq (by rw [alloc_postAt_num, cellF_assn, obsA_wk]))
  · unfold freeChild
    refine CDerOn.conseq (by decide) μ (CDerOn.op (by decide) μ (f := SEOp.free) (.var .z) .unit
      (F := Ref.obsA (thr 𝔸) _ 0 ∅) ?_)
      (entails_frame (liftA _ (pt (.var .z) (numT 0))) (Ref.obsA _ _ 0 ∅)
        (liftA_mono (pt_entails_ptAny _ _)) (by rw [cellF_assn]; exact star_comm _ _)
        (by rw [free_preAt]))
    refine CDerOn.exit (fun _ h => h) μ .unit (Fx.le_refl _) ?_
    rw [free_postAt, liftA_emp, emp_star, assn_wk, fml_emp_assn]
    exact fun _ _ h => ⟨_, emp, h, rfl, join_emp _⟩
  · refine CDerOn.detach (by decide) μ (fun _ _ h => Body.mem_sem_emp.1 h) ?_
    refine CDerOn.exit (fun _ h => h) μ .unit (Fx.le_refl _) ?_
    exact fun _ _ h => ⟨_, emp, h, rfl, join_emp _⟩

theorem forkDetach_runs (g : Heap 𝔸) :
    ¬ (model 𝔸).M.withSched.Blocked (run (closedPool (forkDetach (𝔸 := 𝔸)))) g ∧
    ∃ B v, (model 𝔸).M.PoolExits (closedPool (forkDetach (𝔸 := 𝔸))) g B PUnit.unit v := by
  have der := forkDetach_der (𝔸 := 𝔸) (Ax := fun _ _ _ _ => False)
  have hj := join_comm (join_emp g)
  have hE : (model 𝔸).M.Equivariant := Machine.withGhost_equivariant equivariant
  have hn := typed_nonblocking equivariant noInvent Heap.w1 w2 localAct specs_valid
    (fun e => e.1 rfl) (fun e => e.2 rfl) (der .part) ⟨trivial, trivial, ⟨trivial, trivial⟩,
      trivial, trivial⟩ ⟨rfl, rfl⟩ hj
  have hb := mt (Machine.blocked_run_iff hE).1 hn.2
  have ht := CDerOn.run_tripleTotal_model equivariant noInvent Heap.w1 w2 localAct specs_valid
    (fun e => e.1 rfl) (fun e => e.2 rfl) (der .tot) (Pre := {emp}) (by rintro _ rfl; exact ⟨rfl, rfl⟩)
  obtain ⟨B, x, v, hx⟩ := pool_exit hE (Machine.withGhost_noInvent noInvent Heap.w1)
    (mt (Machine.faults_run_iff hE).1 hn.1) hb (ht.2 emp rfl g g hj).1
  exact ⟨hb, B, v, hx⟩

theorem prog1_exit (g : Heap 𝔸) :
    ∃ B v, (model 𝔸).M.PoolExits (closedPool (prog1 (𝔸 := 𝔸))) g B (Val.num 1) v := by
  obtain ⟨hf, hd, hb, hret⟩ := prog1_returns g
  obtain ⟨B, x, v, hx⟩ := pool_exit (Machine.withGhost_equivariant equivariant)
    (Machine.withGhost_noInvent noInvent Heap.w1) hf hb hd
  have he := hret B x v (Machine.exits_of_poolExits hx)
  exact ⟨B, v, he ▸ hx⟩

theorem prog2_exit (g : Heap 𝔸) :
    ∃ B x v, (model 𝔸).M.PoolExits (closedPool (prog2 (𝔸 := 𝔸))) g B x v := by
  obtain ⟨hf, hd, hb⟩ := prog2_runs g
  obtain ⟨B, x, v, hx⟩ := pool_exit (Machine.withGhost_equivariant equivariant)
    (Machine.withGhost_noInvent noInvent Heap.w1) hf hb hd
  exact ⟨B, x, v, hx⟩

end SSA.ClosedPoolSafety.Proofs
