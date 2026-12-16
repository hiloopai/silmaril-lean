module

import Silmaril.SSA.RAVPool.Thms
import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolUnbridgeNode.Thms

/-! The open pool at a whole lock on Neel Krishnaswami's history machine. -/

open SSA SSA.Pool SSA.Nom SSA.SepAlg SSA.RAV SSA.RAV.OpenPool
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]

/-- The protected resource is empty. No safety or lock-order law is
assumed. Every named environment and fitting table is quantified over. -/
example (l : A) : Related (over A) (fun _ : Unit => {emp}) (fun _ => ∅) {l} RA.View.zero
    (acquireN l (releaseN l (Tree.ret ()))) (Tree.ret ())
    (SSA.cell (RAV.Mem A) l (LCell.full false ())) := by
  let H := over A
  let sem : Unit → Set (Part A (Heap A) Unit) := fun _ => {emp}
  let p := SSA.cell (RAV.Mem A) l (LCell.full false ())
  let c : Tree (thrSigF A Unit (Std.asigD16 A)).R Unit := Tree.ret ()
  have hc : H.Cur RA.View.zero p.1 := H.cur_emp _
  have hv : supp (𝔸 := A) (RA.View.zero : RA.View A) ⊆ {l} := by simp [RA.View.supp_zero]
  have hp : supp (𝔸 := A) p.1 ⊆ {l} := by change supp (emp : RAV.Mem A) ⊆ _; simp [SSA.supp_emp]
  have he (π : FinPerm A) (Q : Unit) (w : Part A (Heap A) Unit) (h : w ∈ sem Q) :
      π • w ∈ sem (π • Q) := by
    change π • w = emp
    rw [show w = emp from h, NomSepAlg.smul_emp]
  have hx : Supports (↑({l} : Finset A) : Set A) c := fun π _ => Tree.smul_ret π _
  have safe (d : Tree (thrSigF A Unit (Std.asigD16 A)).R Unit) :=
    H.rSafeD_iff_const (sem := sem) (Q₀ := Set.univ) (S₀ := ∅) (c := d) hc hv hp
  apply Related.acquire_release (fun _ _ _ => Set.Subset.rfl) hc hv hp he (join_comm (join_emp p))
  · apply (safe _).mpr
    rw [show H.eraseP p = SSA.cell (Heap A) l (LCell.full false ()) from H.eraseP_cell _ _]
    exact safeD_acquire_release_ret (fun _ _ _ h h' _ _ => h.trans h'.symm)
      (join_comm (join_emp _)) (by simp) hx
  · exact (safe c).mpr (Machine.safeD_retRev hx (Set.mem_univ _))

#print axioms Calibrated.shows_iff
#print axioms related_iff
#print axioms Related.acquire_release

/-- Agreement on the public end cannot be strengthened to matching
the raw publication, even with no environment moves. -/
example (t l a : A) :
    let E := Pool.Env.still Unit (emp : Part A (Heap A) Unit)
    let B := system (over A) (fun _ : Unit => {emp}) E
    ∃ x y z, B.Reach x z ∧ z.1.2.1.pool.dom = ∅ ∧
      shows (over A) (fun _ : Unit => {emp}) E y (.ends z.1.2.1 PUnit.unit) ∧
      ¬ ∃ w, B.Reach y w ∧ (w.2 (.lock l)).2 = (z.2 (.lock l)).2 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, z, run, done, same, one, zero⟩ :=
    raw_publication_distinguishes t l a
  refine ⟨_, _, z, run, done, same, ?_⟩
  rintro ⟨w, hw, eq⟩
  have h := zero w hw
  rw [eq, one] at h
  cases h

#print axioms raw_publication_distinguishes
