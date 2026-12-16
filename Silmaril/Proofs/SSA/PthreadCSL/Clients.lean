module

public import Silmaril.SSA.PthreadCSL.Client

/-! # Writer and joiner in the standard heap model -/

public section

namespace Silmaril.SSA.PthreadCSL.Proofs

open _root_.SSA _root_.SSA.Ref _root_.SSA.Std _root_.SSA.SepAlg
open SeparationInstitution.Concurrent
open SeparationInstitution.Dynamic (finish)
open scoped ProdAlg

variable (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸]

private theorem weaken {Γ : Ctx sig} {l : sig.LTy} {L : LTyR (thr 𝔸).parts Γ l}
    {r : CTm (thr 𝔸) Γ l .reg} {P Q : CAssn (thr 𝔸) Γ}
    (h : Region .tot L r P) (e : Q.Entails P) : Region .tot L r Q :=
  region_tot.mpr ((region_tot.mp h).conseq e)

theorem writer_total (n : ℕ) :
    Region .tot (.arr .unit ((obsA (thr 𝔸) _ 1 ∅).star halfF.wk.assn) Fx.one)
      (publish 𝔸 n) ((obsA (thr 𝔸) _ 1 ∅).star halfF.assn) := by
  unfold publish
  rw [halfF_assn, ← star_emp ((obsA (thr 𝔸) WorkerCtx 1 ∅).star _)]
  apply enter (x := half) (R := lockR.wk) Heap.w1
    (fun _ => ⟨WithTop.coe_lt_coe.mpr Nat.zero_lt_one, fun _ h => (Finset.notMem_empty _ h).elim⟩)
  unfold inside
  rw [lockR_assn₁, ← write_preAt (.var (.s .z)) (numT n) .unit]
  apply op Heap.w1 equivariant noInvent localAct _ (specs_valid SEOp.write) _ .unit
  rw [write_postAt, pt_wk_num, guard_wk, wk_emp]
  refine weaken 𝔸 (leave (R := lockR.wk.wk) (x := half) (F := Assn.emp) (m := 1) Heap.w1
    (Finset.notMem_empty _) (fun _ _ => thr_noHeld _) ?_) ?_
  · unfold outside permit
    rw [star_emp]
    apply region_tot.mpr
    refine (CValidRegT.app (CValidLabT.stoup _) .unit).conseq (entails_of_eq ?_)
    change _ = (obsA (thr 𝔸) _ 1 ∅).star halfF.wk.assn
    rw [assn_wk, halfF_assn, cellA_wk]
    rfl
  · unfold inside
    rw [lockR_assn₂]
    exact star_mono (liftA_mono (pt_entails_ptAny _ _)) (entails_refl _)

/-- Unbundled source rules on the very same write. -/
theorem writer_direct (n : ℕ) :
    CValidRegT (.arr .unit ((obsA (thr 𝔸) _ 1 ∅).star halfF.wk.assn) Fx.one)
      (publish 𝔸 n) ((obsA (thr 𝔸) _ 1 ∅).star halfF.assn) := by
  unfold publish
  rw [halfF_assn, ← star_emp ((obsA (thr 𝔸) WorkerCtx 1 ∅).star _)]
  apply CValidRegT.acquire Heap.w1
    ⟨WithTop.coe_lt_coe.mpr Nat.zero_lt_one, fun _ h => (Finset.notMem_empty _ h).elim⟩
  rw [star_acq, lockR_assn₁, ← write_preAt (.var (.s .z)) (numT n) .unit]
  apply CValidRegT.op equivariant Heap.w1 noInvent localAct _ (specs_valid SEOp.write) _ .unit
  rw [write_postAt, pt_wk_num, wk_star, wk_star, obsA_wk, cellA_wk, wk_emp]
  refine CValidRegT.conseq (CValidRegT.release Heap.w1 (R := lockR.wk.wk) (x := 1/2)
    (hx := half_pos') (hx' := half_le_one) (F := Assn.emp) (m₀ := 1) (O₀ := insert 0 ∅)
    (fun _ => thr_noHeld _) ?_) ?_
  · change CValidRegT _ _ (((obsA (thr 𝔸) _ 1 ((insert 0 (∅ : Finset ℕ)).erase 0)).star _).star _)
    rw [obsA_erase_insert, star_emp]
    refine (CValidRegT.app (CValidLabT.stoup _) .unit).conseq (entails_of_eq ?_)
    change _ = (obsA (thr 𝔸) _ 1 ∅).star halfF.wk.assn
    rw [assn_wk, halfF_assn, cellA_wk]
  · rw [star_acq, lockR_assn₂]
    exact star_mono (liftA_mono (pt_entails_ptAny _ _)) (entails_refl _)

theorem cleanup_total :
    Region .tot (finish 𝔸 ⊤) (cleanup 𝔸) (lockR.wk.wk.assn.star (obsA (thr 𝔸) _ ⊤ ∅)) := by
  unfold cleanup
  rw [lockR_assn₂, ← free_preAt (.var (.s (.s .z))) .unit]
  apply op Heap.w1 equivariant noInvent localAct _ (specs_valid SEOp.free) _ .unit
  rw [free_postAt, liftA_emp, emp_star, obsA_wk]
  exact region_tot.mpr (CValidRegT.app (CValidLabT.stoup _) .unit)

/-- Combined institutional rule. -/
theorem retire_total : Region .tot (finish 𝔸 ⊤) (retire 𝔸) (parentOwns 𝔸) := by
  unfold retire parentOwns
  apply joinDestroy (y := half) Heap.w1
    ⟨WithTop.coe_lt_top _, fun _ h => (Finset.notMem_empty _ h).elim⟩
  · rw [assn_wk, halfF_assn, cellA_wk]
    rfl
  · exact two_halves
  · rw [star_emp]
    exact cleanup_total 𝔸

/-- Same parent and postcondition via the direct source rules. -/
theorem retire_direct : CValidRegT (finish 𝔸 ⊤) (retire 𝔸) (parentOwns 𝔸) := by
  unfold retire parentOwns outside permit half
  rw [star_emp, star_right_comm]
  apply CValidRegT.join Heap.w1
    ⟨WithTop.coe_lt_top _, fun _ h => (Finset.notMem_empty _ h).elim⟩
  rw [assn_wk, halfF_assn, cellA_wk, star_assoc, ← lockA_half, star_comm]
  exact CValidRegT.destroy Heap.w1 (region_tot.mp (cleanup_total 𝔸))

theorem program_total (n : ℕ) :
    Region .tot (finish 𝔸 ⊤) (program 𝔸 n) (obsA (thr 𝔸) [] ⊤ ∅) := by
  unfold program
  rw [← emp_star (obsA (thr 𝔸) [] ⊤ ∅), ← liftA_emp, ← alloc_preAt (numT 0) .unit]
  apply op Heap.w1 equivariant noInvent localAct _ (specs_valid SEOp.alloc) _ .unit
  rw [alloc_postAt_num, obsA_wk]
  refine weaken 𝔸 (newlock_tot (F := obsA (thr 𝔸) _ ⊤ ∅) Heap.w1
    (fun _ => thr_precise _) (fun _ => thr_noHeld _) ?_) ?_
  · rw [lockA_half, star_assoc, obsA_wk, ← halfF_assn]
    apply fork_tot Heap.w1 (fun _ => thr_precise _) (fun _ => thr_noHeld _) (writer_total 𝔸 n)
    have h := retire_total 𝔸
    unfold parentOwns outside permit half at h
    rw [star_emp] at h
    rw [wk_star, halfF_assn, cellA_wk, obsA_wk, star_rotate]
    exact h
  · rw [lockR_assn]
    exact star_mono (liftA_mono (pt_entails_ptAny _ _)) (entails_refl _)

theorem scheduled_total (n : ℕ) :
    SeparationInstitution.Native.Runs (model 𝔸).Mt.withSched .tot (scheduled 𝔸 n) {emp}
      (Machine.plus (exitPostT (Assn.emp : CAssn (thr 𝔸) [.unit]))) := by
  apply run_total (φ := Fx.one) (P := obsA (thr 𝔸) [] ⊤ ∅) equivariant Heap.w1
  · rintro _ rfl
    exact ⟨rfl, rfl⟩
  · rw [star_emp]
    exact program_total 𝔸 n

theorem exits (n : ℕ) (g : Heap 𝔸) :
    ∃ B x w, (model 𝔸).Mt.withSched.Exits (scheduled 𝔸 n) g B x w := by
  exact scheduled_exit noInvent Heap.w1 (scheduled_total 𝔸 n) rfl (join_comm (join_emp g))

end Silmaril.SSA.PthreadCSL.Proofs
