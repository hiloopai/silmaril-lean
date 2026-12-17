module

import Silmaril.SSA.KrishnaswamiLiberalSound.Thms
import Silmaril.SSA.LiberalJoinCounterexample.Defs
import Silmaril.SSA.Krishnaswami.Thread.PoolClosed6.Thms
import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolUnbridge.Thms

/-! Independent clients on Neel Krishnaswami's standard SC heap.
A single return has two readings, depending on which pool runs the thread.
See NOTICES/KrishnaswamiSSA. -/

namespace SSA.Ve4af7af9.SC.Pool.Return

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt LbThr stripTok_empty)
open LiberalJoinCounterexample (S M sem Resource Config outside resourceAlg)
open scoped ProdAlg Pointwise
attribute [local instance] resourceAlg

noncomputable section

abbrev E := SSA.Pool.Env.still Unit (emp : Resource)
abbrev D : Finset ℕ := {0}
abbrev L := SSA.SC.Pool.Env.liberal M sem E (fun _ => True)
abbrev running : Config := Cfg.one Tbl.nil 0 (.ret ()) emp none
abbrev done := (running.dropThr 0).putOut 0 () emp
abbrev old (σ : Config) : L.Q := ⟨σ, emp, .unit, ∅, ∅⟩
abbrev u := (D, running, PUnit.unit.{1})

private theorem known : Known E D running .unit :=
  (start_still (by simp [supp_emp]) (by simp [D]) (by simp [supp_emp])).known
    (fun π _ => Tree.smul_ret π ())

private theorem fit : FitsAt sem running emp emp := fitsAt_one (join_emp emp)
private theorem head : running.pool.val 0 = some (.ret (), emp) := FMap.val_single_self ..

private theorem equiv : M.Equivariant := Ref.ModelD16.mt_equivariant Std.equivariantD16
private theorem noInv : M.NoInvent := Ref.ModelD16.mt_noInvent Std.noInventD16 Heap.w1
private theorem pers : ∀ a, M.PersAct a := Ref.ModelD16.mt_persAct Std.localActD16 Heap.w1
private theorem loc : ∀ a, M.LocalAct a := Ref.ModelD16.mt_localAct Std.localActD16 Heap.w1

/-- A fitting, known thread at the ordinary empty-wrapper start. -/
theorem plain : LibJoinF M sem E D 1 (D, running, old outside) u running :=
  libJoinF_start Heap.w1 equiv noInv pers
    (Std.thrD16 ℕ).sem_smul subset_rfl known ⟨_, fit⟩

/-- Outside the wrapper the return is a pool step from the ordinary start. -/
theorem plain_step :
    (sys M sem L).step (D, running, old outside) (D, done, old outside) ∧
    ∃ π v m, (sys M sem E).step u v ∧ LibJoinF M sem E D π (D, done, old outside) v m := by
  have hFit : FitsAt sem running (L.part (old outside)) emp := by
    change FitsAt sem running (SSA.SC.Pool.stripTok ∅ emp) emp
    rw [stripTok_empty]
    exact fit
  have hs : (sys M sem L).step (D, running, old outside)
      (D ∪ ∅ ∪ supp (emp : Heap ℕ), done, old outside) :=
    EStep.mk hFit (.ret head) (Finset.disjoint_empty_left _)
  rw [NomSepAlg.supp_emp, Finset.union_empty, Finset.union_empty] at hs
  exact ⟨hs, libJoinF_step Heap.w1 equiv noInv pers loc (Std.thrD16 ℕ).sem_smul
    (Std.tokNamed ℕ) known.env (fun _ => True) plain hs⟩

private theorem fitEmpty : FitsAt sem outside emp emp := by
  refine ⟨?_, fit.agree, fit.good, Finset.disjoint_empty_left _⟩
  rw [show outside.slots = {.rest, .env} by simp [outside, Cfg.slots, Tbl.nil]]
  exact .insert (by simp) (BigJoin.singleton _ _) (join_emp _)

/-- Swap the two pools. This is a supplied related state with an old thread. -/
theorem inside : LibJoinF M sem E D 1 (D, outside, old running) u running := by
  have he : Supports (↑D : Set ℕ) outside := (LibSt.supports_iff.mp plain.base.base.knownS.state).1
  have hr : Supports (↑D : Set ℕ) (old running) :=
    LibSt.supports_iff.mpr ⟨known.pool, fun π _ => NomSepAlg.smul_emp π, known.state,
      Finset.empty_subset _, Finset.empty_subset _⟩
  have src : Fits sem outside ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part (old running)) := by
    change Fits sem outside (SSA.SC.Pool.stripTok ∅ emp)
    rw [stripTok_empty]
    exact ⟨emp, fitEmpty⟩
  refine ⟨⟨⟨fun _ _ => rfl, ?_, (one_smul _ _).symm, rfl, src, ⟨_, fit⟩, fit.prod,
    ⟨plain.base.base.knownS.env, he, hr⟩, known,
    ⟨D, he, known.pool, known.state, Finset.disjoint_empty_right _⟩, ?_, Finset.disjoint_empty_left _⟩,
    ⟨D, subset_rfl, subset_rfl, he, known.pool, known.state, Finset.disjoint_empty_right _⟩,
    Finset.disjoint_empty_left _⟩, fun _ _ _ _ _ _ _ p _ => stripTok_empty p,
    Finset.disjoint_empty_left _, Finset.disjoint_empty_left _⟩
  · exact ⟨(Mix.empty_right _).symm, Mix.empty_right _, Mix.empty_right _, join_emp _,
      fun _ => (ite_self _).symm, fun _ => (ite_self _).symm⟩
  · simp [running, Cfg.one, Tbl.nil]

private theorem returned : BigJoin (done.part emp) done.slots (emp : Resource) := by
  rw [show done.slots = {.out 0, .rest, .env} by
    ext i
    simp [done, running, Cfg.slots, Cfg.one, Tbl.nil, tokOne, Cfg.dropThr, Cfg.putOut]
    tauto]
  refine .insert (by simp) (.insert (by simp) (BigJoin.singleton _ _) (join_emp emp)) ?_
  rw [Cfg.part_out_of (FMap.val_insert_self ..)]
  exact join_emp emp

/-- The return is an actual marked system move, enabled beside the empty pool. -/
theorem marked : (sys M sem L).move (D, outside, old running) true (D, outside, old done) := by
  have h := LbThr.out (E := E) (q := PUnit.unit) (V := ∅) (P := ∅) (g₁ := emp)
    (BStep.ret (M := M) (sem := sem) head) rfl ⟨D, known.pool, known.state, by simp⟩ returned
  have inner : L.move (old running) ∅ ∅ .quiet true (old done) :=
    .inl ⟨by simpa using h, fun _ => trivial⟩
  have shown (σ : Config) : FitsAt sem outside (L.part (old σ)) emp := by
    change FitsAt sem outside (SSA.SC.Pool.stripTok ∅ emp) emp
    rw [stripTok_empty]
    exact fitEmpty
  have hmv : (sys M sem L).move (D, outside, old running) true
      (D ∪ ∅ ∪ supp (emp : Heap ℕ), outside, old done) :=
    .mk (shown running) inner (.quiet rfl) ⟨_, shown done⟩ (Finset.disjoint_empty_left _)
  simpa only [NomSepAlg.supp_emp, Finset.union_empty] using hmv

/-- A step really is necessary. The still observer has no permission at either mark. -/
theorem forced_step :
    (∀ b v, ¬ (sys M sem E).move u b v) ∧
    ∃ π v m, (sys M sem E).step u v ∧ LibJoinF M sem E D π (D, outside, old done) v m := by
  have never : ∀ b v, ¬ (sys M sem E).move u b v := by
    rintro b v ⟨_, h, _⟩
    exact h
  refine ⟨never, ?_⟩
  obtain ⟨π, v, m, step | move, rel⟩ := libJoinF_move Heap.w1 equiv
    noInv pers loc (Std.thrD16 ℕ).sem_smul (Std.tokNamed ℕ) known.env _ inside marked
  · exact ⟨π, v, m, step.2, rel⟩
  · exact (never _ _ move).elim

end

end SSA.Ve4af7af9.SC.Pool.Return
