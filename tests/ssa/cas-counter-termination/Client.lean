module

import Silmaril.SSA.CASCounterTermination.Thms

/-! Named clients for Neel Krishnaswami's two-increment program. -/

namespace CounterClient

open SSA Nom RAV CASCounterTermination Silmaril.SSA.MixedSCBounds

theorem exact_exit {m n : Mem ℕ} {V U : RA.View ℕ} {B : Finset ℕ} {x : Val ℕ}
    (run : RPoolExitsV (Atomic.mach ℕ)
      (St.init (Tree.forget (Atomic.counterUse (𝔸 := ℕ) (Atomic.CASUse.IFml ℕ))), Views.init V)
      m B x U n) :
    x = .num 1 ∧ ∃ l, B = {l} ∧ l ∉ supp m ∧ l ∉ supp V ∧ m.val l = none ∧
      (erase n).val l = some (.num 2) ∧ ∀ a ≠ l, n.val a = m.val a :=
  (exitsV_iff.1 run).heap

theorem terminates (m : Mem ℕ) (V : RA.View ℕ) :
    ¬ RPoolFaults (Atomic.mach ℕ) (initial V) m ∧
    ¬ RPoolDeadlocks9BA (Atomic.mach ℕ) (initial V) m ∧
    ¬ RPoolDiverges (Atomic.mach ℕ) (initial V) m ∧
    ∃ B U n, RPoolExitsV (Atomic.mach ℕ) (initial V) m B (.num 1) U n := by
  obtain ⟨safe, live, finite⟩ := total m V
  obtain ⟨l, _, _, run⟩ := returns m V
  exact ⟨safe, live, finite, {l}, _, _, run⟩

-- Name 7 is absent from memory but already in the view. Choose name 0
-- and a nonminimal allocation timestamp instead.
theorem chosen_allocation :
    let V := RA.View.pt 7 1
    RPoolExitsN9BA (Atomic.mach ℕ) 4 (initial V) FMap.empty {0} (.num 1)
      (V.set 0 7) (FMap.empty.insert 0 ⟨history V 0 5 (by decide) 2⟩) := by
  refine exitsN_iff.2 ⟨rfl, rfl, 0, 5, by decide, rfl, ?_, ?_, rfl, rfl⟩
  · simp [FMap.supp_empty]
  · intro h
    have := RA.View.supp_pt_subset 7 1 h
    simp at this

theorem excluded_name {x : Val ℕ} {n : Mem ℕ} :
    ¬ RPoolExits (Atomic.mach ℕ) (initial (RA.View.pt 7 1)) FMap.empty {7} x n := by
  intro run
  obtain ⟨_, _, l, _, _, hb, _, fresh, _⟩ := exits_iff.1 run
  have e : 7 = l := Finset.singleton_injective hb
  subst l
  exact fresh (RA.View.mem_supp.2 (by simp))

theorem strong_and_spurious (h : Heap ℕ) :
    let σ := St.init (program ℕ)
    ¬ (strong ℕ).PoolDiverges σ h ∧ (weak ℕ).PoolDiverges σ h ∧
      ∃ l, (strong ℕ).PoolExits σ h {l} (.num 1) (h.set l (.num 2)) ∧
           (weak ℕ).PoolExits σ h {l} (.num 1) (h.set l (.num 2)) := by
  obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset (supp (𝔸 := ℕ) h)
  exact ⟨(strong_total h).2.2, weak_diverges h, l, strong_exits_iff.2 ⟨rfl, l, rfl, hl, rfl⟩,
    weak_exits_iff.2 ⟨rfl, l, rfl, hl, rfl⟩⟩

theorem history_only (w : Logs ℕ) :
    (flat ℕ).PoolDiverges (St.init (program ℕ)) w ∧
      ∃ l u, (flat ℕ).PoolExits (St.init (program ℕ)) w {l} (.num 1) u ∧
        (lastHeap u).val l = some (.num 2) := by
  obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset (supp (𝔸 := ℕ) w)
  refine ⟨flat_diverges w, l, _, flat_exits_iff.2 ⟨rfl, l, rfl, hl, rfl⟩, ?_⟩
  simp [lastHeap]

end CounterClient
