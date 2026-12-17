module

import Silmaril.SSA.CASCounterPair.Thms

/-! Two fork/join schedules for the same names, counter, view and original
increment of Neel Krishnaswami. The loser really runs at a stale view. -/

namespace CounterPairClient

open SSA Nom RAV CASCounterPair Silmaril.SSA.MixedSCBounds

private def V := RA.View.pt 7 1
private def m : Mem ℕ := FMap.empty
private theorem ht : 0 < 5 := by decide

private theorem fresh (b : ℕ) (h : b ≠ 7) : b ∉ supp m ∪ supp V := by
  simp only [m, FMap.supp_empty, Finset.empty_union]
  exact fun e => h (Finset.mem_singleton.1 (RA.View.supp_pt_subset 7 1 e))

private theorem loc : 2 ∉ supp m ∪ supp V := fresh 2 (by decide)
private theorem handle : 3 ∉ insert 2 (supp m ∪ supp V) := by
  rw [Finset.mem_insert, not_or]
  exact ⟨by decide, fresh 3 (by decide)⟩

-- Both original increments occur at location 2. Only the first turn
-- is a scheduling choice. Reach this state for either choice.
theorem either_first (i : Side) :
    RPoolReaches (Atomic.mach ℕ) (St.init (program ℕ), Views.init V) m
      ((Phase.won i).pool 2 3, (Phase.won i).views V 2 3 5) ((Phase.won i).mem m V 2 5 ht) := by
  have alloc := (ra_alloc m V).2 ⟨2, 5, ht, rfl, loc, rfl, rfl⟩
  have spawn := (ra_fork 2 m V 5 ht loc).2 ⟨3, rfl, handle, rfl, rfl⟩
  have win := (ra_step 2 3 m V 5 ht).2 ⟨rfl, _, .win i, rfl, rfl⟩
  exact .step alloc (.step spawn (.step win (.refl _ _)))

theorem stale_comparison (i : Side) {B : Finset ℕ} {r : Val ℕ ⊕ PUnit.{1}} {U : RA.View ℕ} {n : Mem ℕ} :
    let p := Phase.won i
    let loser := i.other.id 3
    let W := (p.views V 2 3 5).view loser
    i.id 3 ≠ loser ∧ (p.pool 2 3).tree loser = some (attempt 2 3 i.other (.num 0)) ∧
      W.ts 2 = 5 ∧
      ((Atomic.mach ℕ).ActStep ⟨.inr .cas, ((2, .num 0, .num 1), W)⟩ (p.mem m V 2 5 ht) B (r, U) n ↔
        B = ∅ ∧ r = .inl (.num 1) ∧ U = V.set 2 6 ∧ n = p.mem m V 2 5 ht) := by
  refine ⟨distinct 3 i, scheduled 2 3 (.miss i), ?_, ra_turn 2 3 m V 5 ht (q := .retry i) (.miss i)⟩
  rw [turn_view 2 3 V 5 (.miss i), RA.View.set_ts_self]

-- Exact counted RA runs with a common final memory and view.
theorem ra_both :
    let n := m.insert 2 ⟨CASCounterTermination.history V 2 5 ht 2⟩
    let c := (St.init (program ℕ), Views.init V)
    RPoolExitsN9BA (Atomic.mach ℕ) 6 c m {2, 3} (.num 0) (V.set 2 7) n ∧
    RPoolExitsN9BA (Atomic.mach ℕ) 6 c m {2, 3} (.num 1) (V.set 2 7) n :=
  ⟨ra_exitsN_iff.2 ⟨rfl, .inl rfl, 2, 3, 5, ht, rfl, loc, handle, rfl, rfl⟩,
   ra_exitsN_iff.2 ⟨rfl, .inr rfl, 2, 3, 5, ht, rfl, loc, handle, rfl, rfl⟩⟩

theorem sc_both :
    let h := erase m
    let c := St.init (program ℕ)
    (strong ℕ).PoolExitsN 6 c h {2, 3} (.num 0) (h.set 2 (.num 2)) ∧
    (strong ℕ).PoolExitsN 6 c h {2, 3} (.num 1) (h.set 2 (.num 2)) := by
  have last : (CASCounterTermination.history V 2 5 ht 2).lastVal = .num 2 :=
    congrArg Prod.fst (CASCounterTermination.latest V 2 5 ht 2).2.2
  have e := erase_insert m 2 (CASCounterTermination.history V 2 5 ht 2)
  rw [last] at e
  exact ⟨(project_iff.1 ⟨_, _, ra_both.1, e⟩).1, (project_iff.1 ⟨_, _, ra_both.2, e⟩).1⟩

-- Strong SC can choose a child name that occurs only in the RA input view.
theorem name_boundary :
    (strong ℕ).PoolExitsN 6 (St.init (program ℕ)) (erase m) {2, 7} (.num 0) ((erase m).set 2 (.num 2)) ∧
      ¬ ∃ U n, RPoolExitsN9BA (Atomic.mach ℕ) 6 (St.init (program ℕ), Views.init V) m {2, 7} (.num 0) U n := by
  have emp : supp (𝔸 := ℕ) (erase m) = ∅ :=
    Finset.subset_empty.1 ((RAV.supp_erase_subset m).trans (by simp [m, FMap.supp_empty]))
  refine ⟨sc_exitsN_iff.2 ⟨rfl, .inl rfl, 2, 7, rfl, by simp [emp], by simp [emp], rfl⟩, ?_⟩
  rintro ⟨_, _, r⟩
  have hf := (project_iff.1 ⟨_, _, r, rfl⟩).2
  exact Finset.disjoint_left.1 hf (show 7 ∈ {2, 7} by simp)
    (Finset.mem_union_right _ (RA.View.mem_supp.2 (by simp [V])))

theorem no_infinite_run (n : Mem ℕ) (W : RA.View ℕ) (h : Heap ℕ) :
    ¬ RPoolDiverges (Atomic.mach ℕ) (St.init (program ℕ), Views.init W) n ∧
    ¬ (strong ℕ).PoolDiverges (St.init (program ℕ)) h :=
  ⟨(ra_total n W).2.2, (sc_total h).2.2⟩

end CounterPairClient
