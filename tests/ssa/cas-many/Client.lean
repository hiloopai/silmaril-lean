module

import Silmaril.SSA.CASMany.Thms

/-! Nonvacuous clients of Neel Krishnaswami's original increment.
An actual three-worker schedule separates the RA and SC mismatch rules. -/

namespace ManyClient
open SSA RAV CASMany Silmaril.SSA.MixedSCBounds

private def V := RA.View.pt 8 1
private def m : Mem ℕ := FMap.empty
private def cell := m.insert 5 ⟨Hist.one 4 (by decide) (.num 0, V.set 5 4)⟩

/-- Two forks and six comparisons, with each possible main result. -/
theorem three (j : ℕ) (hj : j < 3) :
    ∃ B U z, RPoolExitsN9BA (Atomic.mach ℕ) 8
        (St.init (spawn 5 2), Views.init (V.set 5 4)) cell B (.num j) U z ∧
      (strong ℕ).PoolExitsN 8 (St.init (spawn 5 2)) ((erase m).set 5 (.num 0)) B (.num j) (erase z) ∧
      erase z = (erase m).set 5 (.num 3) :=
  fork_returns 5 2 j hj m V 4 (by decide)

/-- One worker has no retry. -/
theorem solo :
    ∃ B U z, RPoolExitsN9BA (Atomic.mach ℕ) 1
      (St.init (Tree.forget (Atomic.incr (Atomic.CASUse.IFml ℕ) 5)), Views.init (V.set 5 4))
        cell B (.num 0) U z := by
  obtain ⟨B, U, z, r, _⟩ := fork_returns 5 0 0 (by decide) m V 4 (by decide)
  exact ⟨B, U, z, r⟩

/-- A checked bound on all schedules of the original initialized roster. -/
theorem all_three {σ : Pool ℕ} {W : Views ℕ}
    (code : ∀ i ∈ σ.threads, σ.tree i = some (Tree.forget (Atomic.incr (Atomic.CASUse.IFml ℕ) 5)))
    (size : σ.threads.card = 3) (clock : ∀ i ∈ σ.threads, (W.view i).ts 5 = 4) :
    ¬ RPoolDiverges (Atomic.mach ℕ) (σ, W) cell ∧
      ¬ (strong ℕ).PoolDiverges σ ((erase m).set 5 (.num 0)) ∧
      ∀ {k B e n x}, RAPath ℕ k (σ, W) cell B e n → e.1.Done x →
        k - 3 ≤ 3 ∧ ∃ rank, Results σ.threads e.1 rank ∧ x = .num (rank Thr.main) := by
  have r := roster_iff.2 ⟨rfl, code⟩
  have inv := init_ra m r (by decide : 0 < 4) (RA.View.set_ts_self V 5 4) clock
  refine ⟨(ra_total inv start).2.2, (sc_total (erase m) r start).2.2, ?_⟩
  intro k B e n x p stop
  obtain ⟨_, _, hi, _, rank, ok, main, _⟩ := ra_complete inv p stop
  rw [size] at hi
  exact ⟨hi, rank, ok, main⟩

private theorem two_writes {s : Finset (Thr ℕ)} (size : s.card = 3) :
    ∃ c a, Run false (initial s) 3 c ∧ a ∈ c.pending ∧ c.writes = 2 ∧ c.value a = 0 := by
  let f := s.equivFin.symm
  let i := f ⟨0, by omega⟩
  let j := f ⟨1, by omega⟩
  let a := f ⟨2, by omega⟩
  have ji : j.val ≠ i.val := fun eq => by cases f.injective (Subtype.ext eq : j = i)
  have ai : a.val ≠ i.val := fun eq => by cases f.injective (Subtype.ext eq : a = i)
  have aj : a.val ≠ j.val := fun eq => by cases f.injective (Subtype.ext eq : a = j)
  let b := (initial s).win i
  let c := b.miss j 1
  have pending : j.val ∈ b.pending := Finset.mem_erase.2 ⟨ji, j.property⟩
  have tr₁ : Turn false (initial s) i b := .win i.property rfl
  have tr₂ : Turn false b j c := .miss 1 pending (Nat.zero_lt_succ _) le_rfl (fun _ => rfl)
  have tr₃ : Turn false c j (c.win j) := .win pending (Function.update_self ..)
  refine ⟨c.win j, a.val, .step tr₁ (.step tr₂ (.step tr₃ (.nil _))), ?_, rfl, ?_⟩
  · exact Finset.mem_erase.2 ⟨aj, Finset.mem_erase.2 ⟨ai, a.property⟩⟩
  · exact Function.update_of_ne aj _ _

/-- On the third worker's first comparison RA can read 1 or 2. The
heap projection holds 2, so strong SC can only reply with 2. -/
theorem reachable_stale :
    ∃ B e n a, RAPath ℕ 5 (St.init (spawn 5 2), Views.init (V.set 5 4)) cell B e n ∧
      e.1.tree a = some (loop 5 (.num 0)) ∧ (e.2.view a).ts 5 = 4 ∧
      (∀ j : ℕ, j = 1 ∨ j = 2 → ∃ U f, U.ts 5 = 4 + j ∧
        CASOutcomes.Step 5 (.num 0) (.num 1) (e.2.view a) n (.inl (.num j)) U n ∧
        RPoolStep (Atomic.mach ℕ) e n ∅ f n ∧ f.1.tree a = some (loop 5 (.num j))) ∧
      (∀ C (r : Val ℕ ⊕ PUnit.{1}) g, (strong ℕ).ActStep ⟨.inr .cas, (5, .num 0, .num 1)⟩ (erase n) C r g ↔
        C = ∅ ∧ r = .inl (.num 2) ∧ g = erase n) := by
  obtain ⟨B, τ, W, path, _, size, ready⟩ := forked 5 2 m V 4 (by decide)
  obtain ⟨c, a, r, pending, writes, zero⟩ := two_writes size
  have v := r.prefix_bound.1
  have hi := v.sub pending
  obtain ⟨e, n, path', hs⟩ := ra_schedule ready start r
  obtain ⟨H, atMem, log⟩ := hs.memory
  have loc : n.val 5 = some ⟨H⟩ := atMem ▸ FMap.val_insert_self ..
  have clock : (e.2.view a).ts 5 = 4 := by simpa [Tally.offset, pending, zero] using hs.clock a hi
  refine ⟨_, e, n, a, path.append path', ?_, clock, ?_, ?_⟩
  · simpa [Tally.code, pending, zero] using hs.roster.tree a hi
  · intro j hj
    have tr := Turn.miss (sc := false) j pending (by omega) (by omega) (by simp)
    obtain ⟨U, z, cmp, move, next⟩ := ra_realize hs v tr
    simp only [Tally.reply, Tally.miss, pending, ↓reduceIte, Function.update_self, zero] at cmp
    have eq := ((CASOutcomes.mismatch_iff loc).1 cmp).2.2.1
    subst z
    refine ⟨U, _, ?_, cmp, move, ?_⟩
    · simpa [Tally.offset, Tally.miss, pending, Views.view_setView_self] using next.clock a hi
    · simpa [Tally.code, Tally.miss, pending] using next.roster.tree a hi
  · intro C b g
    erw [cas_iff, atMem, (frame_values log m).1, writes]
    simp [compareSwap, Heap.set_val, eq_comm]

end ManyClient
