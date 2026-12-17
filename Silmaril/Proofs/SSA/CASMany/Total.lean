module

public import Silmaril.Proofs.SSA.CASMany.Safe

/-! The remaining comparison budget decreases on *every* pool step,
including a stale mismatch. Bottom and blocking are checked separately. -/

public section
namespace SSA.CASMany.Proofs

open RAV Silmaril.SSA.MixedSCBounds
variable {A : Type} [DecidableEq A] [Infinite A] {s : Finset (Thr A)} {b : Tally (Thr A)}
    {l : A} {t : ℕ} {d : Pool A × Views A} {frame m : Mem A} {σ : Pool A}

theorem ra_total (hs : RState l s t frame b d m) (v : Valid s b) :
    ¬ RPoolFaults (Atomic.mach A) d m ∧ ¬ RPoolDeadlocks9BA (Atomic.mach A) d m ∧
      ¬ RPoolDiverges (Atomic.mach A) d m := by
  generalize cost : b.budget = k
  induction k using Nat.strong_induction_on generalizing b d m with
  | ind k ih =>
    have cont {B e n} (move : RPoolStep (Atomic.mach A) d m B e n) :
        ¬ RPoolFaults (Atomic.mach A) e n ∧ ¬ RPoolDeadlocks9BA (Atomic.mach A) e n ∧
          ¬ RPoolDiverges (Atomic.mach A) e n := by
      obtain ⟨_, _, c, _, tr, _, _, next⟩ := (ra_step hs v).1 move
      exact ih c.budget (cost ▸ decreases v tr) next (conserve v tr) rfl
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨_, _, reach, bad⟩
      cases reach with
      | refl => exact ra_safe hs v bad
      | step move r => exact (cont move).1 ⟨_, _, r, bad⟩
    · rintro ⟨_, _, reach, stuck⟩
      cases reach with
      | refl =>
        rcases stuck with ⟨nd, ne⟩ | ⟨_, _, _, _, _, empty⟩
        · exact (alive hs.roster v).elim nd (fun ⟨i, h⟩ => ne i h)
        · exact Atomic.not_blocked _ _ empty
      | step move r => exact (cont move).2.1 ⟨_, _, r, stuck⟩
    · rintro ⟨D, here, advance⟩
      obtain bot | ⟨_, _, _, move, more⟩ := advance _ _ here
      · exact no_bot hs.roster bot
      · exact (cont move).2.2 ⟨D, more, advance⟩

theorem sc_total (h : Heap A) (hs : Roster l s b σ) (v : Valid s b) :
    ¬ (strong A).PoolFaults σ (h.set l (.num b.writes)) ∧
      ¬ (strong A).PoolDeadlocks σ (h.set l (.num b.writes)) ∧
      ¬ (strong A).PoolDiverges σ (h.set l (.num b.writes)) := by
  generalize cost : b.budget = k
  induction k using Nat.strong_induction_on generalizing b σ with
  | ind k ih =>
    have cont {B τ g} (move : (strong A).PoolStep σ (h.set l (.num b.writes)) B τ g) :
        ¬ (strong A).PoolFaults τ g ∧ ¬ (strong A).PoolDeadlocks τ g ∧ ¬ (strong A).PoolDiverges τ g := by
      obtain ⟨_, _, c, tr, rfl, rfl⟩ := (sc_step h hs v).1 move
      exact ih c.budget (cost ▸ decreases v tr) (hs.update v tr) (conserve v tr) rfl
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨_, _, reach, bad⟩
      cases reach with
      | refl => exact sc_safe h hs v bad
      | step move r => exact (cont move).1 ⟨_, _, r, bad⟩
    · rintro ⟨_, _, reach, stuck⟩
      cases reach with
      | refl =>
        rcases stuck with ⟨nd, ne⟩ | ⟨_, _, _, _, _, empty⟩
        · exact (alive hs v).elim nd (fun ⟨i, h⟩ => ne i h)
        · exact strong_not_blocked _ _ empty
      | step move r => exact (cont move).2.1 ⟨_, _, r, stuck⟩
    · rintro ⟨D, here, advance⟩
      obtain bot | ⟨_, _, _, move, more⟩ := advance _ _ here
      · exact no_bot hs bot
      · exact (cont move).2.2 ⟨D, more, advance⟩

end SSA.CASMany.Proofs
