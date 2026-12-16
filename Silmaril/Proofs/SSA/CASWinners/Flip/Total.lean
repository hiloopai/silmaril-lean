module

public import Silmaril.Proofs.SSA.CASWinners.Flip.Budget
public import Silmaril.Proofs.SSA.CASWinners.Flip.Progress

public section
namespace SSA.CASWinners.Flip.Proofs

open Nom RAV
variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]
    {c d : St A (Atomic.asig A) X × Views A} {m n : Mem A}
    {out : Val A → X} {V U : RA.View A} {x : X} {B : Finset A} {k j : ℕ}

theorem Budget.reaches (h : Budget c m k) (reach : RPoolReaches (Atomic.mach A) c m d n) :
    ∃ j, Budget d n j := by
  induction reach generalizing k with
  | refl => exact ⟨k, h⟩
  | step s _ ih => obtain ⟨_, hs, _⟩ := h.step s; exact ih hs

theorem Budget.exits (h : Budget c m k) :
    ∃ B x V n, RPoolExitsV (Atomic.mach A) c m B x V n := by
  induction k generalizing c m with
  | zero =>
    obtain ⟨_, _, done⟩ | ⟨_, _, _, _, step⟩ := h.progress
    · exact ⟨_, _, _, _, .done done⟩
    · obtain ⟨_, _, bad⟩ := h.step step; cases bad
  | succ k ih =>
    obtain ⟨bad, _⟩ | ⟨_, _, _, _, step⟩ := h.progress
    · cases bad
    · obtain ⟨_, next, e⟩ := h.step step
      cases Nat.succ.inj e
      obtain ⟨_, _, _, _, run⟩ := ih next
      exact ⟨_, _, _, _, .step step run⟩

theorem Budget.length (h : Budget c m k) (run : RPoolExitsN9BA (Atomic.mach A) j c m B x U n) :
    j = k := by
  induction run generalizing k with
  | done done =>
    obtain ⟨e, _⟩ | ⟨⟨_, enabled⟩, _⟩ := h.progress
    · exact e.symm
    · exact (St.not_done_of_enabled enabled ⟨_, done⟩).elim
  | step s _ ih =>
    obtain ⟨_, next, e⟩ := h.step s
    rw [ih next, e]

theorem Budget.total (h : Budget c m k) :
    ¬ RPoolFaults (Atomic.mach A) c m ∧ ¬ RPoolDeadlocks9BA (Atomic.mach A) c m ∧
      ¬ RPoolDiverges (Atomic.mach A) c m := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, _, reach, fault⟩
    obtain ⟨_, next⟩ := h.reaches reach
    exact next.not_fault fault
  · rintro ⟨_, _, reach, stuck⟩
    obtain ⟨_, next⟩ := h.reaches reach
    rcases stuck with ⟨notDone, blocked⟩ | ⟨_, _, _, _, _, empty⟩
    · obtain ⟨_, done⟩ | ⟨⟨i, enabled⟩, _⟩ := next.progress
      · exact notDone done
      · exact blocked i enabled
    · exact Atomic.not_blocked _ _ empty
  · rintro ⟨D, start, again⟩
    induction k using Nat.strong_induction_on generalizing c m with
    | ind k ih =>
      obtain bot | ⟨_, _, _, step, cont⟩ := again _ _ start
      · exact h.not_bot bot
      · obtain ⟨j, next, e⟩ := h.step step
        exact ih j (by omega) next cont

end SSA.CASWinners.Flip.Proofs
