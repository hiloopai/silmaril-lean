module

public import Silmaril.Proofs.SSA.CASMany.History
import Silmaril.SSA.CASRetry.Thms

/-! Reads of an intermediate message really are possible. The worker
starts at the timestamp of its expectation and never moves backwards. -/

public section
namespace SSA.CASMany.Proofs

open RAV CASOutcomes
variable {A : Type} [DecidableEq A] [Infinite A] {m n : Mem A} {l : A} {t k w : ℕ}
    {h : Hist A} {V U : RA.View A} {x : Val A}

theorem success (atLoc : m.val l = some ⟨h⟩) (log : Numbered l t w h) (time : V.ts l = t + k) :
    Step l (.num k) (.num (k + 1)) V m (.inr .unit) U n ↔
      k = w ∧ U = Atomic.casVw l V h.last h.lastTs ∧
      n = m.insert l ⟨h.add (h.lastTs + 1) (Nat.succ_pos _) (.num (k + 1), U)⟩ := by
  rw [success_iff atLoc log.chain, log.first, time, (last log).1]
  simp [eq_comm]

theorem mismatch (atLoc : m.val l = some ⟨h⟩) (log : Numbered l t w h)
    (time : V.ts l = t + k) (le : k ≤ w) :
    Step l (.num k) (.num (k + 1)) V m (.inl x) U n ↔
      n = m ∧ ∃ j P, k < j ∧ j ≤ w ∧ x = .num j ∧
        h.msg (t + j) = some (x, P) ∧ U = V ⊔ P ∧ U.ts l = t + j := by
  rw [mismatch_iff atLoc]
  constructor
  · rintro ⟨_, ne, mem, u, P, read, rfl⟩
    obtain ⟨Q, prev, _⟩ := log.entry k le
    have later := CASRetry.later prev time.ge read ne
    obtain ⟨j, hj, rfl, val, clock⟩ := decode log read.1
    refine ⟨mem, j, P, by omega, hj, val, read.1, rfl, ?_⟩
    simp only [RA.View.sup_ts, time, clock]
    omega
  · rintro ⟨rfl, j, P, lt, _, rfl, msg, rfl, _⟩
    refine ⟨by rw [log.first, time]; omega, by simp [Nat.ne_of_gt lt], rfl,
      _, P, ⟨msg, .inl (by omega)⟩, rfl⟩

omit [Infinite A] in
theorem write_time (log : Numbered l t w h) (time : V.ts l = t + w) :
    (Atomic.casVw l V h.last h.lastTs).ts l = t + (w + 1) := by
  simp only [Atomic.casVw_ts_self, RA.View.sup_ts, time, (last log).2, log.last]
  omega

end SSA.CASMany.Proofs
