module

public import Silmaril.Computability.BusyBeaver.Beeping.Catalogue.Examples.Defs
public import Silmaril.Computability.BusyBeaver.Thms

public section

namespace Silmaril.Computability.BusyBeaver.BeepingCatalogue.Examples.Proofs

private theorem drift_after_step (start : Config Bool Unit) (n : Nat) :
    ∃ c, drift.runFrom (n + 1) start = some c ∧ c.state = true := by
  induction n with
  | zero => exact ⟨driftNext start, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨c, hrun, _⟩ := ih
    rw [drift.runFrom_succ_last, hrun]
    exact ⟨driftNext c, rfl, rfl⟩

theorem firstOnly_silent : firstOnly.SilentAfter 1 := by
  rintro (_ | (_ | n)) ht
  · omega
  · omega
  · obtain ⟨c, hrun, hstate⟩ := drift_after_step driftStart n
    simp [Point.beepAt, firstOnly, native, BeepingMachine.beepAtFrom, driftFromFalse, hrun, hstate]

theorem never_beeps : never.NeverBeeps := by
  rintro (_ | (_ | n))
  · rfl
  · rfl
  · obtain ⟨c, hrun, hstate⟩ := drift_after_step driftOne n
    simp [Point.beepAt, never, native, BeepingMachine.beepAtFrom, driftFromFalse, hrun, hstate]

theorem perpetual_infinitelyOften : perpetual.InfinitelyOften := by
  intro cutoff
  refine ⟨cutoff + 2, by omega, ?_⟩
  obtain ⟨c, hrun, hstate⟩ := drift_after_step driftStart cutoff
  simp [Point.beepAt, perpetual, native, BeepingMachine.beepAtFrom, driftFromTrue, hrun, hstate]

end Silmaril.Computability.BusyBeaver.BeepingCatalogue.Examples.Proofs
