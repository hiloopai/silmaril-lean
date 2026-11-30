module

import Silmaril.Computability.BusyBeaver.Beeping.Thms
import Silmaril.Computability.BusyBeaver.Thms
meta import Silmaril.Computability.BusyBeaver.Beeping.Defs
meta import Silmaril.Computability.BusyBeaver.Defs

namespace Silmaril.Computability.BusyBeaver

private def immediateHalt : BeepingMachine Unit Unit := ⟨⟨fun _ _ => none⟩, ()⟩

#guard immediateHalt.beepAt 0 = false
#guard immediateHalt.lastBeepWithin 0 = none
#guard immediateHalt.machine.haltWithin 1 = some 1
#guard immediateHalt.lastBeepWithin 1 = some 1
#guard immediateHalt.beepAt 2 = false

example : 1 ∈ immediateHalt.beepScore :=
  immediateHalt.beepScore_of_haltWithin (fuel := 1) (halt := 1) rfl

private def silentHalt : BeepingMachine Bool Unit := ⟨⟨fun _ _ => none⟩, true⟩

#guard silentHalt.lastBeepWithin 8 = none

example : silentHalt.NeverBeeps :=
  silentHalt.zero_mem_beepScore_iff.mp
    (silentHalt.beepScore_of_haltWithin (fuel := 1) (halt := 1) rfl)

-- The first attempt enters true and the second halts from true.
private def delayedBeep : BeepingMachine Bool Unit :=
  ⟨⟨fun state _ => if state then none else some ⟨(), .right, true⟩⟩, true⟩

#guard delayedBeep.lastBeepWithin 1 = none
#guard delayedBeep.lastBeepWithin 2 = some 2

example : 2 ∈ delayedBeep.beepScore :=
  delayedBeep.beepScore_of_haltWithin (fuel := 2) (halt := 2) rfl

-- The same nonhalting run can give either a final beep or arbitrarily late beeps.
private def drift : Machine Bool Unit := ⟨fun _ _ => some ⟨(), .right, true⟩⟩

private def firstOnly : BeepingMachine Bool Unit := ⟨drift, false⟩
private def perpetual : BeepingMachine Bool Unit := ⟨drift, true⟩

private theorem drift_after_step (start : Config Bool Unit) (n : Nat) :
    ∃ c, drift.runFrom (n + 1) start = some c ∧ c.state = true := by
  induction n with
  | zero => exact ⟨_, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨c, hrun, _⟩ := ih
    rw [drift.runFrom_succ_last, hrun]
    exact ⟨_, rfl, rfl⟩

example : ¬ drift.haltTime.Dom := by
  intro hhalt
  obtain ⟨halt, hfirst⟩ := drift.haltTime_dom_iff.mp hhalt
  have hnone := ((drift.firstHaltFrom_iff_first_none Machine.initial halt).mp hfirst).1
  cases halt with
  | zero => cases hnone
  | succ n =>
    obtain ⟨c, hrun, _⟩ := drift_after_step Machine.initial n
    rw [hrun] at hnone
    cases hnone

#guard firstOnly.lastBeepWithin 8 = some 1
#guard perpetual.lastBeepWithin 1 = none
#guard perpetual.lastBeepWithin 8 = some 8

example : firstOnly.FinalBeep 1 := by
  refine ⟨rfl, ?_⟩
  rintro (_ | (_ | n)) ht
  · omega
  · omega
  · obtain ⟨c, hrun, hstate⟩ := drift_after_step Machine.initial n
    simp [BeepingMachine.beepAt, BeepingMachine.beepAtFrom, firstOnly, hrun, hstate]

private theorem perpetual_infinitelyOften : perpetual.InfinitelyOften := by
  intro cutoff
  refine ⟨cutoff + 2, by omega, ?_⟩
  obtain ⟨c, hrun, hstate⟩ := drift_after_step Machine.initial cutoff
  simp [BeepingMachine.beepAt, BeepingMachine.beepAtFrom, perpetual, hrun, hstate]

example : ¬ perpetual.beepScore.Dom := by
  rw [perpetual.beepScore_dom_iff, perpetual.eventuallySilent_iff_not_infinitelyOften]
  exact fun h => h perpetual_infinitelyOften

example : maxBeepScore Unit Unit = 1 := by
  apply (maxBeepScore_spec Unit Unit 1).mpr
  refine ⟨⟨immediateHalt, Or.inl ⟨rfl, ?_⟩⟩, ?_⟩
  · intro t ht
    exact immediateHalt.beepAt_false_after_halt
      ((immediateHalt.machine.mem_haltTime_iff 1).mpr ⟨Machine.initial, rfl, rfl⟩) ht
  intro m t ht
  cases hslot : m.machine.transition () () with
  | none =>
    have hhalt : m.machine.haltWithin 1 = some 1 := by
      simp [Machine.haltWithin, Machine.haltWithinFrom, Machine.runFor, Machine.step, hslot]
    have hscore : 1 ∈ m.beepScore := by
      simpa [BeepingMachine.lastBeepWithin, BeepingMachine.lastBeepWithinFrom,
        BeepingMachine.beepAtFrom, Machine.step, hslot] using m.beepScore_of_haltWithin hhalt
    exact (Part.mem_unique ((m.mem_beepScore_iff t).mpr ht) hscore).le
  | some i =>
    have hrun (n : Nat) : ∃ c, m.machine.runFrom n Machine.initial = some c := by
      induction n with
      | zero => exact ⟨_, rfl⟩
      | succ n ih =>
        obtain ⟨c, hc⟩ := ih
        rw [m.machine.runFrom_succ_last, hc]
        change ∃ next, m.machine.step c = some next
        unfold Machine.step
        rw [show m.machine.transition c.state c.tape.head = some i from hslot]
        exact ⟨_, rfl⟩
    have hinfinite : m.InfinitelyOften := by
      intro n
      obtain ⟨c, hc⟩ := hrun n
      exact ⟨n + 1, Nat.lt_succ_self n, by simp [BeepingMachine.beepAt, BeepingMachine.beepAtFrom, hc]⟩
    have hdom : m.beepScore.Dom := Part.dom_iff_mem.mpr ⟨t, (m.mem_beepScore_iff t).mpr ht⟩
    exact False.elim (m.eventuallySilent_iff_not_infinitelyOften.mp (m.beepScore_dom_iff.mp hdom) hinfinite)

end Silmaril.Computability.BusyBeaver
