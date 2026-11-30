module

public import Silmaril.Computability.BusyBeaver.Beeping.Defs
import Silmaril.Computability.BusyBeaver.Thms
import Silmaril.Proofs.Computability.BusyBeaver.Beeping.Observation
import Silmaril.Proofs.Computability.BusyBeaver.Beeping.Maximum

public section

namespace Silmaril.Computability.BusyBeaver

namespace BeepingMachine

variable {Q Γ : Type} [Inhabited Γ] [DecidableEq Q] (m : BeepingMachine Q Γ)

@[simp] theorem beepAtFrom_zero (start : Config Q Γ) : m.beepAtFrom start 0 = false := rfl

theorem lastBeepWithinFrom_eq_none_iff (fuel : Nat) (start : Config Q Γ) :
    m.lastBeepWithinFrom fuel start = none ↔ ∀ t ≤ fuel, m.beepAtFrom start t = false :=
  Proofs.lastBeepWithinFrom_eq_none_iff m fuel start

theorem lastBeepWithinFrom_eq_some_iff (fuel : Nat) (start : Config Q Γ) (t : Nat) :
    m.lastBeepWithinFrom fuel start = some t ↔
      t ≤ fuel ∧ m.beepAtFrom start t = true ∧
        ∀ later ≤ fuel, t < later → m.beepAtFrom start later = false :=
  Proofs.lastBeepWithinFrom_eq_some_iff m fuel start t

variable [Inhabited Q]

@[simp] theorem beepAt_zero : m.beepAt 0 = false := rfl

theorem lastBeepWithin_eq_none_iff (fuel : Nat) :
    m.lastBeepWithin fuel = none ↔ ∀ t ≤ fuel, m.beepAt t = false :=
  m.lastBeepWithinFrom_eq_none_iff fuel Machine.initial

theorem lastBeepWithin_eq_some_iff (fuel t : Nat) :
    m.lastBeepWithin fuel = some t ↔
      t ≤ fuel ∧ m.beepAt t = true ∧ ∀ later ≤ fuel, t < later → m.beepAt later = false :=
  m.lastBeepWithinFrom_eq_some_iff fuel Machine.initial t

theorem eventuallySilent_iff_not_infinitelyOften : m.EventuallySilent ↔ ¬ m.InfinitelyOften :=
  Proofs.eventuallySilent_iff_not_infinitelyOften m

theorem finalBeep_unique {s t : Nat} (hs : m.FinalBeep s) (ht : m.FinalBeep t) : s = t :=
  Proofs.finalBeep_unique m hs ht

@[simp] theorem mem_beepScore_iff (t : Nat) : t ∈ m.beepScore ↔ m.BeepScore t :=
  Proofs.mem_beepScore_iff m t

theorem beepScore_dom_iff : m.beepScore.Dom ↔ m.EventuallySilent := Proofs.beepScore_dom_iff m

@[simp] theorem zero_mem_beepScore_iff : 0 ∈ m.beepScore ↔ m.NeverBeeps := by
  simp [mem_beepScore_iff, BeepScore, FinalBeep]

/-- A proof of silence beyond the bound makes the observed score exact. -/
theorem beepScore_of_quiet_after (cutoff : Nat) (hquiet : ∀ t > cutoff, m.beepAt t = false) :
    ((m.lastBeepWithin cutoff).getD 0) ∈ m.beepScore :=
  Proofs.beepScore_of_quiet_after m cutoff hquiet

theorem beepAt_false_after_halt {halt t : Nat} (h : halt ∈ m.machine.haltTime) (hlt : halt < t) :
    m.beepAt t = false := Proofs.beepAt_false_after_halt m h hlt

/-- A first halt within the observation bound suffices to certify the score. -/
theorem beepScore_of_haltWithin {fuel halt : Nat} (h : m.machine.haltWithin fuel = some halt) :
    ((m.lastBeepWithin fuel).getD 0) ∈ m.beepScore := by
  obtain ⟨hhalt, hle⟩ := (m.machine.haltWithin_realizes fuel halt).mp h
  exact m.beepScore_of_quiet_after fuel fun _ ht => m.beepAt_false_after_halt hhalt (hle.trans_lt ht)

end BeepingMachine

variable (Q Γ : Type) [Finite Q] [Finite Γ] [Inhabited Q] [Inhabited Γ] [DecidableEq Q]

theorem mem_beepingScores_iff (t : Nat) :
    t ∈ beepingScores Q Γ ↔ ∃ m : BeepingMachine Q Γ, m.BeepScore t :=
  BeepingProofs.mem_beepingScores_iff Q Γ t

/-- The maximum is attained, and it bounds every eventually silent machine's score. -/
theorem maxBeepScore_spec (t : Nat) :
    maxBeepScore Q Γ = t ↔
      (∃ m : BeepingMachine Q Γ, m.BeepScore t) ∧
        ∀ (m : BeepingMachine Q Γ) s, m.BeepScore s → s ≤ t :=
  BeepingProofs.maxBeepScore_spec Q Γ t

end Silmaril.Computability.BusyBeaver
