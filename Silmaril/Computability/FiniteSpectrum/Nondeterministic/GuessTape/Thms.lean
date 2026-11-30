module

public import Silmaril.Computability.FiniteSpectrum.Nondeterministic.Defs
public import Silmaril.Computability.FiniteSpectrum.Nondeterministic.GuessTape.Defs
import Silmaril.Proofs.Computability.FiniteSpectrum.Nondeterministic.GuessTape.Basic

public section

namespace Silmaril.Computability.FiniteSpectrum.Nondeterministic.GuessTape

open Turing Turing.MultiTapeNTM

variable {clock suffix : List Bool}

/-- Each clock cell permits either bit write. The blank following the clock halts the loop. -/
theorem step_iff (h : suffix.length ≤ clock.length) {next : Cfg 1 Bool Unit clock} :
    machine.Step (configuration clock suffix (some ()) h) next ↔
      (∃ bit, ∃ hw : (bit :: suffix).length ≤ clock.length,
        next = configuration clock (bit :: suffix) (some ()) hw) ∨
      (suffix.length = clock.length ∧ next = configuration clock suffix none h) :=
  Proofs.step_iff h

/-- Every CSLib path has halted by the clock length plus the transition on blank. -/
theorem runsInTime (clock : List Bool) : machine.RunsInTime clock (clock.length + 1) :=
  Proofs.runsInTime clock

/-- Each halted path has filled the bank and taken at least the clock length plus one step. -/
theorem halted_bank (p : machine.ComputationPath clock) (hh : p.last.Halted) :
    ∃ bits, ∃ h : bits.length = clock.length,
      p.last = configuration clock bits none h.le ∧ clock.length + 1 ≤ p.time :=
  Proofs.halted_bank p hh

/-- Each exact-length bank occurs on a path that takes one transition per write and one to halt. -/
theorem reach_halted (h : suffix.length = clock.length) :
    ∃ p : machine.ComputationPath clock,
      p.last = configuration clock suffix none h.le ∧ p.time = clock.length + 1 :=
  Proofs.reach_halted h

/-- The halted tape banks agree with the completed write paths in the word program. -/
theorem reaches_bank_iff :
    (∃ p : machine.ComputationPath clock, ∃ h : suffix.length ≤ clock.length,
      p.last = configuration clock suffix none h) ↔
    GuessPath clock.length ⟨clock.length, []⟩ ⟨0, suffix⟩ := Proofs.reaches_bank_iff

/-- Reading rightward from one cell past the final work head gives the bank in table order. -/
theorem bank_getElem (bits : List Bool) (i : Nat) (hi : i < bits.length) :
    bank bits (1 - (bits.length : Int) + (i : Int)) = some bits[i] :=
  Proofs.bank_getElem bits i hi

end Silmaril.Computability.FiniteSpectrum.Nondeterministic.GuessTape
