module

public import Silmaril.Computability.MeasuredFamily.StepMachine.Defs

public section

namespace Silmaril.Proofs.Computability.MeasuredFamily.StepMachine

open Silmaril.Computability
open Silmaril.Semantics.Operational (StepsN)

variable {Program State : Type*} {machine : StepMachine Program State}
  {source final : State} {steps fuel : Nat}

private theorem complete
    (path : StepsN (fun current next => machine.step current = some next) steps source final)
    (halted : machine.step final = none) (enough : steps ≤ fuel) :
    machine.firstHaltWithin? source fuel = some steps := by
  induction path generalizing fuel with
  | nil source => simp [StepMachine.firstHaltWithin?, halted]
  | @cons length source next final edge tail ih =>
    cases fuel with
    | zero => exact False.elim (Nat.not_succ_le_zero length enough)
    | succ fuel =>
      have move : machine.step source = some next := edge
      simp [StepMachine.firstHaltWithin?, move, ih halted (Nat.le_of_succ_le_succ enough)]

private theorem sound (found : machine.firstHaltWithin? source fuel = some steps) :
    machine.FirstHalt source steps ∧ steps ≤ fuel := by
  induction fuel generalizing source steps with
  | zero =>
    cases edge : machine.step source with
    | none =>
      have eq : 0 = steps := by simpa [StepMachine.firstHaltWithin?, edge] using found
      subst steps
      exact ⟨⟨source, .nil _, edge⟩, Nat.le_refl _⟩
    | some next => simp [StepMachine.firstHaltWithin?, edge] at found
  | succ fuel ih =>
    cases edge : machine.step source with
    | none =>
      have eq : 0 = steps := by simpa [StepMachine.firstHaltWithin?, edge] using found
      subst steps
      exact ⟨⟨source, .nil _, edge⟩, Nat.zero_le _⟩
    | some next =>
      rw [StepMachine.firstHaltWithin?, edge] at found
      obtain ⟨count, run, rfl⟩ := Option.map_eq_some_iff.mp
        (show (machine.firstHaltWithin? next fuel).map Nat.succ = some steps from found)
      obtain ⟨⟨final, path, halted⟩, within⟩ := ih run
      exact ⟨⟨final, .cons edge path, halted⟩, Nat.succ_le_succ within⟩

theorem firstHaltWithin?_eq_some :
    machine.firstHaltWithin? source fuel = some steps ↔
      machine.FirstHalt source steps ∧ steps ≤ fuel :=
  ⟨sound, fun ⟨⟨_, path, halted⟩, enough⟩ => complete path halted enough⟩

end Silmaril.Proofs.Computability.MeasuredFamily.StepMachine
