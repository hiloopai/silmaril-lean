module

public import Silmaril.Computability.MeasuredFamily.Defs
public import Silmaril.Semantics.Operational.Determinism.Fuel.Defs

@[expose] public section

namespace Silmaril.Computability

open Silmaril.Semantics.Operational (StepsN)

/-- A deterministic machine whose step function returns `none` exactly at a
halt. Models with distinct stuck or error outcomes must account for them
when supplying this interface. -/
structure StepMachine (Program State : Type*) where
  initial : Program → State
  step : State → Option State

namespace StepMachine

variable {Program State : Type*}

/-- Count primitive transitions to the terminal state in the shared sized
step relation. A terminal state has no outgoing transition. -/
def FirstHalt (machine : StepMachine Program State) (source : State) (steps : Nat) : Prop :=
  ∃ final, StepsN (fun current next => machine.step current = some next) steps source final ∧
    machine.step final = none

/-- Detect a halt at the current state before spending fuel. The result is
the exact transition count if the halt falls within the inclusive budget. -/
def firstHaltWithin? (machine : StepMachine Program State) (source : State) (fuel : Nat) :
    Option Nat :=
  match machine.step source with
  | none => some 0
  | some next =>
    match fuel with
    | 0 => none
    | fuel + 1 => (firstHaltWithin? machine next fuel).map Nat.succ

end StepMachine
end Silmaril.Computability
