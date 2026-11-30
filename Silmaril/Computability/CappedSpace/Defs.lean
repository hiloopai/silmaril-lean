module

public import Silmaril.Semantics.Operational.Determinism.Fuel.Defs

@[expose] public section

namespace Silmaril.Computability.CappedSpace

open Silmaril.Semantics.Operational (StepsN)

/-- An executable deterministic transition system. `none` halts, and `accept`
is consulted only at a halt. For a fixed input, `Config` must contain all
mutable information on which future transitions depend. -/
structure Machine (Config : Type*) where
  step : Config → Option Config
  accept : Config → Bool
  space : Config → Nat

namespace Machine

variable {Config : Type*} (machine : Machine Config)

/-- The primitive transition relation. -/
def Step (source target : Config) : Prop := machine.step source = some target

/-- Each transition checks the space of its source. -/
def CappedStep (cap : Nat) (source target : Config) : Prop :=
  machine.Step source target ∧ machine.space source ≤ cap

/-- The peak space is within the cap when every transition source and the final
configuration are within it. A zero-step run checks its sole configuration. -/
def RespectsCap (cap length : Nat) (source final : Config) : Prop :=
  StepsN (machine.CappedStep cap) length source final ∧ machine.space final ≤ cap

/-- A cap-respecting run ending in an accepting halt. -/
def AcceptingRun (cap length : Nat) (source final : Config) : Prop :=
  machine.RespectsCap cap length source final ∧
    machine.step final = none ∧ machine.accept final = true

/-- A finite coding bound for configurations within the cap, including any
halting configurations. The coding is used only in the correctness proof. -/
def CapBound (cap count : Nat) : Prop :=
  ∃ encode : {c : Config // machine.space c ≤ cap} → Fin count, Function.Injective encode

/-- Check space before looking for a halt. Only transitions spend fuel, so a
cap-respecting accepting halt is detected even with zero fuel remaining. -/
def simulate (cap : Nat) (source : Config) (fuel : Nat) : Bool :=
  if machine.space source ≤ cap then
    match machine.step source with
    | none => machine.accept source
    | some target =>
      match fuel with
      | 0 => false
      | remaining + 1 => simulate cap target remaining
  else false

/-- Decide cap-respecting acceptance when `count` satisfies `CapBound`. A run
with `length` transitions uses `length + 1` configuration positions. -/
def decide (cap count : Nat) (source : Config) : Bool :=
  machine.simulate cap source (count - 1)

end Machine
end Silmaril.Computability.CappedSpace
