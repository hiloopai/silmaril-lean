module

public import Silmaril.Prelude.Unreachable.Thms
public import Silmaril.Prelude.Marker.Thms
public import Silmaril.Prelude.UB.Thms

/-! # Examples: several recognisers on one explicit model

`Status` is a small local model, not a library carrier. It carries UB, poison, uninit and
unreachable recognisers at once. The instances are `local`; the library adds none. The
choices are illustrative: here `trap` is both UB and unreachable, which nothing forbids, and
nothing implies one from the other.
-/

public section

namespace Silmaril.UnreachableExamples

open Silmaril

/-- A toy execution status. -/
inductive Status where
  | ok
  | poisoned
  | uninitRead
  | trap
  | unreachable
  deriving DecidableEq

section Model

local instance : RecognizesUB Status := ⟨fun s => s = .trap⟩
local instance : HasUB Status := ⟨.trap, rfl⟩
local instance : RecognizesPoison Status := ⟨fun s => s = .poisoned⟩
local instance : HasPoison Status := ⟨.poisoned, rfl⟩
local instance : RecognizesUninit Status := ⟨fun s => s = .uninitRead⟩
local instance : HasUninit Status := ⟨.uninitRead, rfl⟩
local instance : RecognizesUnreachable Status := ⟨fun s => s = .unreachable ∨ s = .trap⟩
local instance : HasUnreachable Status := ⟨.unreachable, Or.inl rfl⟩

example : IsUnreachable (HasUnreachable.unreachable : Status) :=
  HasUnreachable.isUnreachable_unreachable
example : IsPoison (HasPoison.poison : Status) := HasPoison.isPoison_poison
example : IsUninit (HasUninit.uninit : Status) := HasUninit.isUninit_uninit

/-- The chosen markers are three different values here. -/
example : (HasPoison.poison : Status) ≠ HasUninit.uninit := by decide
example : (HasUnreachable.unreachable : Status) ≠ HasUB.ub := by decide

/-- Overlap is allowed: `trap` is recognised both as UB and as unreachable. -/
example : IsUB Status.trap ∧ IsUnreachable Status.trap := ⟨rfl, Or.inr rfl⟩

/-- No implication between them: the chosen unreachable status is not UB. -/
example : ¬ IsUB (HasUnreachable.unreachable : Status) := fun h => Status.noConfusion h

end Model

end Silmaril.UnreachableExamples
