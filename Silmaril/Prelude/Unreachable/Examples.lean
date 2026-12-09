module

public import Silmaril.Prelude.Unreachable.Thms
public import Silmaril.Prelude.Marker.Thms
public import Silmaril.Prelude.UB.Thms

/-! # Examples: several recognisers on one explicit model

`Status` is a small local model, not a library carrier. It carries UB, poison, uninit and
unreachable recognisers at once. The instances are `local`; the library adds none.

The UB and unreachable recognisers are chosen so that neither implies the other, and they still
overlap:

* `undefined` is UB and not unreachable;
* `unreachable` is unreachable and not UB;
* `trap` is both.
-/

public section

namespace Silmaril.UnreachableExamples

open Silmaril

/-- A toy execution status. -/
inductive Status where
  | ok
  | poisoned
  | uninitRead
  | undefined
  | trap
  | unreachable
  deriving DecidableEq

section Model

local instance : RecognizesUB Status := ⟨fun s => s = .undefined ∨ s = .trap⟩
local instance : HasUB Status := ⟨.undefined, Or.inl rfl⟩
local instance : RecognizesPoison Status := ⟨fun s => s = .poisoned⟩
local instance : HasPoison Status := ⟨.poisoned, rfl⟩
local instance : RecognizesUninit Status := ⟨fun s => s = .uninitRead⟩
local instance : HasUninit Status := ⟨.uninitRead, rfl⟩
local instance : RecognizesUnreachable Status := ⟨fun s => s = .unreachable ∨ s = .trap⟩
local instance : HasUnreachable Status := ⟨.unreachable, Or.inl rfl⟩

example : IsUB (HasUB.ub : Status) := HasUB.isUB_ub
example : IsPoison (HasPoison.poison : Status) := HasPoison.isPoison_poison
example : IsUninit (HasUninit.uninit : Status) := HasUninit.isUninit_uninit
example : IsUnreachable (HasUnreachable.unreachable : Status) :=
  HasUnreachable.isUnreachable_unreachable

/-- The four chosen markers are pairwise distinct. -/
example :
    let u : Status := HasUB.ub
    let p : Status := HasPoison.poison
    let i : Status := HasUninit.uninit
    let r : Status := HasUnreachable.unreachable
    u ≠ p ∧ u ≠ i ∧ u ≠ r ∧ p ≠ i ∧ p ≠ r ∧ i ≠ r := by
  decide

/-- Overlap is allowed: `trap` is recognised both as UB and as unreachable. -/
example : IsUB Status.trap ∧ IsUnreachable Status.trap := ⟨Or.inr rfl, Or.inr rfl⟩

/-- `undefined` is UB and not unreachable. -/
example : IsUB Status.undefined ∧ ¬ IsUnreachable Status.undefined :=
  ⟨Or.inl rfl, fun h => by rcases h with h | h <;> cases h⟩

/-- `unreachable` is unreachable and not UB. -/
example : IsUnreachable Status.unreachable ∧ ¬ IsUB Status.unreachable :=
  ⟨Or.inl rfl, fun h => by rcases h with h | h <;> cases h⟩

/-- UB does not imply unreachable in this model. -/
example : ¬ ∀ s : Status, IsUB s → IsUnreachable s := fun h => by
  rcases h .undefined (Or.inl rfl) with h | h <;> cases h

/-- Unreachable does not imply UB in this model. -/
example : ¬ ∀ s : Status, IsUnreachable s → IsUB s := fun h => by
  rcases h .unreachable (Or.inl rfl) with h | h <;> cases h

end Model

end Silmaril.UnreachableExamples
