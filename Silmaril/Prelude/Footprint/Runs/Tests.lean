module

import Silmaril.Prelude.Footprint.Runs
import Silmaril.Prelude.PossibleString.Footprint.Window

namespace Silmaril.Footprint.Runs.Tests

open Silmaril.Interval Silmaril.PossibleString Silmaril.PossibleString.Footprint Silmaril.Footprint

-- Run lists decide membership from their endpoints.
example : (1 : Nat) ∉ ofRuns [⟨0, 1⟩, ⟨2, 3⟩] := by decide
example : (2 ^ 64 + 1 : Nat) ∈ ofRuns [⟨2 ^ 64, 2 ^ 64 + 4⟩] := by decide

-- Adjacent runs are not canonical; normalizing merges them without changing the footprint.
example : ¬ Runs.Canonical [⟨0, 2⟩, ⟨2, 4⟩] := by decide
example : Runs.normalize [⟨0, 2⟩, ⟨2, 4⟩] = [⟨0, 4⟩] := by decide

-- The end of a canonical run followed by another run is a hole.
example : (1 : Nat) ∉ ofRuns [⟨0, 1⟩, ⟨2, 3⟩] := hi_not_mem_ofRuns_cons_cons (by decide)

/-! ## Maximal runs of the actual support of a read -/

/-- Data at addresses 0 and 2, with a hole at 1 and nothing from 3 on. -/
def data : Point Nat := fun i => if i = 0 ∨ i = 2 then {i} else ∅

/-- A read of `[0, 5)` has maximal runs `[0, 1)` and `[2, 3)`: the hole at 1 splits
them and the addresses past the data are not covered. -/
example : (ofWindow (pointWindow data 0 5)).toRuns (finite_ofWindow _) = [⟨0, 1⟩, ⟨2, 3⟩] := by
  refine (toRuns_eq_iff _).2 ⟨by decide, ?_⟩
  rw [ofWindow_pointWindow]
  ext i; by_cases h : i = 0 ∨ i = 2 <;> simp [data, h] <;> omega

/-- A full target at `[0, 5)`. -/
def target : Point Nat := fun i => if i < 5 then {10 + i} else ∅

/-- A source with a byte at address 2 only: a hole at 1. -/
def source : Point Nat := fun i => if i = 2 then {20} else ∅

/-- Overwriting `[1, 3)` copies the hole at 1, which splits the read's runs. -/
example : (ofWindow (pointWindow (Silmaril.PossibleString.Footprint.overwrite (ofInterval ⟨1, 3⟩) source target) 0 5)).toRuns
    (finite_ofWindow _) = [⟨0, 1⟩, ⟨2, 5⟩] := by
  refine (toRuns_eq_iff _).2 ⟨by decide, ?_⟩
  rw [ofWindow_pointWindow_overwrite]
  ext i; by_cases h2 : i = 2 <;> by_cases h5 : i < 5 <;> simp [source, target, h2, h5] <;> omega

/-- Patching keeps the target byte at the hole, so the read is one run. -/
example : (ofWindow (pointWindow (patch source target) 0 5)).toRuns (finite_ofWindow _) =
    [⟨0, 5⟩] := by
  refine (toRuns_eq_iff _).2 ⟨by decide, ?_⟩
  rw [ofWindow_pointWindow_patch]
  ext i; by_cases h2 : i = 2 <;> by_cases h5 : i < 5 <;> simp [source, target, h2, h5]

/-- Every read has exactly one canonical run list for its actual support. -/
example (p : Point Nat) (start length : Nat) :
    ∃! runs, Runs.Canonical runs ∧ ofRuns runs = ofWindow (pointWindow p start length) :=
  exists_unique_runs (finite_ofWindow _)

end Silmaril.Footprint.Runs.Tests
