module

import Silmaril.Prelude.PossibleString.Footprint.Point

namespace Silmaril.PossibleString.Footprint.Point.Tests

open Silmaril.PossibleString Silmaril.Footprint

/-- Target: bytes at addresses 0, 1 and 2. -/
def target : Point Nat := fun i => if i < 3 then {10 + i} else ∅

/-- Source with a hole: a byte at address 0, nothing at address 1. -/
def source : Point Nat := fun i => if i = 0 then {20} else ∅

/-- The scope of the write: addresses 0 and 1. -/
abbrev scope : Footprint := ofFinset {0, 1}

-- The actual support of the source is `{0}`, not the declared scope `{0, 1}`.
example : ofSupport source = single 0 := by
  ext i; by_cases h : i = 0 <;> simp [source, h]

-- Overwrite copies the hole at address 1: the target byte there is erased.
example : Silmaril.PossibleString.Footprint.overwrite scope source target 1 = ∅ :=
  overwrite_apply_hole (by decide) (by simp [source]) _

-- Patch preserves the target byte at the hole.
example : patch source target 1 = {11} := by
  rw [patch_apply_hole (by simp [source])]; simp [target]

-- Both write address 0, and both keep address 2, outside the scope.
example : Silmaril.PossibleString.Footprint.overwrite scope source target 0 = {20} :=
  (overwrite_apply_of_mem (by decide) _ _).trans (by simp [source])
example : patch source target 0 = {20} :=
  (patch_apply_of_nonempty (by simp [source]) _).trans (by simp [source])
example : Silmaril.PossibleString.Footprint.overwrite scope source target 2 = {12} :=
  (overwrite_apply_of_not_mem (by decide) _ _).trans (by simp [target])

-- Overwrite and patch differ exactly because of the hole.
example : Silmaril.PossibleString.Footprint.overwrite scope source target ≠ patch source target := by
  intro h
  have h1 := congrFun h 1
  rw [overwrite_apply_hole (by decide) (by simp [source]),
    patch_apply_hole (by simp [source])] at h1
  simp [target] at h1

-- A restriction to the empty scope is the empty point; address zero is an ordinary cell.
example : restrict (⊥ : Footprint).cells target = empty := restrict_bot _
example : restrict (single 0).cells target 0 = {10} :=
  (restrict_apply_of_mem rfl _).trans (by simp [target])
example : restrict (single 0).cells target 1 = ∅ := restrict_apply_of_not_mem (by decide) _

-- The overwrite agrees with the source on the scope, holes included.
example : AgreeOn scope.cells (Silmaril.PossibleString.Footprint.overwrite scope source target) source := agreeOn_overwrite _ _ _

end Silmaril.PossibleString.Footprint.Point.Tests
