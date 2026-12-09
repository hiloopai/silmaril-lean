module

import Silmaril.Formats.Sqlite.Vacuum.Profile.Thms

/-! Kernel-evaluated smoke checks for the VACUUM support lattice. -/
namespace Silmaril.Formats.Sqlite.Vacuum

private def needsFreelist : Requirements := fun
  | .initializedDatabase => true
  | .rollbackJournalHeader => true
  | .freelistPages => true
  | _ => false

example : ¬ Profile.leafTableSlice.Admits needsFreelist := by decide +kernel

example : Profile.leafTableFreelistSlice.Admits needsFreelist := by decide +kernel

example : Profile.arbitraryReadOnly.Admits needsFreelist := by decide +kernel

example : gate (invalid := Empty) Profile.leafTableSlice needsFreelist 7 =
    .unsupported (.profile [.freelistPages]) := by decide +kernel

example : gate (invalid := Empty) Profile.leafTableFreelistSlice needsFreelist 7 = .ok 7 := by
  decide +kernel

example : gate (invalid := Empty) Profile.arbitraryReadOnly needsFreelist 7 = .ok 7 := by
  decide +kernel

example : Profile.leafTableSlice.Refines Profile.leafTableFreelistSlice := by
  intro feature h
  cases feature <;> simp [Profile.leafTableSlice, Profile.leafTableFreelistSlice] at h ⊢

example : Profile.leafTableSlice.Refines Profile.arbitraryReadOnly := by
  exact Profile.refines_top _

end Silmaril.Formats.Sqlite.Vacuum
