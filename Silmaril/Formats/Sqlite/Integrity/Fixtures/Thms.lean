module
public import Silmaril.Formats.Sqlite.Integrity.Fixtures.Defs
public import Silmaril.Formats.Sqlite.Integrity.Check.Thms

/-! # Fixture verdicts

Kernel-checked verdicts (`decide +kernel`) on the decoded fixtures. Together
with `Check/Thms.lean` they show that every verdict occurs, that the full
profile is strictly stronger than the quick profile, and that foreign keys
are independent of both. -/
public section
namespace Silmaril.Formats.Sqlite.Integrity.Fixtures

open Silmaril.Formats.Sqlite.Integrity

/-! ## Valid in both profiles -/

theorem valid_quick : check .quick {} interp valid = .pass := by decide +kernel
theorem valid_full : check .full {} interp valid = .pass := by decide +kernel
/-- The valid fixture also meets every tightening. -/
theorem valid_full_strict : check .full strict interp valid = .pass := by decide +kernel
/-- 65536-byte pages, written as page-size field 1. -/
theorem largePages_full : check .full {} interp largePages = .pass := by decide +kernel

/-- Full specification is satisfiable (the profiles are not vacuous). -/
theorem full_satisfiable : ∃ db, FullSpec {} interp db :=
  ⟨valid, (check_pass_iff .full {} interp valid).mp valid_full⟩

/-! ## Quick passes, full fails -/

theorem indexMissing_quick : check .quick {} interp indexMissing = .pass := by decide +kernel
theorem indexMissing_full : check .full {} interp indexMissing = .invalid (.index "qp") := by
  decide +kernel
theorem indexWrongValue_quick : check .quick {} interp indexWrongValue = .pass := by decide +kernel
theorem indexWrongValue_full :
    check .full {} interp indexWrongValue = .invalid (.index "qp") := by decide +kernel
theorem duplicateUnique_quick : check .quick {} interp duplicateUnique = .pass := by decide +kernel
theorem duplicateUnique_full :
    check .full {} interp duplicateUnique = .invalid (.unique "pc") := by decide +kernel

/-- The full profile is strictly stronger than the quick profile. -/
theorem quick_strictly_weaker :
    QuickSpec {} interp indexMissing ∧ ¬ FullSpec {} interp indexMissing :=
  ⟨(check_pass_iff .quick {} interp indexMissing).mp indexMissing_quick, fun spec => by
    have := (check_pass_iff .full {} interp indexMissing).mpr spec
    rw [indexMissing_full] at this; cases this⟩

/-! ## Invalid in both profiles -/

theorem notNullViolation_quick :
    check .quick {} interp notNullViolation = .invalid .notNull := by decide +kernel
theorem notNullViolation_full :
    check .full {} interp notNullViolation = .invalid .notNull := by decide +kernel
theorem badPageSize_quick : check .quick {} interp badPageSize = .invalid .geometry := by
  decide +kernel
theorem overlappingCells_quick :
    check .quick {} interp overlappingCells = .invalid (.page 2) := by decide +kernel
theorem badFragments_quick : check .quick {} interp badFragments = .invalid (.page 2) := by
  decide +kernel
theorem rowidOrder_quick : check .quick {} interp rowidOrder = .invalid (.page 2) := by
  decide +kernel
theorem emptyRecord_quick : check .quick {} interp emptyRecord = .invalid (.page 5) := by
  decide +kernel
theorem orphanPage_quick : check .quick {} interp orphanPage = .invalid .catalog := by
  decide +kernel
theorem badPageType_quick : check .quick {} interp badPageType = .invalid (.page 5) := by
  decide +kernel

/-! ## Unsupported, as distinct from invalid -/

theorem interiorRoot_quick :
    check .quick {} interp interiorRoot = .unsupported .interiorPage := by decide +kernel
theorem overflowCell_quick :
    check .quick {} interp overflowCell = .unsupported .overflow := by decide +kernel
theorem walHeader_quick : check .quick {} interp walHeader = .unsupported .journalMode := by
  decide +kernel
theorem unknownSql_quick : check .quick {} interpWithoutQs valid = .unsupported .schema := by
  decide +kernel
/-- A physically corrupt page is reported even when the schema is not understood. -/
theorem unknownSql_corrupt :
    check .quick {} interpWithoutQs overlappingCells = .invalid (.page 2) := by decide +kernel

/-! ## Knobs: each tightening is independent, and none is implied -/

theorem reservedTail_default : check .full {} interp reservedTail = .pass := by decide +kernel
theorem reservedTail_zero :
    check .full { reservedTail := .zero } interp reservedTail = .invalid (.page 2) := by
  decide +kernel
theorem reservedTail_unallocatedZero :
    check .full { unallocated := .zero } interp reservedTail = .pass := by decide +kernel
theorem dirtyUnallocated_default : check .full {} interp dirtyUnallocated = .pass := by
  decide +kernel
theorem dirtyUnallocated_zero :
    check .full { unallocated := .zero } interp dirtyUnallocated = .invalid (.page 2) := by
  decide +kernel
theorem dirtyUnallocated_reservedZero :
    check .full { reservedTail := .zero } interp dirtyUnallocated = .pass := by decide +kernel
theorem trailing_default : check .full {} interp (trailing 7) = .pass := by decide +kernel
theorem trailing_wholePages :
    check .full { trailing := .wholePages } interp (trailing 7) = .invalid .trailing := by
  decide +kernel
theorem trailingPage_wholePages :
    check .full { trailing := .wholePages } interp (trailing 512) = .pass := by decide +kernel
theorem trailingPage_exact :
    check .full { trailing := .exact } interp (trailing 512) = .invalid .trailing := by
  decide +kernel

/-! ## Foreign keys are independent of both profiles -/

theorem valid_foreignKeys : foreignKeysOk interp valid = true := by decide +kernel
theorem danglingReference_full : check .full {} interp danglingReference = .pass := by
  decide +kernel
theorem danglingReference_foreignKeys : foreignKeysOk interp danglingReference = false := by
  decide +kernel
theorem notNullViolation_foreignKeys : foreignKeysOk interp notNullViolation = true := by
  decide +kernel

end Silmaril.Formats.Sqlite.Integrity.Fixtures
