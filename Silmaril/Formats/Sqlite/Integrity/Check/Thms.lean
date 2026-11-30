module
public import Silmaril.Formats.Sqlite.Integrity.Check.Defs
import Silmaril.Proofs.Formats.Sqlite.Integrity.Check

/-! # Exactness of the quick and full checks

For every decoded database, policy and interpretation:

* `check_pass_iff`: the check passes exactly when the profile's
  specification holds;
* `check_unsupported_iff`, `check_invalid_iff`: the other two verdicts, each
  characterized by the support conditions and the specification;
* `check_full_quick`: a full pass implies a quick pass, and
  `check_full_pass_iff` says exactly what the full profile adds;
* `FullSpec.indexCorresponds`: the shared counts and full-only membership
  give multiset equality of each index with its expected entries.

The fixtures (`Fixtures/Thms.lean`) show that each verdict and the strict gap
between the profiles occur. -/
public section
namespace Silmaril.Formats.Sqlite.Integrity

theorem physicalGap?_eq_none_iff (db : Database) :
    physicalGap? db = none ↔ PhysicalSupported db :=
  Proofs.Formats.Sqlite.Integrity.physicalGap?_eq_none_iff db

theorem logicalGap?_eq_none_iff (interp : Interpretation) (db : Database) :
    logicalGap? interp db = none ↔ LogicalSupported interp db :=
  Proofs.Formats.Sqlite.Integrity.logicalGap?_eq_none_iff interp db

theorem physicalFailure?_eq_none_iff (policy : Policy) (db : Database) :
    physicalFailure? policy db = none ↔ PhysicalSpec policy db :=
  Proofs.Formats.Sqlite.Integrity.physicalFailure?_eq_none_iff policy db

theorem check_pass_iff (profile : Profile) (policy : Policy) (interp : Interpretation)
    (db : Database) : check profile policy interp db = .pass ↔ profile.Spec policy interp db :=
  Proofs.Formats.Sqlite.Integrity.check_pass_iff profile policy interp db

theorem check_unsupported_iff (profile : Profile) (policy : Policy) (interp : Interpretation)
    (db : Database) : (∃ gap, check profile policy interp db = .unsupported gap) ↔
      ¬ PhysicalSupported db ∨ (PhysicalSpec policy db ∧ ¬ LogicalSupported interp db) :=
  Proofs.Formats.Sqlite.Integrity.check_unsupported_iff profile policy interp db

theorem check_invalid_iff (profile : Profile) (policy : Policy) (interp : Interpretation)
    (db : Database) : (∃ failure, check profile policy interp db = .invalid failure) ↔
      PhysicalSupported db ∧ ¬ profile.Spec policy interp db ∧
        (PhysicalSpec policy db → LogicalSupported interp db) :=
  Proofs.Formats.Sqlite.Integrity.check_invalid_iff profile policy interp db

/-- Inside the supported domain the check never answers `unsupported`. -/
theorem check_ne_unsupported (profile : Profile) (policy : Policy) (interp : Interpretation)
    (db : Database) (physical : PhysicalSupported db) (logical : LogicalSupported interp db)
    (gap : Gap) : check profile policy interp db ≠ .unsupported gap := fun h =>
  ((check_unsupported_iff profile policy interp db).mp ⟨gap, h⟩).elim (· physical)
    (fun ⟨_, n⟩ => n logical)

theorem FullSpec.toQuickSpec {policy : Policy} {interp : Interpretation} {db : Database}
    (spec : FullSpec policy interp db) : QuickSpec policy interp db := spec.quick

/-- The full profile is stronger than the quick profile. -/
theorem check_full_quick (policy : Policy) (interp : Interpretation) (db : Database)
    (full : check .full policy interp db = .pass) : check .quick policy interp db = .pass :=
  (check_pass_iff .quick policy interp db).mpr
    ((check_pass_iff .full policy interp db).mp full).quick

/-- Exactly what the full profile adds: per-row index membership and UNIQUE. -/
theorem check_full_pass_iff (policy : Policy) (interp : Interpretation) (db : Database) :
    check .full policy interp db = .pass ↔
      check .quick policy interp db = .pass ∧
        (∀ index ∈ indexesOf (objects interp db), IndexMembership db (objects interp db) index) ∧
        (∀ index ∈ indexesOf (objects interp db), UniqueHolds db (objects interp db) index) := by
  rw [check_pass_iff, check_pass_iff]
  exact ⟨fun ⟨q, i, u⟩ => ⟨q, i, u⟩, fun ⟨q, i, u⟩ => ⟨q, i, u⟩⟩

/-- In a database passing the quick profile, each table's rows have distinct
rowids. -/
theorem QuickSpec.tableRows_rowids {policy : Policy} {interp : Interpretation} {db : Database}
    (spec : QuickSpec policy interp db) {table : Object × TableDef}
    (mem : table ∈ tablesOf (objects interp db)) :
    (tableRows db table).Pairwise fun a b => a.rowid ≠ b.rowid :=
  Proofs.Formats.Sqlite.Integrity.tableRows_rowids spec mem

/-- A full pass means every index holds exactly its expected entries (as a
multiset), although the profile states only counts and per-row membership. -/
theorem FullSpec.indexCorresponds {policy : Policy} {interp : Interpretation} {db : Database}
    (spec : FullSpec policy interp db) :
    ∀ index ∈ indexesOf (objects interp db), IndexCorresponds db (objects interp db) index :=
  Proofs.Formats.Sqlite.Integrity.fullSpec_indexCorresponds spec

end Silmaril.Formats.Sqlite.Integrity
