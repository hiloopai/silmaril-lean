module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.Four.Defs
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.Four

/-! The exact `ordered-four-v1.parquet` bytes satisfy the ordered relation with
the exact ordered schema and cells. This is a kernel-checked theorem about the
checked-in file. The PyArrow agreement is the separate `Check.py` oracle. -/

public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.Four

open Silmaril.Relational

/-- Some admitted observation of the fixture has exactly the expected ordered
schema (`label`, `count`, `note`, `delta` with their kinds and nullability) and
exactly the expected five rows of cells. -/
theorem valid_expected : ∃ table, valid bytes table ∧ normalized table = expected :=
  Proofs.Formats.Parquet.WholeFile.Ordered.Four.valid_expected

/-- The admitted observation has four positions and five rows. -/
theorem valid_shape : ∃ table, valid bytes table ∧ table.schema.width = 4 ∧ table.rowCount = 5 := by
  obtain ⟨table, admitted, exact⟩ := valid_expected
  refine ⟨table, admitted, ?_, ?_⟩
  · have := congrArg (fun n => n.1.length) exact
    simpa [normalized, expected] using this
  · have := congrArg (fun n => n.2.length) exact
    simpa [normalized, expected, Scan.Observation.rowCount] using this

end Silmaril.Formats.Parquet.WholeFile.Ordered.Four
