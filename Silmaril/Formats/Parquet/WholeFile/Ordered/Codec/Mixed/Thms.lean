module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.Codec.Mixed.Defs
public import Silmaril.Formats.Parquet.WholeFile.Ordered.Codec.Defs
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.Codec.Mixed

/-! The exact pinned `mixed-codecs-v1.parquet` bytes satisfy the per-chunk
codec relation with the exact ordered schema and cells. This is a
kernel-checked theorem about the checked-in file, through the reader's
soundness theorem. The PyArrow agreement is the separate `Check.py` oracle, and
the `#guard`s in `Codec/Reader/Tests.lean` are executable controls. -/

public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.Codec.Mixed

open Silmaril.Relational
open Silmaril.Formats.Parquet.WholeFile.Ordered.Four (normalized)

/-- Some admitted observation of the fixture has exactly the expected ordered
schema (`label`, `count`, `note`, `delta` with their kinds and nullability) and
exactly the expected five rows, with `label`, `note` and `delta` chunks Snappy
and `count` chunks uncompressed. -/
theorem valid_expected : ∃ table, valid bytes table ∧ normalized table = expected :=
  Proofs.Formats.Parquet.WholeFile.Ordered.Codec.Mixed.valid_expected

/-- The admitted observation has four positions and five rows. -/
theorem valid_shape : ∃ table, valid bytes table ∧ table.schema.width = 4 ∧ table.rowCount = 5 := by
  obtain ⟨table, admitted, exact⟩ := valid_expected
  refine ⟨table, admitted, ?_, ?_⟩
  · have := congrArg (fun n => n.1.length) exact
    simpa [normalized, expected] using this
  · have := congrArg (fun n => n.2.length) exact
    simpa [normalized, expected, Scan.Observation.rowCount] using this

end Silmaril.Formats.Parquet.WholeFile.Ordered.Codec.Mixed
