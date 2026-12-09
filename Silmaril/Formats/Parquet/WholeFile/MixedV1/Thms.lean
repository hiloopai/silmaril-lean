module

public import Silmaril.Formats.Parquet.WholeFile.MixedV1.Defs
import Silmaril.Formats.Parquet.WholeFile.Thms
public import Silmaril.Formats.Parquet.WholeFile.Ordered.Defs
import Silmaril.Formats.Parquet.WholeFile.Ordered.Thms
import Silmaril.Proofs.Formats.Parquet.WholeFile.MixedV1

/-! The exact `mixed-v1.parquet` bytes satisfy the source-bound ordered
two-leaf PLAIN relation `WholeFile.valid` with the exact ordered schema and
cells. This is a kernel-checked theorem about the checked-in file; the oracle
agreement remains the separate executable check in `WholeFile/Tests.lean`. -/

public section

namespace Silmaril.Formats.Parquet.WholeFile.MixedV1

open Silmaril.Formats

/-- The fixture bytes are valid with observation `table`. -/
theorem valid_table : valid bytes table :=
  Proofs.Formats.Parquet.WholeFile.MixedV1.valid_table

/-- The admitted fixture is in the exact profile: PLAIN, uncompressed, INT32, BYTE_ARRAY. -/
theorem profile_table : profile exactProfile bytes table :=
  valid_profile_exact bytes table valid_table

/-- The same fixture under the ordered relation, by inclusion of the fixed profile. -/
theorem ordered_valid_table : Ordered.valid bytes table :=
  Ordered.fixed_le bytes table valid_table

theorem table_schema : table.schema = schema number text := rfl

/-- Ordered column names, physical kinds and nullability. -/
theorem table_kinds : (List.finRange table.schema.width).map table.schema.kind =
    [("number", .int32 .optional), ("text", .byteArray .optional)] := by decide

theorem table_rowCount : table.rowCount = 12 := by decide

/-- Every cell, in row and column order. -/
theorem table_cells :
    table.rows.map (fun row => ((row ⟨0, Nat.two_pos⟩ : Option Int32),
      (row ⟨1, Nat.one_lt_two⟩ : Option Bytes))) = rows := by
  decide

end Silmaril.Formats.Parquet.WholeFile.MixedV1
