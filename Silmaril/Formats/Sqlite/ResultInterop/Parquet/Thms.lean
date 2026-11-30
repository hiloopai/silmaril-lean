module

public import Silmaril.Formats.Sqlite.ResultInterop.Parquet.Defs
import Silmaril.Proofs.Formats.Sqlite.ResultInterop.Parquet

public section

namespace Silmaril.Formats.Sqlite.ResultInterop.Parquet

open Silmaril.Relational Silmaril.SQLite.Relational
open Silmaril.Formats.Relational.NamedTable.MixedIpc (Descriptor Cell)

/-- Reading the emitted Parquet bytes recovers the exact ordered typed table
and SQLite storage rows under the writer's readback policy. -/
theorem decode_encode {limits : WriteLimits} {descriptor : Descriptor} {source : List (List SqlValue)}
    {wire : Silmaril.Formats.Bytes} (written : encode limits descriptor source = .ok wire) :
    ∃ table : Scan.Table descriptor.schema Cell,
      toTable descriptor source = .ok table ∧
      decode limits.readback descriptor wire = .ok ⟨table, source⟩ :=
  Proofs.Formats.Sqlite.ResultInterop.Parquet.decode_encode written

/-- A successful read's SQLite rows convert back to its exact typed table. -/
theorem decode_toTable {limits : Silmaril.Formats.Parquet.Int32ByteArrayGroup.File.Limits}
    {descriptor : Descriptor} {wire : Silmaril.Formats.Bytes} {result : Readback descriptor}
    (read : decode limits descriptor wire = .ok result) :
    toTable descriptor result.rows = .ok result.table :=
  Proofs.Formats.Sqlite.ResultInterop.Parquet.decode_toTable read

/-- Reading, exporting under the sink's limits, and reading the new bytes
recovers the first ordered observation, independent of the input group cuts. -/
theorem decode_reencode {limits : Silmaril.Formats.Parquet.Int32ByteArrayGroup.File.Limits}
    {sink : WriteLimits} {descriptor : Descriptor} {wire output : Silmaril.Formats.Bytes}
    {result : Readback descriptor} (read : decode limits descriptor wire = .ok result)
    (written : encode sink descriptor result.rows = .ok output) :
    decode sink.readback descriptor output = .ok result :=
  Proofs.Formats.Sqlite.ResultInterop.Parquet.decode_reencode read written

end Silmaril.Formats.Sqlite.ResultInterop.Parquet
