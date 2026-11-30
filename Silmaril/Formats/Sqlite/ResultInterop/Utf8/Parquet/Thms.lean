module

public import Silmaril.Formats.Sqlite.ResultInterop.Utf8.Parquet.Defs
import Silmaril.Proofs.Formats.Sqlite.ResultInterop.Utf8.Parquet.Readback

public section

namespace Silmaril.Formats.Sqlite.ResultInterop.Utf8.Parquet

open Silmaril.SQLite.Relational
open Silmaril.Formats.Parquet

/-- Successful input observes the original checked two-leaf snapshot through EOS. -/
theorem readStream_eos {limits : FlatProjection.Events.Limits} {descriptor : Descriptor}
    {wire : Silmaril.Formats.Bytes}
    {observed : Silmaril.Formats.Arrow.MixedFlat.Timestamp.Stream}
    (read : readStream limits descriptor wire = .ok observed) :
    ∃ checked : FlatProjection.Events.Checked,
      FlatProjection.Events.openFile limits wire #[0, 1] = .ok checked ∧
      checked.snapshot.metadata.schema.length = 3 ∧ observed.fields = fields descriptor ∧
      (checked.trace limits).termination = .eos ∧
      FlatProjection.Events.ToIpc.observation (checked.trace limits) = observed :=
  Proofs.Formats.Sqlite.ResultInterop.Utf8.Parquet.readStream_eos read

/-- Reading the actual annotated Parquet bytes recovers the exact ordered
SQLite storage values and their typed observation. -/
theorem decode_encode {limits : FlatProjection.Events.Limits} {descriptor : Descriptor}
    {source : List (List SqlValue)} {wire : Silmaril.Formats.Bytes}
    (written : encode limits descriptor source = .ok wire) :
    ∃ table : Table descriptor,
      toTable descriptor source = .ok table ∧ decode limits descriptor wire = .ok ⟨table, source⟩ :=
  Proofs.Formats.Sqlite.ResultInterop.Utf8.Parquet.decode_encode written

/-- Recovering the SQLite storage rows leaves the typed table recoverable exactly. -/
theorem decode_toTable {limits : FlatProjection.Events.Limits} {descriptor : Descriptor}
    {wire : Silmaril.Formats.Bytes} {result : Readback descriptor}
    (read : decode limits descriptor wire = .ok result) :
    toTable descriptor result.rows = .ok result.table :=
  Proofs.Formats.Sqlite.ResultInterop.Utf8.Parquet.decode_toTable read

/-- Successful re-export under the sink's limits retains the original
observation even when its input had different row group boundaries. -/
theorem decode_reencode {sourceLimits sinkLimits : FlatProjection.Events.Limits} {descriptor : Descriptor}
    {wire output : Silmaril.Formats.Bytes} {result : Readback descriptor}
    (read : decode sourceLimits descriptor wire = .ok result)
    (written : encode sinkLimits descriptor result.rows = .ok output) :
    decode sinkLimits descriptor output = .ok result :=
  Proofs.Formats.Sqlite.ResultInterop.Utf8.Parquet.decode_reencode read written

end Silmaril.Formats.Sqlite.ResultInterop.Utf8.Parquet
