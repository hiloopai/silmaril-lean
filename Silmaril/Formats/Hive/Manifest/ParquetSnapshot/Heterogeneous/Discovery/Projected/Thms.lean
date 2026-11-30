module

public import Silmaril.Formats.Hive.Manifest.ParquetSnapshot.Heterogeneous.Discovery.Projected.Defs
import Silmaril.Formats.Hive.Manifest.ParquetSnapshot.Heterogeneous.Thms
import Silmaril.Formats.Parquet.FlatProjection.Events.Thms
import Silmaril.Proofs.Formats.Hive.Manifest.ParquetSnapshot.Heterogeneous.Discovery.Projected

public section

namespace Silmaril.Formats.Hive.Manifest.Heterogeneous.Discovery.Projected

open Silmaril.Relational
open Parquet.FlatProjection.Events (Cell)

/-- A successful binding reads the direct selected events at the literal byte key. -/
theorem readFile_direct {schema : Schema} {prepare : String → Except FileError (File schema.partitions Cell)}
    {limits : Parquet.FlatProjection.Events.Limits} {bytes : String → Bytes}
    {occurrence : Occurrence} {bound : BoundFile schema}
    (accepted : bindFileWith schema prepare limits (Discovery.entry bytes occurrence).1 = .ok bound) :
    Parquet.FlatProjection.Events.readAll limits (bytes occurrence.1) schema.ordinals =
        .ok ⟨bound.physical.schema, bound.physical.trace limits⟩ ∧
      readFile schema prepare limits bytes occurrence =
        extend (Discovery.entry bytes occurrence) bound.partition.cells (bound.trace limits) :=
  ⟨Parquet.FlatProjection.Events.readAll_opened (Heterogeneous.bindFileWith_exact accepted).2.1,
    by simp [readFile, accepted]⟩

/-- Projecting each reached file preserves the exact ordered trace of the full scans followed by projection. -/
theorem scan_eq_reference (schema : Schema) (prepare : String → Except FileError (File schema.partitions Cell))
    (admission : Inventory.Limits) (limits : Parquet.FlatProjection.Events.Limits)
    (bytes : String → Bytes) (listing : List String) (projection : Scan.Projection schema.output) :
    scan schema prepare admission limits bytes listing projection =
      (discoverWith schema prepare admission listing).map (fun occurrences =>
        (ParquetScan.assemble (readFile schema prepare limits bytes) occurrences).scan
          projection (fun _ => some true)) :=
  Proofs.Formats.Hive.Manifest.Heterogeneous.Discovery.Projected.scan_eq_reference
    schema prepare admission limits bytes listing projection

end Silmaril.Formats.Hive.Manifest.Heterogeneous.Discovery.Projected
