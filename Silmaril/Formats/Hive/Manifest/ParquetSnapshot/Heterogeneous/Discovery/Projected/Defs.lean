module

public import Silmaril.Formats.Hive.Manifest.ParquetSnapshot.Heterogeneous.Discovery.Defs

/-! Ordered logical projection with a supplied heterogeneous partition binding. -/

@[expose] public section

namespace Silmaril.Formats.Hive.Manifest.Heterogeneous.Discovery.Projected

open Silmaril.Relational Silmaril.Formats.Arrow
open Parquet.FlatProjection.Events (Cell)

/-- Keep the supplied literal lookup path and original listing ordinal. -/
def readFile (schema : Schema) (prepare : String → Except FileError (File schema.partitions Cell))
    (limits : Parquet.FlatProjection.Events.Limits) (bytes : String → Bytes)
    (occurrence : Occurrence) : Trace schema :=
  let tagged := Discovery.entry bytes occurrence
  match bindFileWith schema prepare limits tagged.1 with
  | .error cause => ⟨[], .readError (.file tagged.2 tagged.1.path cause)⟩
  | .ok bound => extend tagged bound.partition.cells (bound.trace limits)

/-- Admit the entire listing, then project each reached file's selected trace. -/
def scan (schema : Schema) (prepare : String → Except FileError (File schema.partitions Cell))
    (admission : Inventory.Limits) (limits : Parquet.FlatProjection.Events.Limits)
    (bytes : String → Bytes) (listing : List String) (projection : Scan.Projection schema.output) :
    Except Discovery.Error (Events.Trace projection.schema Cell Heterogeneous.Error) :=
  (discoverWith schema prepare admission listing).map fun occurrences =>
    ParquetScan.assembleTR (fun occurrence =>
      (readFile schema prepare limits bytes occurrence).scan projection (fun _ => some true)) occurrences

end Silmaril.Formats.Hive.Manifest.Heterogeneous.Discovery.Projected
