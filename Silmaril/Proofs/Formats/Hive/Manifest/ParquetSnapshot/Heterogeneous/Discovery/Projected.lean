module

public import Silmaril.Formats.Hive.Manifest.ParquetSnapshot.Heterogeneous.Discovery.Projected.Defs
import Silmaril.Formats.Hive.ParquetScan.Thms

public section

namespace Silmaril.Proofs.Formats.Hive.Manifest.Heterogeneous.Discovery.Projected

open Silmaril.Formats Hive Manifest Heterogeneous Discovery Silmaril.Relational
open Parquet.FlatProjection.Events (Cell)

theorem scan_eq_reference (schema : Schema) (prepare : String → Except FileError (File schema.partitions Cell))
    (admission : Inventory.Limits) (limits : Parquet.FlatProjection.Events.Limits)
    (bytes : String → Bytes) (listing : List String) (projection : Scan.Projection schema.output) :
    Discovery.Projected.scan schema prepare admission limits bytes listing projection =
      (discoverWith schema prepare admission listing).map (fun occurrences =>
        (ParquetScan.assemble (Discovery.Projected.readFile schema prepare limits bytes) occurrences).scan
          projection (fun _ => some true)) := by
  cases admitted : discoverWith schema prepare admission listing with
  | error cause => simp [Discovery.Projected.scan, admitted, Except.map]
  | ok occurrences =>
    simp only [Discovery.Projected.scan, admitted, Except.map,
      ParquetScan.assembleTR_eq, ParquetScan.assemble_scan]

end Silmaril.Proofs.Formats.Hive.Manifest.Heterogeneous.Discovery.Projected
