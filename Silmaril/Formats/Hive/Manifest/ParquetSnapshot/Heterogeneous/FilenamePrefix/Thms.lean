module

public import Silmaril.Formats.Hive.Manifest.ParquetSnapshot.Heterogeneous.FilenamePrefix.Defs
import Silmaril.Formats.Hive.Manifest.ParquetSnapshot.Heterogeneous.Discovery.Thms
import Silmaril.Formats.Hive.Manifest.ParquetSnapshot.Heterogeneous.Discovery.Projected.Thms
import Silmaril.Proofs.Formats.Hive.Manifest.ParquetSnapshot.Heterogeneous.FilenamePrefix

public section

namespace Silmaril.Formats.Hive.Manifest.Heterogeneous.FilenamePrefix

open Silmaril.Relational
open Parquet.FlatProjection.Events (Cell)
open PartitionPath.Positional (Encoding decodeSegment)

variable {schema : Schema} {maxFilenameBytes : Nat} {encoding : Encoding} {options : PartitionPath.Options}

/-- A successful file retains its literal declaration and binds the decoded
initial filename positions through the heterogeneous typed binder. -/
theorem prepareFile_cells {path : String} {file : File schema.partitions Cell}
    (accepted : prepareFile schema maxFilenameBytes encoding options path = .ok file) :
    file.path.declared = path ∧ ∃ directory leaf raw values,
      splitFile path = .ok (directory, leaf) ∧
      PartitionPath.Filename.prefixTokens leaf = .ok raw ∧
      raw.mapM (decodeSegment encoding) = .ok values ∧
      TypedPartitions.decode schema.partitions Heterogeneous.convertCell
        ((schema.partitions.keys.take raw.length).zip (values.map some)) = .ok file.cells :=
  Proofs.Formats.Hive.Manifest.Heterogeneous.FilenamePrefix.prepareFile_cells accepted

/-- Keep exactly the candidate occurrences, with their original indices and multiplicity. -/
theorem discover_occurrences {admission : Inventory.Limits} {listing : List String}
    {occurrences : List Discovery.Occurrence}
    (accepted : discover schema maxFilenameBytes encoding options admission listing = .ok occurrences) :
    occurrences = listing.zipIdx.filter (fun occurrence => Discovery.isParquetCandidate occurrence.1) :=
  Discovery.discoverWith_occurrences accepted

/-- Each successful open augments the direct selected Arrow events at the
literal supplied byte key. Its trace can end in the original decoder failure. -/
theorem readFile_direct {limits : Parquet.FlatProjection.Events.Limits} {bytes : String → Bytes}
    {occurrence : Discovery.Occurrence} {bound : BoundFile schema}
    (accepted : bindFileWith schema (prepareFile schema maxFilenameBytes encoding options)
      limits (Discovery.entry bytes occurrence).1 = .ok bound) :
    Parquet.FlatProjection.Events.readAll limits (bytes occurrence.1) schema.ordinals =
        .ok ⟨bound.physical.schema, bound.physical.trace limits⟩ ∧
      readFile schema maxFilenameBytes encoding options limits bytes occurrence =
        extend (Discovery.entry bytes occurrence) bound.partition.cells (bound.trace limits) :=
  Discovery.Projected.readFile_direct accepted

/-- Exact typed trace equality with the ordered selected file scans followed
by projection. This preserves the projected schema, batch boundaries, rows
and the first terminal outcome. -/
theorem scan_eq_reference (schema : Schema) (maxFilenameBytes : Nat) (encoding : Encoding)
    (options : PartitionPath.Options) (admission : Inventory.Limits)
    (limits : Parquet.FlatProjection.Events.Limits) (bytes : String → Bytes) (listing : List String)
    (projection : Scan.Projection schema.output) :
    scan schema maxFilenameBytes encoding options admission limits bytes listing projection =
      (discover schema maxFilenameBytes encoding options admission listing).map (fun occurrences =>
        (ParquetScan.assemble (readFile schema maxFilenameBytes encoding options limits bytes) occurrences).scan
          projection (fun _ => some true)) :=
  Discovery.Projected.scan_eq_reference schema (prepareFile schema maxFilenameBytes encoding options)
    admission limits bytes listing projection

end Silmaril.Formats.Hive.Manifest.Heterogeneous.FilenamePrefix
