module

public import Silmaril.Formats.Hive.Manifest.ParquetSnapshot.Heterogeneous.Discovery.Defs
public import Silmaril.Formats.Hive.PartitionPath.Positional.Prefix.Defs

/-! Directory-prefix partitioning over the selected heterogeneous Parquet reader. -/

@[expose] public section

namespace Silmaril.Formats.Hive.Manifest.Heterogeneous.PositionalPrefix

open Silmaril.Relational Silmaril.Formats.Arrow
open Parquet.FlatProjection.Events (Cell)
open PartitionPath.Positional (Encoding)

/-- Bind a positional directory prefix using the heterogeneous virtual schema.
Omissions follow its missing policy and required cells must be present. -/
def prepareFile (schema : Schema) (maxDirectoryBytes : Nat) (encoding : Encoding)
    (options : PartitionPath.Options) (path : String) : Except FileError (File schema.partitions Cell) :=
  Heterogeneous.prepareFileWith schema.partitions
    (PartitionPath.Positional.Prefix.parse maxDirectoryBytes schema.partitions.keys encoding) options path

/-- Use the heterogeneous listing checks and its literal Parquet candidacy rule. -/
def discover (schema : Schema) (maxDirectoryBytes : Nat) (encoding : Encoding)
    (options : PartitionPath.Options) (admission : Inventory.Limits) (listing : List String) :
    Except Discovery.Error (List Discovery.Occurrence) :=
  Discovery.discoverWith schema (prepareFile schema maxDirectoryBytes encoding options) admission listing

/-- Open the original selected physical fields after binding the directory
prefix. Report errors at the original listing ordinal and byte lookup key. -/
def readFile (schema : Schema) (maxDirectoryBytes : Nat) (encoding : Encoding)
    (options : PartitionPath.Options) (limits : Parquet.FlatProjection.Events.Limits)
    (bytes : String → Bytes) (occurrence : Discovery.Occurrence) : Trace schema :=
  let tagged := Discovery.entry bytes occurrence
  match bindFileWith schema (prepareFile schema maxDirectoryBytes encoding options) limits tagged.1 with
  | .error cause => ⟨[], .readError (.file tagged.2 tagged.1.path cause)⟩
  | .ok bound => extend tagged bound.partition.cells (bound.trace limits)

/-- Admit the supplied listing before reading any bytes. Project each reached
file in order, with its original selected reader controlling termination. -/
def scan (schema : Schema) (maxDirectoryBytes : Nat) (encoding : Encoding)
    (options : PartitionPath.Options) (admission : Inventory.Limits)
    (limits : Parquet.FlatProjection.Events.Limits) (bytes : String → Bytes) (listing : List String)
    (projection : Scan.Projection schema.output) :
    Except Discovery.Error (Events.Trace projection.schema Cell Heterogeneous.Error) :=
  (discover schema maxDirectoryBytes encoding options admission listing).map fun occurrences =>
    ParquetScan.assembleTR (fun occurrence =>
      (readFile schema maxDirectoryBytes encoding options limits bytes occurrence).scan
        projection (fun _ => some true)) occurrences

end Silmaril.Formats.Hive.Manifest.Heterogeneous.PositionalPrefix
