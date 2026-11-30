module

public import Silmaril.Formats.Hive.Manifest.ParquetSnapshot.Heterogeneous.Discovery.Projected.Defs
public import Silmaril.Formats.Hive.PartitionPath.Filename.Prefix.Defs

/-! Filename-prefix partitioning over the selected heterogeneous Parquet reader. -/

@[expose] public section

namespace Silmaril.Formats.Hive.Manifest.Heterogeneous.FilenamePrefix

open Silmaril.Relational Silmaril.Formats.Arrow
open Parquet.FlatProjection.Events (Cell)
open PartitionPath.Positional (Encoding)

/-- Bind a positional filename prefix using the heterogeneous virtual schema.
Omissions follow its missing policy and required cells must be present. -/
def prepareFile (schema : Schema) (maxFilenameBytes : Nat) (encoding : Encoding)
    (options : PartitionPath.Options) (path : String) : Except FileError (File schema.partitions Cell) :=
  Heterogeneous.prepareFileWithFileParser schema.partitions
    (PartitionPath.Filename.Prefix.parse maxFilenameBytes schema.partitions.keys encoding) options path

/-- Use the heterogeneous listing checks and its literal Parquet candidacy rule. -/
def discover (schema : Schema) (maxFilenameBytes : Nat) (encoding : Encoding)
    (options : PartitionPath.Options) (admission : Inventory.Limits) (listing : List String) :
    Except Discovery.Error (List Discovery.Occurrence) :=
  Discovery.discoverWith schema (prepareFile schema maxFilenameBytes encoding options) admission listing

/-- Open the original selected physical fields after binding the filename
prefix. Report errors at the original listing ordinal and byte lookup key. -/
def readFile (schema : Schema) (maxFilenameBytes : Nat) (encoding : Encoding)
    (options : PartitionPath.Options) (limits : Parquet.FlatProjection.Events.Limits)
    (bytes : String → Bytes) (occurrence : Discovery.Occurrence) : Trace schema :=
  Discovery.Projected.readFile schema (prepareFile schema maxFilenameBytes encoding options) limits bytes occurrence

/-- Admit the supplied listing before reading any bytes. Project each reached
file in order, with its original selected reader controlling termination. -/
def scan (schema : Schema) (maxFilenameBytes : Nat) (encoding : Encoding)
    (options : PartitionPath.Options) (admission : Inventory.Limits)
    (limits : Parquet.FlatProjection.Events.Limits) (bytes : String → Bytes) (listing : List String)
    (projection : Scan.Projection schema.output) :
    Except Discovery.Error (Events.Trace projection.schema Cell Heterogeneous.Error) :=
  Discovery.Projected.scan schema (prepareFile schema maxFilenameBytes encoding options)
    admission limits bytes listing projection

end Silmaril.Formats.Hive.Manifest.Heterogeneous.FilenamePrefix
