module

public import Silmaril.Formats.Hive.Manifest.ParquetSnapshot.Int32ByteArray.FilenamePrefix.Defs
import Silmaril.Proofs.Formats.Hive.Manifest.ParquetSnapshot.Int32ByteArray.FilenamePrefix

public section

namespace Silmaril.Formats.Hive.Manifest.FilenamePrefix

open Silmaril.Relational Silmaril.Formats.Arrow Silmaril.Formats.Parquet
open TypedPartitions (PartitionSchema)
open Int32ByteArrayGroup (Field)
open Int32ByteArrayGroup.File (Kind Value)
open PartitionPath.Positional (Encoding decodeSegment)
open PositionalPrefix (partitionOptions)

variable {Failure : Type} {int32 byteArray : Field} {partitions : PartitionSchema Kind}

/-- Discovery keeps every data occurrence in supplied order. -/
theorem prepare_paths (admission : Inventory.Limits) (maxFilenameBytes : Nat) (encoding : Encoding)
    (options : PartitionPath.Options) {listing : List String} {files : List (File partitions Value)}
    (accepted : prepare int32 byteArray partitions admission maxFilenameBytes encoding options listing = .ok files) :
    files.map (·.path.declared) = listing.filter Inventory.isDataPath :=
  Proofs.Formats.Hive.Manifest.FilenamePrefix.prepare_paths admission maxFilenameBytes encoding options accepted

/-- Each admitted virtual tuple is exactly the typed binding of its
filename's positional assignments. -/
theorem prepare_cells (admission : Inventory.Limits) (maxFilenameBytes : Nat) (encoding : Encoding)
    (options : PartitionPath.Options) {listing : List String} {files : List (File partitions Value)}
    (accepted : prepare int32 byteArray partitions admission maxFilenameBytes encoding options listing = .ok files)
    (file : File partitions Value) (member : file ∈ files) :
    ∃ directory leaf raw values,
      splitFile file.path.declared = .ok (directory, leaf) ∧
      PartitionPath.Filename.prefixTokens leaf = .ok raw ∧
      raw.mapM (decodeSegment encoding) = .ok values ∧
      TypedPartitions.decode partitions Int32ByteArray.Ingress.convert
        ((partitions.keys.take raw.length).zip (values.map some)) = .ok file.cells :=
  Proofs.Formats.Hive.Manifest.FilenamePrefix.prepare_cells admission maxFilenameBytes encoding options
    accepted file member

/-- The independent indexed admission and full group fold preserve exact
projected batches, occurrence order and the first typed failure. -/
theorem scan_eq_reference (admission : Inventory.Limits) (maxFilenameBytes : Nat) (encoding : Encoding)
    (options : PartitionPath.Options) (listing : List String)
    (limits : Int32ByteArrayGroup.File.Limits) (lookup : String → Except Failure Bytes)
    (projection : Scan.Projection (partitions.extend (Int32ByteArrayGroup.File.schema int32 byteArray)))
    (keep : Scan.Predicate partitions.toScan Value) :
    scan admission maxFilenameBytes encoding options listing limits lookup projection keep =
      (prepareInventoryReferenceWithFileParser (Int32ByteArrayGroup.File.schema int32 byteArray) partitions admission
        (PartitionPath.Filename.Prefix.parse maxFilenameBytes partitions.keys encoding)
        (partitionOptions partitions options) Int32ByteArray.Ingress.convert listing).map
          (denoteInt32ByteArraySnapshots limits lookup projection keep) :=
  Proofs.Formats.Hive.Manifest.FilenamePrefix.scan_eq_reference admission maxFilenameBytes encoding
    options listing limits lookup projection keep

end Silmaril.Formats.Hive.Manifest.FilenamePrefix
