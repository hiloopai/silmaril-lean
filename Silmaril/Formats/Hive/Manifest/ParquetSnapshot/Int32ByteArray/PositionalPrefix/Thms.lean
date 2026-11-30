module

public import Silmaril.Formats.Hive.Manifest.ParquetSnapshot.Int32ByteArray.PositionalPrefix.Defs
import Silmaril.Proofs.Formats.Hive.Manifest.ParquetSnapshot.Int32ByteArray.PositionalPrefix

public section

namespace Silmaril.Formats.Hive.Manifest.PositionalPrefix

open Silmaril.Relational Silmaril.Formats.Arrow Silmaril.Formats.Parquet
open TypedPartitions (PartitionSchema)
open Int32ByteArrayGroup (Field)
open Int32ByteArrayGroup.File (Kind Value)
open PartitionPath.Positional (Encoding segments decodeSegment)

variable {Failure : Type} {int32 byteArray : Field} {partitions : PartitionSchema Kind}

/-- Discovery keeps every data occurrence in supplied order. -/
theorem prepare_paths (admission : Inventory.Limits) (maxDirectoryBytes : Nat) (encoding : Encoding)
    (options : PartitionPath.Options) {listing : List String} {files : List (File partitions Value)}
    (accepted : prepare int32 byteArray partitions admission maxDirectoryBytes encoding options listing = .ok files) :
    files.map (·.path.declared) = listing.filter Inventory.isDataPath :=
  Proofs.Formats.Hive.Manifest.PositionalPrefix.prepare_paths admission maxDirectoryBytes encoding options accepted

/-- Each admitted virtual tuple is exactly the typed binding of its
directory's positional assignments. -/
theorem prepare_cells (admission : Inventory.Limits) (maxDirectoryBytes : Nat) (encoding : Encoding)
    (options : PartitionPath.Options) {listing : List String} {files : List (File partitions Value)}
    (accepted : prepare int32 byteArray partitions admission maxDirectoryBytes encoding options listing = .ok files)
    (file : File partitions Value) (member : file ∈ files) :
    ∃ directory leaf values,
      splitFile file.path.declared = .ok (directory, leaf) ∧
      (segments directory).mapM (decodeSegment encoding) = .ok values ∧
      TypedPartitions.decode partitions Int32ByteArray.Ingress.convert
        ((partitions.keys.take (segments directory).length).zip (values.map some)) = .ok file.cells :=
  Proofs.Formats.Hive.Manifest.PositionalPrefix.prepare_cells admission maxDirectoryBytes encoding options
    accepted file member

/-- The independent indexed admission and full group fold preserve exact
projected batches, occurrence order and the first typed failure. -/
theorem scan_eq_reference (admission : Inventory.Limits) (maxDirectoryBytes : Nat) (encoding : Encoding)
    (options : PartitionPath.Options) (listing : List String)
    (limits : Int32ByteArrayGroup.File.Limits) (lookup : String → Except Failure Bytes)
    (projection : Scan.Projection (partitions.extend (Int32ByteArrayGroup.File.schema int32 byteArray)))
    (keep : Scan.Predicate partitions.toScan Value) :
    scan admission maxDirectoryBytes encoding options listing limits lookup projection keep =
      (prepareInventoryReferenceWith (Int32ByteArrayGroup.File.schema int32 byteArray) partitions admission
        (PartitionPath.Positional.Prefix.parse maxDirectoryBytes partitions.keys encoding)
        (partitionOptions partitions options) Int32ByteArray.Ingress.convert listing).map
          (denoteInt32ByteArraySnapshots limits lookup projection keep) :=
  Proofs.Formats.Hive.Manifest.PositionalPrefix.scan_eq_reference admission maxDirectoryBytes encoding
    options listing limits lookup projection keep

end Silmaril.Formats.Hive.Manifest.PositionalPrefix
