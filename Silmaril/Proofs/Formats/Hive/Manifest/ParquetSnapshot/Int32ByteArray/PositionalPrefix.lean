module

public import Silmaril.Formats.Hive.Manifest.ParquetSnapshot.Int32ByteArray.PositionalPrefix.Defs
import Silmaril.Formats.Hive.Manifest.Inventory.Thms
import Silmaril.Formats.Hive.Manifest.ParquetSnapshot.Int32ByteArray.Thms
import Silmaril.Formats.Hive.PartitionPath.Positional.Prefix.Thms
import Silmaril.Proofs.Formats.Hive.Manifest.ParquetSnapshot.Int32ByteArray.Inventory

public section

namespace Silmaril.Proofs.Formats.Hive.Manifest.PositionalPrefix

open Silmaril.Relational Silmaril.Formats Silmaril.Formats.Arrow Silmaril.Formats.Parquet
open Silmaril.Formats.Hive Silmaril.Formats.Hive.Manifest
open Silmaril.Formats.Hive.Manifest.PositionalPrefix
open TypedPartitions (PartitionSchema)
open Int32ByteArrayGroup (Field)
open Int32ByteArrayGroup.File (Kind Value)
open PartitionPath.Positional (Encoding segments decodeSegment)

variable {Failure : Type} {int32 byteArray : Field} {partitions : PartitionSchema Kind}

theorem prepare_paths (admission : Inventory.Limits) (maxDirectoryBytes : Nat) (encoding : Encoding)
    (options : PartitionPath.Options) {listing : List String} {files : List (File partitions Value)}
    (accepted : PositionalPrefix.prepare int32 byteArray partitions admission maxDirectoryBytes encoding
      options listing = .ok files) :
    files.map (·.path.declared) = listing.filter Inventory.isDataPath :=
  prepareInventoryWith_paths _ _ _ _ _ _ accepted

theorem prepare_cells (admission : Inventory.Limits) (maxDirectoryBytes : Nat) (encoding : Encoding)
    (options : PartitionPath.Options) {listing : List String} {files : List (File partitions Value)}
    (accepted : PositionalPrefix.prepare int32 byteArray partitions admission maxDirectoryBytes encoding
      options listing = .ok files) (file : File partitions Value) (member : file ∈ files) :
    ∃ directory leaf values,
      splitFile file.path.declared = .ok (directory, leaf) ∧
      (segments directory).mapM (decodeSegment encoding) = .ok values ∧
      TypedPartitions.decode partitions Int32ByteArray.Ingress.convert
        ((partitions.keys.take (segments directory).length).zip (values.map some)) = .ok file.cells := by
  let parse := PartitionPath.Positional.Prefix.parse maxDirectoryBytes partitions.keys encoding
  let opts := partitionOptions partitions options
  obtain ⟨directory, leaf, entries, lexical, parsed, cells⟩ :=
    Int32ByteArrayInventory.prepare_binding (DirectoryParser.asFileParser parse) opts admission accepted file member
  change parse opts directory = .ok entries at parsed
  obtain ⟨_, _, _, values, decoded, shape, _⟩ :=
    (PartitionPath.Positional.Prefix.parse_ok_iff _ _ _ _ _ _).mp parsed
  exact ⟨directory, leaf, values, lexical, decoded, shape ▸ cells⟩

theorem scan_eq_reference (admission : Inventory.Limits) (maxDirectoryBytes : Nat) (encoding : Encoding)
    (options : PartitionPath.Options) (listing : List String)
    (limits : Int32ByteArrayGroup.File.Limits) (lookup : String → Except Failure Bytes)
    (projection : Scan.Projection (partitions.extend (Int32ByteArrayGroup.File.schema int32 byteArray)))
    (keep : Scan.Predicate partitions.toScan Value) :
    PositionalPrefix.scan admission maxDirectoryBytes encoding options listing limits lookup projection keep =
      (prepareInventoryReferenceWith (Int32ByteArrayGroup.File.schema int32 byteArray) partitions admission
        (PartitionPath.Positional.Prefix.parse maxDirectoryBytes partitions.keys encoding)
        (partitionOptions partitions options) Int32ByteArray.Ingress.convert listing).map
          (denoteInt32ByteArraySnapshots limits lookup projection keep) := by
  unfold PositionalPrefix.scan PositionalPrefix.prepare
  rw [prepareInventoryWith_eq_reference]
  cases prepareInventoryReferenceWith _ _ _ _ _ _ listing <;>
    simp [Except.map, scanInt32ByteArraySnapshots_eq_reference]

end Silmaril.Proofs.Formats.Hive.Manifest.PositionalPrefix
