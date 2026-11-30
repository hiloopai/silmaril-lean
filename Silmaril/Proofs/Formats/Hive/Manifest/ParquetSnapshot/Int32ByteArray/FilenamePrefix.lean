module

public import Silmaril.Formats.Hive.Manifest.ParquetSnapshot.Int32ByteArray.FilenamePrefix.Defs
import Silmaril.Formats.Hive.Manifest.Inventory.Thms
import Silmaril.Formats.Hive.Manifest.ParquetSnapshot.Int32ByteArray.Thms
import Silmaril.Formats.Hive.PartitionPath.Filename.Prefix.Thms
import Silmaril.Formats.Hive.PartitionPath.Positional.Prefix.Thms
import Silmaril.Proofs.Formats.Hive.Manifest.ParquetSnapshot.Int32ByteArray.Inventory

public section

namespace Silmaril.Proofs.Formats.Hive.Manifest.FilenamePrefix

open Silmaril.Relational Silmaril.Formats Silmaril.Formats.Arrow Silmaril.Formats.Parquet
open Hive Manifest
open PositionalPrefix (partitionOptions)
open TypedPartitions (PartitionSchema)
open Int32ByteArrayGroup (Field)
open Int32ByteArrayGroup.File (Kind Value)
open PartitionPath.Positional (Encoding decodeSegment)

variable {Failure : Type} {int32 byteArray : Field} {partitions : PartitionSchema Kind}

theorem prepare_paths (admission : Inventory.Limits) (maxFilenameBytes : Nat) (encoding : Encoding)
    (options : PartitionPath.Options) {listing : List String} {files : List (File partitions Value)}
    (accepted : Manifest.FilenamePrefix.prepare int32 byteArray partitions admission maxFilenameBytes encoding
      options listing = .ok files) :
    files.map (·.path.declared) = listing.filter Inventory.isDataPath :=
  prepareInventoryWithFileParser_paths _ _ _ _ _ _ accepted

theorem prepare_cells (admission : Inventory.Limits) (maxFilenameBytes : Nat) (encoding : Encoding)
    (options : PartitionPath.Options) {listing : List String} {files : List (File partitions Value)}
    (accepted : Manifest.FilenamePrefix.prepare int32 byteArray partitions admission maxFilenameBytes encoding
      options listing = .ok files) (file : File partitions Value) (member : file ∈ files) :
    ∃ directory leaf raw values,
      splitFile file.path.declared = .ok (directory, leaf) ∧
      PartitionPath.Filename.prefixTokens leaf = .ok raw ∧
      raw.mapM (decodeSegment encoding) = .ok values ∧
      TypedPartitions.decode partitions Int32ByteArray.Ingress.convert
        ((partitions.keys.take raw.length).zip (values.map some)) = .ok file.cells := by
  obtain ⟨directory, leaf, entries, lexical, parsed, cells⟩ :=
    Int32ByteArrayInventory.prepare_binding _ _ admission accepted file member
  obtain ⟨_, raw, tokens, bound⟩ := (PartitionPath.Filename.Prefix.parse_ok_iff _ _ _ _ _ _ _).mp parsed
  obtain ⟨_, _, values, decoded, shape, _⟩ :=
    (PartitionPath.Positional.Prefix.parseSegments_ok_iff _ _ _ _ _).mp bound
  exact ⟨directory, leaf, raw, values, lexical, tokens, decoded, shape ▸ cells⟩

theorem scan_eq_reference (admission : Inventory.Limits) (maxFilenameBytes : Nat) (encoding : Encoding)
    (options : PartitionPath.Options) (listing : List String)
    (limits : Int32ByteArrayGroup.File.Limits) (lookup : String → Except Failure Bytes)
    (projection : Scan.Projection (partitions.extend (Int32ByteArrayGroup.File.schema int32 byteArray)))
    (keep : Scan.Predicate partitions.toScan Value) :
    Manifest.FilenamePrefix.scan admission maxFilenameBytes encoding options listing limits lookup projection keep =
      (prepareInventoryReferenceWithFileParser (Int32ByteArrayGroup.File.schema int32 byteArray) partitions admission
        (PartitionPath.Filename.Prefix.parse maxFilenameBytes partitions.keys encoding)
        (partitionOptions partitions options) Int32ByteArray.Ingress.convert listing).map
          (denoteInt32ByteArraySnapshots limits lookup projection keep) := by
  unfold Manifest.FilenamePrefix.scan Manifest.FilenamePrefix.prepare
  rw [prepareInventoryWithFileParser_eq_reference]
  cases prepareInventoryReferenceWithFileParser _ _ _ _ _ _ listing <;>
    simp [Except.map, scanInt32ByteArraySnapshots_eq_reference]

end Silmaril.Proofs.Formats.Hive.Manifest.FilenamePrefix
