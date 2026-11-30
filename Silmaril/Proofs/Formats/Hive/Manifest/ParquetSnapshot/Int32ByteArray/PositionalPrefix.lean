module

public import Silmaril.Formats.Hive.Manifest.ParquetSnapshot.Int32ByteArray.PositionalPrefix.Defs
import Silmaril.Formats.Hive.Manifest.Inventory.Thms
import Silmaril.Formats.Hive.Manifest.Thms
import Silmaril.Formats.Hive.Manifest.ParquetSnapshot.Int32ByteArray.Thms
import Silmaril.Formats.Hive.PartitionPath.Positional.Prefix.Thms
import Batteries.Data.List.Lemmas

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

private theorem forall₂_mem_right {α β : Type} {relation : α → β → Prop}
    {xs : List α} {ys : List β} {y : β} (pairs : List.Forall₂ relation xs ys) (member : y ∈ ys) :
    ∃ x, relation x y := by
  induction pairs with
  | nil => simp at member
  | @cons x head xs ys first rest ih =>
    rcases List.mem_cons.mp member with rfl | tail
    · exact ⟨x, first⟩
    · exact ih tail

private theorem prepared_member (parse : DirectoryParser) (options : PartitionPath.Options)
    (admission : Inventory.Limits) {listing : List String} {files : List (File partitions Value)}
    (accepted : prepareInventoryWith (Int32ByteArrayGroup.File.schema int32 byteArray) partitions
      admission parse options Int32ByteArray.Ingress.convert listing = .ok files)
    {file : File partitions Value} (member : file ∈ files) :
    ∃ path, prepareFileWith partitions parse options Int32ByteArray.Ingress.convert path = .ok file := by
  rw [prepareInventoryWith_eq_reference] at accepted
  unfold prepareInventoryReferenceWith prepareInventoryReferenceWithFileParser at accepted
  split at accepted
  · contradiction
  · let check := fun (entry : String × Nat) =>
      Inventory.checkEntryWith (schema := partitions) parse admission.maxPathBytes options
        Int32ByteArray.Ingress.convert entry.2 entry.1
    unfold Inventory.referenceFromWithFileParser at accepted
    cases mapped : ((listing.take admission.maxEntries).zipIdx 0).mapM check with
    | error cause => simp [check, mapped, Bind.bind, Except.bind] at accepted
    | ok items =>
      cases rest : listing.drop admission.maxEntries with
      | cons path tail => simp [check, mapped, rest, Bind.bind, Except.bind, throw] at accepted
      | nil =>
        have same : items.filterMap id = files := by
          simpa [check, mapped, rest, Bind.bind, Except.bind, Pure.pure, Except.pure] using accepted
        rw [← same] at member
        obtain ⟨item, present, matched⟩ := List.mem_filterMap.mp member
        change item = some file at matched
        subst item
        obtain ⟨⟨path, index⟩, prepared⟩ :=
          forall₂_mem_right (List.mapM_eq_ok_iff_forall₂.mp mapped) present
        refine ⟨path, ?_⟩
        change Inventory.checkEntryWithFileParser parse.asFileParser admission.maxPathBytes options
          Int32ByteArray.Ingress.convert index path = .ok (some file) at prepared
        unfold Inventory.checkEntryWithFileParser at prepared
        split at prepared
        · contradiction
        · cases lexical : splitFile path with
          | error cause => simp [lexical] at prepared
          | ok parent =>
            obtain ⟨directory, leaf⟩ := parent
            cases control : Inventory.isControlLeaf leaf with
            | true => simp [lexical, control] at prepared
            | false =>
              change prepareFileWithFileParser partitions parse.asFileParser options
                Int32ByteArray.Ingress.convert path = .ok file
              cases bound : prepareFileWithFileParser partitions parse.asFileParser options
                  Int32ByteArray.Ingress.convert path with
              | error cause => simp [lexical, control, bound, Except.mapError, Except.map] at prepared
              | ok result =>
                simp [lexical, control, bound, Except.mapError, Except.map] at prepared
                exact congrArg Except.ok prepared

theorem prepare_cells (admission : Inventory.Limits) (maxDirectoryBytes : Nat) (encoding : Encoding)
    (options : PartitionPath.Options) {listing : List String} {files : List (File partitions Value)}
    (accepted : PositionalPrefix.prepare int32 byteArray partitions admission maxDirectoryBytes encoding
      options listing = .ok files) (file : File partitions Value) (member : file ∈ files) :
    ∃ directory leaf values,
      splitFile file.path.declared = .ok (directory, leaf) ∧
      (segments directory).mapM (decodeSegment encoding) = .ok values ∧
      TypedPartitions.decode partitions Int32ByteArray.Ingress.convert
        ((partitions.keys.take (segments directory).length).zip (values.map some)) = .ok file.cells := by
  obtain ⟨path, bound⟩ := prepared_member _ _ _ accepted member
  have pathExact := prepareFileWith_declared _ _ _ bound
  let parse := PartitionPath.Positional.Prefix.parse maxDirectoryBytes partitions.keys encoding
  let opts := partitionOptions partitions options
  change prepareFileWith partitions parse opts Int32ByteArray.Ingress.convert path = .ok file at bound
  cases lexical : splitFile path with
  | error cause => simp [prepareFileWith, prepareFileWithFileParser, lexical, Except.bind, Except.mapError] at bound
  | ok parent =>
    obtain ⟨directory, leaf⟩ := parent
    cases parsed : parse opts directory with
    | error cause =>
      simp [prepareFileWith, prepareFileWithFileParser, DirectoryParser.asFileParser,
        lexical, parsed, Except.bind, Except.mapError] at bound
    | ok entries =>
      obtain ⟨_, _, _, values, decoded, shape, _⟩ :=
        (PartitionPath.Positional.Prefix.parse_ok_iff _ _ _ _ _ _).mp parsed
      cases rendered : PartitionPath.render opts entries with
      | error cause =>
        simp [prepareFileWith, prepareFileWithFileParser, DirectoryParser.asFileParser,
          lexical, parsed, rendered, Except.bind, Except.mapError] at bound
      | ok canonical =>
        cases cells : TypedPartitions.decode partitions Int32ByteArray.Ingress.convert entries with
        | error cause =>
          simp [prepareFileWith, prepareFileWithFileParser, DirectoryParser.asFileParser, lexical, parsed, rendered, cells,
            Except.bind, Except.mapError, Except.map] at bound
        | ok row =>
          have same := bound
          simp [prepareFileWith, prepareFileWithFileParser, DirectoryParser.asFileParser, lexical, parsed, rendered, cells,
            Except.bind, Except.mapError, Except.map] at same
          refine ⟨directory, leaf, values, by simpa [pathExact] using lexical, decoded, ?_⟩
          rw [← shape, cells, ← same]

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
