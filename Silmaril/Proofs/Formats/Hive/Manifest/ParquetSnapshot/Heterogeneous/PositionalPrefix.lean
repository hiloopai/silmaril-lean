module

public import Silmaril.Formats.Hive.Manifest.ParquetSnapshot.Heterogeneous.PositionalPrefix.Defs
import Silmaril.Formats.Hive.Manifest.ParquetSnapshot.Heterogeneous.Thms
import Silmaril.Formats.Hive.Manifest.Thms
import Silmaril.Formats.Hive.ParquetScan.Thms
import Silmaril.Formats.Hive.PartitionPath.Positional.Prefix.Thms
import Silmaril.Formats.Parquet.FlatProjection.Events.Thms

public section

namespace Silmaril.Proofs.Formats.Hive.Manifest.Heterogeneous.PositionalPrefix

open Silmaril.Formats Hive Manifest Silmaril.Relational
open Silmaril.Formats.Hive.Manifest.Heterogeneous (Schema BoundFile bindFileWith extend)
open Parquet.FlatProjection.Events (Cell)
open PartitionPath.Positional (Encoding segments decodeSegment)

variable {schema : Schema} {maxDirectoryBytes : Nat} {encoding : Encoding} {options : PartitionPath.Options}

theorem prepareFile_cells {path : String} {file : File schema.partitions Cell}
    (accepted : Heterogeneous.PositionalPrefix.prepareFile schema maxDirectoryBytes encoding options path = .ok file) :
    file.path.declared = path ∧ ∃ directory leaf values,
      splitFile path = .ok (directory, leaf) ∧
      (segments directory).mapM (decodeSegment encoding) = .ok values ∧
      TypedPartitions.decode schema.partitions Heterogeneous.convertCell
        ((schema.partitions.keys.take (segments directory).length).zip (values.map some)) = .ok file.cells := by
  let parse := PartitionPath.Positional.Prefix.parse maxDirectoryBytes schema.partitions.keys encoding
  have bound : Manifest.prepareFileWith schema.partitions parse options Heterogeneous.convertCell path = .ok file :=
    Heterogeneous.prepareFileWith_exact (schema := schema) accepted
  refine ⟨prepareFileWith_declared _ _ _ bound, ?_⟩
  unfold Manifest.prepareFileWith Manifest.prepareFileWithFileParser at bound
  cases lexical : splitFile path with
  | error cause => simp [lexical, Except.bind, Except.mapError] at bound
  | ok parts =>
    obtain ⟨directory, leaf⟩ := parts
    cases parsed : parse options directory with
    | error cause =>
      simp [lexical, DirectoryParser.asFileParser, parsed, Except.bind, Except.mapError] at bound
    | ok entries =>
      cases rendered : PartitionPath.render options entries with
      | error cause =>
        simp [lexical, DirectoryParser.asFileParser, parsed, rendered, Except.bind, Except.mapError] at bound
      | ok canonical =>
        cases cells : TypedPartitions.decode schema.partitions Heterogeneous.convertCell entries with
        | error cause =>
          simp [lexical, DirectoryParser.asFileParser, parsed, rendered, cells,
            Except.bind, Except.mapError, Except.map] at bound
        | ok row =>
          simp [lexical, DirectoryParser.asFileParser, parsed, rendered, cells,
            Except.bind, Except.mapError, Except.map] at bound
          obtain ⟨_, _, _, values, decoded, shape, _⟩ :=
            (PartitionPath.Positional.Prefix.parse_ok_iff _ _ _ _ _ _).mp parsed
          exact ⟨directory, leaf, values, rfl, decoded, shape ▸ (bound ▸ cells)⟩

theorem readFile_direct {limits : Parquet.FlatProjection.Events.Limits} {bytes : String → Bytes}
    {occurrence : Heterogeneous.Discovery.Occurrence} {bound : BoundFile schema}
    (accepted : bindFileWith schema
      (Heterogeneous.PositionalPrefix.prepareFile schema maxDirectoryBytes encoding options)
      limits (Heterogeneous.Discovery.entry bytes occurrence).1 = .ok bound) :
    Parquet.FlatProjection.Events.readAll limits (bytes occurrence.1) schema.ordinals =
        .ok ⟨bound.physical.schema, bound.physical.trace limits⟩ ∧
      Heterogeneous.PositionalPrefix.readFile schema maxDirectoryBytes encoding options limits bytes occurrence =
        extend (Heterogeneous.Discovery.entry bytes occurrence) bound.partition.cells (bound.trace limits) :=
  ⟨Parquet.FlatProjection.Events.readAll_opened (Heterogeneous.bindFileWith_exact accepted).2.1,
    by simp [Heterogeneous.PositionalPrefix.readFile, accepted]⟩

theorem scan_eq_reference (schema : Schema) (maxDirectoryBytes : Nat) (encoding : Encoding)
    (options : PartitionPath.Options) (admission : Inventory.Limits)
    (limits : Parquet.FlatProjection.Events.Limits) (bytes : String → Bytes) (listing : List String)
    (projection : Scan.Projection schema.output) :
    Heterogeneous.PositionalPrefix.scan schema maxDirectoryBytes encoding options admission
      limits bytes listing projection =
      (Heterogeneous.PositionalPrefix.discover schema maxDirectoryBytes encoding options admission listing).map
        (fun occurrences =>
          (ParquetScan.assemble
            (Heterogeneous.PositionalPrefix.readFile schema maxDirectoryBytes encoding options limits bytes)
            occurrences).scan projection (fun _ => some true)) := by
  cases admitted : Heterogeneous.PositionalPrefix.discover schema maxDirectoryBytes encoding options admission listing with
  | error cause => simp [Heterogeneous.PositionalPrefix.scan, admitted, Except.map]
  | ok occurrences =>
    simp only [Heterogeneous.PositionalPrefix.scan, admitted, Except.map,
      ParquetScan.assembleTR_eq, ParquetScan.assemble_scan]

end Silmaril.Proofs.Formats.Hive.Manifest.Heterogeneous.PositionalPrefix
