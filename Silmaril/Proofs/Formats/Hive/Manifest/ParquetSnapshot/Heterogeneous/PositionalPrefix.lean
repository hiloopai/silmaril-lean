module

public import Silmaril.Formats.Hive.Manifest.ParquetSnapshot.Heterogeneous.PositionalPrefix.Defs
import Silmaril.Formats.Hive.Manifest.ParquetSnapshot.Heterogeneous.Thms
import Silmaril.Formats.Hive.PartitionPath.Positional.Prefix.Thms

public section

namespace Silmaril.Proofs.Formats.Hive.Manifest.Heterogeneous.PositionalPrefix

open Silmaril.Formats Hive Manifest Silmaril.Relational
open Silmaril.Formats.Hive.Manifest.Heterogeneous (Schema)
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
  let parse : DirectoryParser :=
    PartitionPath.Positional.Prefix.parse maxDirectoryBytes schema.partitions.keys encoding
  have bound : Heterogeneous.prepareFileWithFileParser schema.partitions parse.asFileParser
      options path = .ok file := accepted
  obtain ⟨literal, directory, leaf, entries, lexical, parsed, cells⟩ :=
    Heterogeneous.prepareFileWithFileParser_binding (schema := schema) bound
  obtain ⟨_, _, _, values, decoded, shape, _⟩ :=
    (PartitionPath.Positional.Prefix.parse_ok_iff _ _ _ _ _ _).mp parsed
  exact ⟨literal, directory, leaf, values, lexical, decoded, shape ▸ cells⟩

end Silmaril.Proofs.Formats.Hive.Manifest.Heterogeneous.PositionalPrefix
