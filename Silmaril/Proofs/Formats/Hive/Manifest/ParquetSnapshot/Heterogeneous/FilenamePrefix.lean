module

public import Silmaril.Formats.Hive.Manifest.ParquetSnapshot.Heterogeneous.FilenamePrefix.Defs
import Silmaril.Formats.Hive.Manifest.ParquetSnapshot.Heterogeneous.Thms
import Silmaril.Formats.Hive.PartitionPath.Filename.Prefix.Thms
import Silmaril.Formats.Hive.PartitionPath.Positional.Prefix.Thms

public section

namespace Silmaril.Proofs.Formats.Hive.Manifest.Heterogeneous.FilenamePrefix

open Silmaril.Formats Hive Manifest Silmaril.Relational
open Silmaril.Formats.Hive.Manifest.Heterogeneous (Schema)
open Parquet.FlatProjection.Events (Cell)
open PartitionPath.Positional (Encoding decodeSegment)

variable {schema : Schema} {maxFilenameBytes : Nat} {encoding : Encoding} {options : PartitionPath.Options}

theorem prepareFile_cells {path : String} {file : File schema.partitions Cell}
    (accepted : Heterogeneous.FilenamePrefix.prepareFile schema maxFilenameBytes encoding options path = .ok file) :
    file.path.declared = path ∧ ∃ directory leaf raw values,
      splitFile path = .ok (directory, leaf) ∧
      PartitionPath.Filename.prefixTokens leaf = .ok raw ∧
      raw.mapM (decodeSegment encoding) = .ok values ∧
      TypedPartitions.decode schema.partitions Heterogeneous.convertCell
        ((schema.partitions.keys.take raw.length).zip (values.map some)) = .ok file.cells := by
  let parse := PartitionPath.Filename.Prefix.parse maxFilenameBytes schema.partitions.keys encoding
  have bound : Heterogeneous.prepareFileWithFileParser schema.partitions parse
      options path = .ok file := accepted
  obtain ⟨literal, directory, leaf, entries, lexical, parsed, cells⟩ :=
    Heterogeneous.prepareFileWithFileParser_binding (schema := schema) bound
  obtain ⟨_, raw, tokens, assigned⟩ :=
    (PartitionPath.Filename.Prefix.parse_ok_iff _ _ _ _ _ _ _).mp parsed
  obtain ⟨_, _, values, decoded, shape, _⟩ :=
    (PartitionPath.Positional.Prefix.parseSegments_ok_iff _ _ _ _ _).mp assigned
  exact ⟨literal, directory, leaf, raw, values, lexical, tokens, decoded, shape ▸ cells⟩

end Silmaril.Proofs.Formats.Hive.Manifest.Heterogeneous.FilenamePrefix
