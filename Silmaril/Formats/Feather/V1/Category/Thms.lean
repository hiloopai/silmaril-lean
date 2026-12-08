module

public import Silmaril.Formats.Feather.V1.Category.Defs
import Silmaril.Proofs.Formats.Feather.V1.Category

public section

namespace Silmaril.Formats.Feather.V1.Category

open Silmaril

/-- The metadata reader is sound for the declarative CATEGORY metadata
relation, including the per-column union tag, levels and `ordered`. -/
theorem readMetadata_sound {input : KBytes} {framing : LegacyFraming input} {table : Table}
    {kinds : List Kind} (read : readMetadata framing = .ok (table, kinds)) :
    MetadataAt framing table kinds :=
  Proofs.Formats.Feather.V1.Category.readMetadata_sound read

/-- A successful check yields the whole-file relation for its kinds and table. -/
theorem readFile_sound {input : KBytes} {framing : LegacyFraming input} {table : Table}
    {kinds : List Kind} {observation : V2.FlatTable}
    (read : readFile framing = .ok (table, kinds, observation)) :
    ∃ columns, Wire framing table kinds columns observation :=
  Proofs.Formats.Feather.V1.Category.readFile_sound read

/-- A `plain` column has no union value. -/
theorem plain_no_value {bytes : KBytes} {table : FBTable}
    (wire : UnionWire bytes table .plain) {position : Nat} :
    ¬ FlatBuffers.RefField bytes table 3 (some position) :=
  Proofs.Formats.Feather.V1.Category.plain_no_value wire

/-- A `NONE` tag (elided or stored 0) with a present union value has no kind. -/
theorem none_tag_with_value {bytes : KBytes} {table : FBTable}
    (tag : FlatBuffers.ScalarField bytes table 2 1 0) {position : Nat}
    (value : FlatBuffers.RefField bytes table 3 (some position)) (kind : Kind) :
    ¬ UnionWire bytes table kind :=
  Proofs.Formats.Feather.V1.Category.none_tag_with_value tag value kind

/-- A `CategoryMetadata` tag without a union value has no kind. -/
theorem category_tag_without_value {bytes : KBytes} {table : FBTable}
    (tag : FlatBuffers.ScalarField bytes table 2 1 1)
    (missing : FlatBuffers.RefField bytes table 3 none) (kind : Kind) :
    ¬ UnionWire bytes table kind :=
  Proofs.Formats.Feather.V1.Category.category_tag_without_value tag missing kind

end Silmaril.Formats.Feather.V1.Category
