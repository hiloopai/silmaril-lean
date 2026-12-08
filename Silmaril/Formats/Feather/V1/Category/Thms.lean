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

end Silmaril.Formats.Feather.V1.Category
