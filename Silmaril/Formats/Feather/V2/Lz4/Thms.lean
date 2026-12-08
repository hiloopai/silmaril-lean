module

public import Silmaril.Formats.Feather.V2.Lz4.Defs
import Silmaril.Proofs.Formats.Feather.V2.Lz4

public section

namespace Silmaril.Formats.Feather.V2.Lz4

open Silmaril

/-- A successful check yields the BUFFER/LZ4_FRAME whole-file witness. -/
theorem readFile_sound {limits : Limits} {input : KBytes} {table : AbstractTable}
    (read : readFile limits input = .ok table) : Rel limits input table :=
  Proofs.Formats.Feather.V2.Lz4.readFile_sound read

theorem flattenRel_of_readFile {limits : Limits} {input : KBytes} {table : AbstractTable}
    (read : readFile limits input = .ok table) : flattenRel limits input table.flatten :=
  ⟨table, readFile_sound read, rfl⟩

end Silmaril.Formats.Feather.V2.Lz4
