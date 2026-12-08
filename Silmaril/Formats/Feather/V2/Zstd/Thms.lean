module

public import Silmaril.Formats.Feather.V2.Zstd.Defs
import Silmaril.Proofs.Formats.Feather.V2.Zstd

public section

namespace Silmaril.Formats.Feather.V2.Zstd

open Silmaril

/-- A successful check yields the BUFFER/ZSTD whole-file witness. -/
theorem readFile_sound {limits : Limits} {input : KBytes} {table : AbstractTable}
    (read : readFile limits input = .ok table) : Rel limits input table :=
  Proofs.Formats.Feather.V2.Zstd.readFile_sound read

theorem flattenRel_of_readFile {limits : Limits} {input : KBytes} {table : AbstractTable}
    (read : readFile limits input = .ok table) : flattenRel limits input table.flatten :=
  ⟨table, readFile_sound read, rfl⟩

end Silmaril.Formats.Feather.V2.Zstd
