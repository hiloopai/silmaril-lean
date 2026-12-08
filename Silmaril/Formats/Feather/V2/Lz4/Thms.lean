module

public import Silmaril.Formats.Feather.V2.Lz4.Defs
import Silmaril.Proofs.Formats.Feather.V2.Lz4
import Silmaril.Proofs.Formats.Feather.V2.Lz4Unique
import Silmaril.Proofs.Formats.Feather.V2.Lz4Complete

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

/-- The BUFFER/LZ4_FRAME relation is functional: for fixed `limits` (IPC
observation limits and the per-body LZ4 limits), the input bytes determine
the table. Both witnesses are arbitrary. Each compressed buffer is bound by
its descriptor's announced decompressed size and the frame bounds; the `-1`
passthrough and empty buffers are covered too. Bodies and expanded buffers are
determined up to their bytes, which is enough to fix the columns and rows. -/
theorem Rel.unique {limits : Limits} {input : KBytes} {table table' : AbstractTable}
    (rel : Rel limits input table) (rel' : Rel limits input table') : table = table' :=
  Proofs.Formats.Feather.V2.Lz4Unique.rel_unique rel rel'

theorem flattenRel_unique {limits : Limits} {input : KBytes} {table table' : FlatTable}
    (rel : flattenRel limits input table) (rel' : flattenRel limits input table') :
    table = table' := by
  obtain ⟨batch, hRel, rfl⟩ := rel
  obtain ⟨batch', hRel', rfl⟩ := rel'
  rw [Rel.unique hRel hRel']

/-- Completeness of the BUFFER/LZ4_FRAME reader: every witness of the
relation is read successfully, with the same table. The one extra hypothesis
is about representation, not bytes: each indexed record-body slice of
`input` must pass the reader's rope guard
`BodyCompression.Internal.compactSource 32`. The relation does not mention
it. -/
theorem readFile_complete {limits : Limits} {input : KBytes} {table : AbstractTable}
    (wire : WholeWire limits input table)
    (compact : ∀ block ∈ wire.footer.blocks, Arrow.BodyCompression.Internal.compactSource 32
      (input.slice (block.offset + block.metadataLength) block.bodyLength) = true) :
    readFile limits input = .ok table :=
  Proofs.Formats.Feather.V2.Lz4Complete.readFile_complete wire compact

end Silmaril.Formats.Feather.V2.Lz4
