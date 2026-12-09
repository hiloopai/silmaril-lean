module

public import Silmaril.Formats.Feather.V2.Zstd.Defs
import Silmaril.Proofs.Formats.Feather.V2.Zstd
import Silmaril.Proofs.Formats.Feather.V2.ZstdUnique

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

/-- The BUFFER/ZSTD relation is functional: for fixed `limits` (IPC
observation limits and the Zstd body limits), the input bytes determine the
table. Both witnesses are arbitrary. Each Zstd buffer must be one
dictionary-free Huffman frame bounded by its announced size and `zstdLimits`
(determinate by `CheckedFrame.Huffman.FrameWire.unique`); empty and `-1`
passthrough buffers are covered too. Expanded buffers are determined by their
bytes, which fixes the columns and rows. No reader completeness is claimed. -/
theorem Rel.unique {limits : Limits} {input : KBytes} {table table' : AbstractTable}
    (rel : Rel limits input table) (rel' : Rel limits input table') : table = table' :=
  Proofs.Formats.Feather.V2.ZstdUnique.rel_unique rel rel'

theorem flattenRel_unique {limits : Limits} {input : KBytes} {table table' : FlatTable}
    (rel : flattenRel limits input table) (rel' : flattenRel limits input table') :
    table = table' := by
  obtain ⟨batch, hRel, rfl⟩ := rel
  obtain ⟨batch', hRel', rfl⟩ := rel'
  rw [Rel.unique hRel hRel']

end Silmaril.Formats.Feather.V2.Zstd
