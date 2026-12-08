module

public import Silmaril.Formats.Feather.V2.Zstd.Fixture
-- Kernel evaluation needs the bodies of the private FlatBuffers readers, of
-- `Array.appendList`, of the Repeat-mode sequence table resolver, and of
-- `Std.Range.forIn'` (the Schema name-byte loop in `BodyCompression.readBatch`).
import all Silmaril.Formats.Arrow.Metadata.Defs
import all Init.Data.Array.Basic
import all Silmaril.Formats.Compression.Zstd.SequenceTables.Repeat.Defs
import all Init.Data.Range.Basic

public section

namespace Silmaril.Proofs.Formats.Feather.V2.ZstdFixture

open Silmaril Silmaril.Formats.Arrow Silmaril.Formats.Feather.V2.Zstd
open Silmaril.Formats.Feather.V2.Zstd.Fixture

/-- The record metadata names ZSTD/BUFFER and declares these five original
descriptors and a 144-byte body. -/
theorem metadata_read :
    metadataAsExpected (BodyCompression.readMetadata {} expected.fields (feather.slice 192 224)) =
      true := by
  decide +kernel

theorem read : readAsExpected (readFile {} feather) = true := by
  decide +kernel

theorem corruptSequence_rejected : rejectsOffsets (readFile {} corruptSequence) = true := by
  decide +kernel

theorem corruptMagic_rejected : rejectsOffsets (readFile {} corruptMagic) = true := by
  decide +kernel

end Silmaril.Proofs.Formats.Feather.V2.ZstdFixture
