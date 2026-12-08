module

public import Silmaril.Formats.Feather.V2.Zstd.Fixture
-- Kernel evaluation of the record metadata reader needs the bodies of the
-- private FlatBuffers readers.
import all Silmaril.Formats.Arrow.Metadata.Defs

public section

namespace Silmaril.Proofs.Formats.Feather.V2.ZstdFixture

open Silmaril Silmaril.Formats.Arrow Silmaril.Formats.Feather.V2.Zstd.Fixture

/-- The record metadata names ZSTD/BUFFER and declares these five original
descriptors and a 144-byte body. -/
theorem metadata_read :
    metadataAsExpected (BodyCompression.readMetadata {} expected.fields (feather.slice 192 224)) =
      true := by
  decide +kernel

end Silmaril.Proofs.Formats.Feather.V2.ZstdFixture
