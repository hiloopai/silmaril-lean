module

public import Silmaril.Formats.Feather.V2.Zstd.Defs
public import Silmaril.Formats.Feather.V2.Fixture

@[expose] public section

/-! The PyArrow 26.0.1 `write_feather(..., version=2, compression="zstd")`
fixture `tests/formats/feather-v2/flat-zstd.feather`, its expected table and a
one-byte mutation.

Absolute offsets: the record metadata is at 192 (224 bytes) and the body at
416 (144 bytes). Descriptor 3, the `text` offsets buffer, spans file bytes
504–535. It is a length word of 20, then a Zstd frame whose only block, at
518, is a compressed block (type 2): nine raw literals and one sequence coded
with the predefined tables. -/

namespace Silmaril.Formats.Feather.V2.Zstd.Fixture

open Silmaril Silmaril.Formats.Arrow

def feather : KBytes :=
  let raw := V2.Fixture.flatZstd
  .leaf raw.size (KBytes.leVal raw.data.toList)

def patch (bytes : KBytes) (offset width value : Nat) : KBytes :=
  bytes.slice 0 offset ++ .leaf width value ++
    bytes.slice (offset + width) (bytes.len - (offset + width))

/-- The same ordered table as the uncompressed and LZ4 V2 fixtures. -/
def expected : AbstractTable where
  fields := [⟨"n", true, .int32⟩, ⟨"text", true, .utf8⟩]
  batches := [[
    [some (.int32 1), some (.utf8 "one")],
    [none, some (.utf8 "")],
    [some (.int32 (-7)), none],
    [some (.int32 2147483647), some (.utf8 "é")]]]

/-- The first byte of the sequence bitstream in descriptor 3's compressed block
(file offset 533) set to zero. -/
def corruptSequence : KBytes := patch feather 533 1 0

/-- The first byte of descriptor 3's Zstd frame magic (file offset 512) set to
zero. -/
def corruptMagic : KBytes := patch feather 512 1 0

/-- The checker run on the fixture returns exactly the expected table. -/
def readAsExpected : Except Error AbstractTable → Bool
  | .ok table => decide (table = expected)
  | .error _ => false

/-- The record metadata of the fixture: a 144-byte body and these five
original descriptors. -/
def metadataAsExpected : Except BodyCompression.MetadataError BodyCompression.Metadata → Bool
  | .ok metadata => decide (metadata.bodyLength = 144 ∧ metadata.batch.buffers =
      [⟨0, 18⟩, ⟨24, 33⟩, ⟨64, 18⟩, ⟨88, 32⟩, ⟨120, 22⟩])
  | .error _ => false

/-- A failure attributed to descriptor 3 of record 0 by the batch reader. -/
def rejectsOffsets : Except Error AbstractTable → Bool
  | .error (.record 0 (.batch (.buffer 3 _))) => true
  | _ => false

end Silmaril.Formats.Feather.V2.Zstd.Fixture
