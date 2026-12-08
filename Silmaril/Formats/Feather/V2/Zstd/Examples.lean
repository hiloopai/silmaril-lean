module

public import Silmaril.Formats.Feather.V2.Zstd.Fixture
import Silmaril.Formats.Feather.V2.Zstd.Thms
import Silmaril.Proofs.Formats.Feather.V2.ZstdFixture
public meta import Silmaril.Formats.Feather.V2.Zstd.Fixture

public section

/-! The PyArrow Zstd fixture under the BUFFER/ZSTD point.

Kernel theorems come first. The `#guard` lines are compiled tests, not
proofs. The whole-file observation is a test here: the kernel does not
evaluate `readFile` on this fixture. Two things block it. The Schema
name-byte check behind `BodyCompression.readBatch` loops with
`Std.Range.forIn'`, which is defined by well-founded recursion. Kernel
evaluation of the compressed Zstd block decoder also failed, and I have not
narrowed that failure to one definition. `readFile_sound` is the theorem that
turns a successful check into `Rel`. -/

namespace Silmaril.Formats.Feather.V2.Zstd.Examples

open Silmaril Silmaril.Formats.Arrow Silmaril.Formats.Feather.V2.Zstd.Fixture

/-- The record metadata names ZSTD/BUFFER and has these descriptors. -/
theorem metadata_read :
    metadataAsExpected (BodyCompression.readMetadata {} expected.fields (feather.slice 192 224)) =
      true :=
  Proofs.Formats.Feather.V2.ZstdFixture.metadata_read

/-- Descriptor 3 holds a 20-byte buffer. Its frame (magic at 512, single
segment, one-byte content size 20) has one block, at 518, which is last and
compressed (type 2) with 15 payload bytes. -/
theorem offsets_block_compressed :
    feather.read 504 8 = 20 ∧ feather.read 512 4 = 0xfd2fb528 ∧
      feather.read 516 2 = 0x1420 ∧ feather.read 518 3 % 2 = 1 ∧
      feather.read 518 3 / 2 % 4 = 2 ∧ feather.read 518 3 / 8 = 15 := by
  decide +kernel

/- Compiled tests. -/

/- The checker reads the expected ordered table: schema, nulls, signed values
   and UTF-8 strings. With `readFile_sound` this places the fixture in
   `Rel {} feather expected`, but only as evaluated by the compiler. -/
#guard (readFile {} feather).toOption == some expected

/- Every descriptor is a declared-size Zstd frame: none is empty or `-1`. -/
#guard match BodyCompression.readBatch {} (feather.slice 16 168) (feather.slice 192 224)
    (feather.slice 416 144) with
  | .ok observed => observed.buffers.all fun buffer => match buffer.plan.encoding with
    | .zstd _ => true
    | _ => false
  | .error _ => false

/- A corrupted sequence bitstream byte in descriptor 3's compressed block is
   rejected by the checker at that descriptor. This is a checker result, not a
   statement that the file is outside `Rel`. -/
#guard rejectsOffsets (readFile {} corruptSequence)

/- A corrupted frame magic in descriptor 3 is rejected at that descriptor too. -/
#guard rejectsOffsets (readFile {} (patch feather 512 1 0))

end Silmaril.Formats.Feather.V2.Zstd.Examples
