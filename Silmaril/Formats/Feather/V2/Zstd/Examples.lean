module

public import Silmaril.Formats.Feather.V2.Zstd.Fixture
import Silmaril.Formats.Feather.V2.Zstd.Thms
import Silmaril.Proofs.Formats.Feather.V2.ZstdFixture
import Silmaril.Proofs.Formats.Feather.V2.ZstdObservation
public meta import Silmaril.Formats.Feather.V2.Zstd.Fixture

public section

/-! The PyArrow Zstd fixture under the BUFFER/ZSTD point.

Kernel theorems come first. The `#guard` lines are compiled tests, not
proofs.

`feather_rel` places the exact bytes in `Rel {} feather expected` through an
explicit `WholeWire`. Each part of that witness is a kernel-evaluated reader
step together with its soundness theorem: the index and footer, the Schema and
record metadata, the expansion of every descriptor (including the compressed
block of descriptor 3), and the typed columns.

The checker's own run, `readFile {} feather`, remains a test. The Schema
name-byte preflight inside `BodyCompression.readBatch` loops with
`Std.Range.forIn'`, which is defined by well-founded recursion, and the kernel
does not evaluate that loop. `BatchWire` does not contain that preflight, so
the witness does not need it. -/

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

/-- The pinned Zstd fixture is in the BUFFER/ZSTD whole-file relation with the
exact expected ordered fields, batch and cells. -/
theorem feather_rel : Rel {} feather expected :=
  Proofs.Formats.Feather.V2.ZstdObservation.rel

theorem feather_flat : flattenRel {} feather expected.flatten :=
  ⟨expected, feather_rel, rfl⟩

/- Compiled tests. -/

/- The checker reads the expected ordered table: schema, nulls, signed values
   and UTF-8 strings. `feather_rel` above is the kernel theorem; this line
   tests the checker run itself. -/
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
