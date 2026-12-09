module

public import Silmaril.Formats.Feather.V2.Zstd.Fixture
import Silmaril.Formats.Feather.V2.Zstd.Thms
import Silmaril.Proofs.Formats.Feather.V2.ZstdFixture
import Silmaril.Proofs.Formats.Feather.V2.ZstdObservation
import Silmaril.Proofs.Formats.Feather.V2.ZstdReadback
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

`feather_read` is the checker run itself: the kernel evaluates
`readFile {} feather`, including the Schema name-byte loop in
`BodyCompression.readBatch` (with `import all Init.Data.Range.Basic` in the
proof module). The two rejection theorems are checker results only. Without a
completeness theorem they do not show that the corrupted files are outside
`Rel`. -/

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

/-- Readback from the declarative completeness theorem
`readFile_complete_of_charge`, without running `readFile` or the frame-work
scanner. The admission premises are discharged as follows:

* kernel-evaluated rope guards on the Schema, record and body bytes;
* arithmetic on the expected field names and on the planned descriptors;
* one explicit `PlansCharge` derivation, with `PlansCharge.unique`.

Component parses, evaluated by the kernel, pin the witness:

* `readIndex`, which fixes the footer and the schema size;
* `readEnvelope` at the record, and `readMetadata`;
* `planBuffers`, the payload bytes of each frame, and `parseHeader` on each
  frame.

The relation witness `feather_rel` is itself assembled from kernel-evaluated
component reader steps (`ZstdObservation`). -/
theorem feather_readback : readFile {} feather = .ok expected :=
  Proofs.Formats.Feather.V2.ZstdReadback.readback

/-- The checker run returns exactly the expected ordered table. -/
theorem feather_read : readAsExpected (readFile {} feather) = true :=
  Proofs.Formats.Feather.V2.ZstdFixture.read

/-- The checker rejects a corrupted sequence bitstream byte in descriptor 3's
compressed block, attributing the failure to descriptor 3 of record 0. -/
theorem corruptSequence_rejected : rejectsOffsets (readFile {} corruptSequence) = true :=
  Proofs.Formats.Feather.V2.ZstdFixture.corruptSequence_rejected

/-- The checker rejects a corrupted frame magic in descriptor 3, at that
descriptor. -/
theorem corruptMagic_rejected : rejectsOffsets (readFile {} corruptMagic) = true :=
  Proofs.Formats.Feather.V2.ZstdFixture.corruptMagic_rejected

/- Compiled tests. -/

/- Every descriptor is a declared-size Zstd frame: none is empty or `-1`. -/
#guard match BodyCompression.readBatch {} (feather.slice 16 168) (feather.slice 192 224)
    (feather.slice 416 144) with
  | .ok observed => observed.buffers.all fun buffer => match buffer.plan.encoding with
    | .zstd _ => true
    | _ => false
  | .error _ => false

end Silmaril.Formats.Feather.V2.Zstd.Examples
