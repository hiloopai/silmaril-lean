module

public import Silmaril.Formats.Feather.V2.Lz4.Fixture
import Silmaril.Formats.Feather.V2.Lz4.Thms
import Silmaril.Proofs.Formats.Feather.V2.Lz4Fixture
public meta import Silmaril.Formats.Feather.V2.Lz4.Fixture

public section

/-! The PyArrow LZ4 fixture under the BUFFER/LZ4_FRAME point.

Theorems (kernel-checked) are stated first; `#guard` lines below are compiled
tests and are not proofs. -/

namespace Silmaril.Formats.Feather.V2.Lz4.Examples

open Silmaril Silmaril.Formats.Arrow Silmaril.Formats.Feather.V2.Lz4.Fixture

/-- The checker reads the fixture as exactly the expected ordered table: schema,
nulls, signed values and UTF-8 strings. The kernel evaluates it. -/
theorem feather_read : readFile {} feather = .ok expected :=
  Proofs.Formats.Feather.V2.Lz4Fixture.feather_read

/-- The fixture is in the BUFFER/LZ4_FRAME whole-file relation with that
table. -/
theorem feather_rel : Rel {} feather expected :=
  readFile_sound feather_read

theorem feather_flat : flattenRel {} feather expected.flatten :=
  ⟨expected, feather_rel, rfl⟩

/-- The checker rejects the corrupted frame magic at descriptor 4 of record 0,
in the codec layer. This is a theorem about the checker. Without a
completeness theorem it does not by itself exclude the file from `Rel`. -/
theorem corruptMagic_rejected : codecRejectsTextData (readFile {} corruptMagic) = true :=
  Proofs.Formats.Feather.V2.Lz4Fixture.corruptMagic_rejected

/- Compiled tests. -/

/- The record metadata names LZ4_FRAME and declares five descriptors and a
   160-byte body. Every buffer's length word is a declared size, so each one
   is an LZ4 frame; none is the -1 passthrough or empty. -/
#guard match BodyCompression.readLz4Metadata {} expected.fields (feather.slice 192 216) with
  | .ok metadata => metadata.batch.buffers.length = 5 ∧ metadata.bodyLength = 160
  | .error _ => false
#guard match BodyCompression.Lz4Frame.readBody {} 160 (feather.slice 408 160)
    [⟨0, 24⟩, ⟨24, 37⟩, ⟨64, 24⟩, ⟨88, 37⟩, ⟨128, 28⟩] with
  | .ok buffers => buffers.all fun buffer => match buffer.plan.lengthPrefix with
    | .compressed _ => true
    | _ => false
  | .error _ => false

/- A corrupted token inside the compressed block of the `n` values buffer
   (file offset 451) is rejected on record 0. -/
#guard match readFile {} (patch feather 451 1 0xff) with
  | .error (.record 0 _) => true
  | _ => false

end Silmaril.Formats.Feather.V2.Lz4.Examples
