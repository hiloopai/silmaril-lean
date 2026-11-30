module

import Silmaril.Formats.GGUF.Defs
meta import Silmaril.Formats.GGUF.Defs

namespace Silmaril.Formats.GGUF

private def quantized : TensorInfo := ⟨"weights", [32, 2], .q4_0, 0⟩
private def dense : TensorInfo := ⟨"bias", [2], .f32, 64⟩

private def header : Header :=
  { directoryEnd := 171
    metadata := { quantizationVersion := some 2 }
    tensors := [dense, quantized] }

#guard quantized.byteCount? = some 36
#guard ({ quantized with extents := [64, 2, 3] }).byteCount? = some 216

-- Default alignment rounds the directory end to 192. The 36-byte Q4_0 span
-- ends at 228 and the next payload starts at 256.
#guard header.check 264 = some [("bias", ⟨256, 264⟩), ("weights", ⟨192, 228⟩)]

#guard ({ header with
    directoryEnd := 168
    metadata := { header.metadata with alignment := some 24 }
    tensors := [{ dense with dataOffset := 48 }, quantized] }).check 224 =
    some [("bias", ⟨216, 224⟩), ("weights", ⟨168, 204⟩)]

#guard ({ header with tensors := [{ dense with dataOffset := 48 }, quantized] }).check 264 =
    none

#guard ({ header with metadata := { header.metadata with alignment := some 0 } }).check 264 =
    none

#guard ({ header with metadata := { header.metadata with alignment := some 12 } }).check 264 =
    none

#guard ({ header with tensors := [] }).check 191 = none -- truncated header padding
#guard header.check 263 = none -- truncated payload

#guard ({ header with tensors := [{ dense with dataOffset := 32 }, quantized] }).check 264 =
    none -- overlap despite aligned offsets

#guard ({ header with tensors := [{ dense with name := quantized.name }, quantized] }).check 264 =
    none

-- The total element count is divisible by 32, but the width of each row is 16.
#guard ({ header with tensors := [dense, { quantized with extents := [16, 2] }] }).check 264 =
    none

#guard ({ quantized with extents := [] }).byteCount? = none
#guard ({ quantized with extents := [32, 0] }).byteCount? = none
#guard ({ quantized with extents := [32, 1, 1, 1, 1] }).byteCount? = none

#guard ({ header with metadata := {} }).check 264 = none
#guard ({ header with metadata := {}, tensors := [dense] }).check 264 =
    some [("bias", ⟨256, 264⟩)]

#guard ({ header with version := 2 }).check 264 = none
#guard ({ header with littleEndian := false }).check 264 = none

end Silmaril.Formats.GGUF
