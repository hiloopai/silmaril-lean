module

import Silmaril.Formats.SafeTensors.Defs
meta import Silmaril.Formats.SafeTensors.Defs

namespace Silmaril.Formats.SafeTensors

private def scalar : TensorInfo := ⟨"scalar", [], .f32, ⟨0, 4⟩⟩
private def matrix : TensorInfo := ⟨"matrix", [2, 3], .bf16, ⟨4, 16⟩⟩
private def emptyTensor : TensorInfo := ⟨"empty", [3, 0, 7], .i64, ⟨4, 4⟩⟩

private def header : Header :=
  { jsonBytes := 384
    tensors := [matrix, emptyTensor, scalar, { emptyTensor with name := "empty2" },
      { emptyTensor with name := "last", dataOffsets := ⟨16, 16⟩ }]
    metadata := [("source", "synthetic")] }

-- The checker verifies coverage in offset order and returns spans in input order.
#guard header.check 408 =
    some [("matrix", ⟨396, 408⟩), ("empty", ⟨396, 396⟩), ("scalar", ⟨392, 396⟩),
      ("empty2", ⟨396, 396⟩), ("last", ⟨408, 408⟩)]

#guard ({ jsonBytes := 2, tensors := [] } : Header).check 10 = some []
#guard ({ jsonBytes := 2, tensors := [] } : Header).check 9 = none
#guard header.check 407 = none -- truncated data
#guard header.check 409 = none -- unindexed suffix

-- Correct per-tensor length, with an initial hole.
#guard ({ header with tensors := [matrix] }).check 408 = none

-- Each span is contained and has the correct length, but two spans overlap.
#guard ({ header with tensors := [scalar, matrix,
    { scalar with name := "other", dataOffsets := ⟨2, 6⟩ }] }).check 408 = none

#guard ({ header with tensors := [scalar, matrix,
    { emptyTensor with dataOffsets := ⟨2, 2⟩ }] }).check 408 = none

#guard ({ header with tensors := [scalar,
    { emptyTensor with dataOffsets := ⟨5, 5⟩ }] }).check 396 = none

#guard ({ header with tensors := [{ scalar with dataOffsets := ⟨0, 3⟩ }] }).check 395 =
    none

#guard ({ header with tensors := [{ emptyTensor with dataOffsets := ⟨4, 0⟩ }] }).check 396 =
    none

#guard ({ header with tensors := [scalar, { matrix with name := scalar.name }] }).check 408 =
    none

#guard ({ header with tensors := [{ scalar with name := "__metadata__" }] }).check 396 =
    none

#guard ({ header with metadata := [("source", "a"), ("source", "b")] }).check 408 =
    none

-- Multiplication is exact above the range of a machine word.
#guard ({ scalar with dtype := .i64, shape := [2^63] }).byteCount = 2^66

end Silmaril.Formats.SafeTensors
