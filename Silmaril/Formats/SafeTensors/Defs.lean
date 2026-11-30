module

public import Silmaril.Formats.Binary.Defs

/-! # SafeTensors stored weight layout

Checks a decoded header against a file size using exact natural-number
arithmetic. The subset consists of little-endian, row-major, whole-byte
elements with the dtypes below. The checker consumes only header facts.
-/

@[expose] public section

namespace Silmaril.Formats.SafeTensors

/-- The admitted wire dtypes are `U8`, `F16`, `BF16`, `F32`, and `I64`. -/
inductive DType where
  | u8 | f16 | bf16 | f32 | i64
  deriving DecidableEq, Repr

def DType.byteWidth : DType → Nat
  | .u8 => 1
  | .f16 | .bf16 => 2
  | .f32 => 4
  | .i64 => 8

structure TensorInfo where
  name : String
  shape : List Nat
  dtype : DType
  /-- Half-open offsets relative to the first byte after the JSON header. -/
  dataOffsets : Span
  deriving DecidableEq, Repr

/-- The empty shape denotes one scalar. Any zero extent gives an empty payload. -/
def TensorInfo.byteCount (tensor : TensorInfo) : Nat :=
  tensor.dtype.byteWidth * tensor.shape.prod

structure Header where
  /-- JSON header bytes, including any header padding and excluding the eight-byte prefix. -/
  jsonBytes : Nat
  tensors : List TensorInfo
  /-- Entries of the reserved `__metadata__` string-to-string map. -/
  metadata : List (String × String) := []
  deriving DecidableEq, Repr

def Header.dataStart (header : Header) : Nat := 8 + header.jsonBytes

/-- Return the named, file-relative payloads in input order. The data buffer is the
entire file suffix after the header. In offset order, each span must begin where
the preceding span ended. Empty spans can share a boundary, including either end
of the buffer, and must lie outside the interior of every nonempty span. -/
def Header.check (header : Header) (fileBytes : Nat) : Option (List (String × Span)) := do
  let dataStart := header.dataStart
  guard (2 ≤ header.jsonBytes ∧ header.jsonBytes < 2^64 ∧ dataStart ≤ fileBytes)
  guard ((header.metadata.map Prod.fst).Nodup ∧ (header.tensors.map TensorInfo.name).Nodup)
  let dataBytes := fileBytes - dataStart
  let spans ← header.tensors.mapM fun tensor => do
    let span := tensor.dataOffsets
    guard (tensor.name ≠ "__metadata__" ∧ span.stop = span.start + tensor.byteCount ∧
      span.stop ≤ dataBytes)
    pure span
  let sorted := spans.mergeSort fun a b =>
    decide (a.start < b.start ∨ a.start = b.start ∧ a.stop ≤ b.stop)
  let stop ← sorted.foldlM (fun cursor span => do
    guard (span.start = cursor)
    pure span.stop) 0
  guard (stop = dataBytes)
  return header.tensors.map fun tensor =>
    (tensor.name, ⟨dataStart + tensor.dataOffsets.start, dataStart + tensor.dataOffsets.stop⟩)

end Silmaril.Formats.SafeTensors
