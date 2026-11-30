module

public import Silmaril.Formats.Binary.Defs

/-! # GGUF stored weight layout

Checks a decoded v3 little-endian directory against a file size. The admitted
encodings are `F32` and `Q4_0`. Tensor payload lengths exclude padding.
-/

@[expose] public section

namespace Silmaril.Formats.GGUF

inductive Encoding where
  | f32 | q4_0
  deriving DecidableEq, Repr

def Encoding.blockElements : Encoding → Nat
  | .f32 => 1
  | .q4_0 => 32

/-- A `Q4_0` block consists of a two-byte scale and sixteen bytes of packed nibbles. -/
def Encoding.blockBytes : Encoding → Nat
  | .f32 => 4
  | .q4_0 => 18

structure TensorInfo where
  name : String
  /-- Extents in GGUF storage order, with the contiguous row width first. -/
  extents : List Nat
  encoding : Encoding
  /-- Byte offset relative to the aligned start of the tensor data section. -/
  dataOffset : Nat
  deriving DecidableEq, Repr

/-- This subset uses one to four positive extents. Blocks stay within a row,
so divisibility is checked on its width before multiplying by the row count. -/
def TensorInfo.byteCount? (tensor : TensorInfo) : Option Nat := do
  let width :: rows := tensor.extents | none
  guard (rows.length ≤ 3 ∧ tensor.extents.all (fun n => decide (0 < n ∧ n < 2^64)))
  let blockElements := tensor.encoding.blockElements
  guard (width % blockElements = 0)
  return width / blockElements * tensor.encoding.blockBytes * rows.prod

/-- Projected GGUF metadata relevant to this layout. Both keys have wire type `uint32`. -/
structure Metadata where
  /-- `general.alignment`; omission selects 32 bytes. -/
  alignment : Option UInt32 := none
  /-- `general.quantization_version`; required when a tensor is quantized. -/
  quantizationVersion : Option UInt32 := none
  deriving DecidableEq, Repr

structure Header where
  version : UInt32 := 3
  littleEndian : Bool := true
  /-- File-relative position immediately after the metadata and tensor directory,
  before padding to the tensor data section. -/
  directoryEnd : Nat
  metadata : Metadata := {}
  tensors : List TensorInfo
  deriving DecidableEq, Repr

/-- Return the named, file-relative payloads in directory order. The alignment is
a positive multiple of eight bytes. Gaps and trailing bytes are outside the
payload spans. This length-only model leaves the contents of padding unchecked. -/
def Header.check (header : Header) (fileBytes : Nat) : Option (List (String × Span)) := do
  guard (header.version = 3 ∧ header.littleEndian ∧ 24 ≤ header.directoryEnd)
  let alignment := (header.metadata.alignment.getD 32).toNat
  guard (0 < alignment ∧ alignment % 8 = 0)
  let dataStart := header.directoryEnd + (alignment - header.directoryEnd % alignment) % alignment
  guard (dataStart ≤ fileBytes ∧ (header.tensors.map TensorInfo.name).Nodup)
  guard (header.metadata.quantizationVersion.isSome || header.tensors.all (·.encoding == .f32))
  let payloads ← header.tensors.mapM fun tensor => do
    guard (0 < tensor.name.utf8ByteSize ∧ tensor.name.utf8ByteSize ≤ 64 ∧
      tensor.dataOffset < 2^64 ∧ tensor.dataOffset % alignment = 0)
    let count ← tensor.byteCount?
    let start := dataStart + tensor.dataOffset
    guard (start + count ≤ fileBytes)
    pure (tensor.name, (⟨start, start + count⟩ : Span))
  let spans := (payloads.map Prod.snd).mergeSort fun a b => decide (a.start ≤ b.start)
  let _ ← spans.foldlM (fun cursor span => do
    guard (cursor ≤ span.start)
    pure span.stop) dataStart
  return payloads

end Silmaril.Formats.GGUF
