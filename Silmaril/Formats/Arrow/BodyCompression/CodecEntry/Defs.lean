module

public import Silmaril.Formats.Arrow.BodyCompression.Lz4Frame.Defs

/-! # Named codec entries at the Arrow IPC BUFFER boundary

A first codec-collection seam for BUFFER body compression. Arrow fixes the
part of each buffer that is independent of the codec:

* the signed 64-bit length word: `0`-length descriptors are empty, a `-1`
  word is the uncompressed passthrough, and a non-negative word announces the
  decompressed size (`LengthPrefix.Wire`);
* the payload slice after that word;
* the logical length of the expanded bytes.

A codec entry supplies only the rest: the IPC `CompressionType` it answers to,
a declarative relation for one compressed payload of announced size, and a
checked decoder. `CodecEntry.Sound` states that the decoder only produces
outputs of the relation; it is a separate obligation, proved per entry.

A collection is a list of entries, looked up by codec id. An id with no entry
is unsupported. The existing LZ4_FRAME (id 0) and ZSTD (id 1) buffer
relations and expanders are instances (`CodecEntry.Thms`). Body-level
descriptor lists and the RecordBatch codec field are lifted in
`CodecEntry.Body`. The Feather V2 whole-file relations are not yet
parameterized by a collection. -/

@[expose] public section

namespace Silmaril.Formats.Arrow.BodyCompression

structure CodecEntry where
  name : String
  codec : Nat
  /-- One compressed payload, its announced decompressed size, the output. -/
  Wire : List UInt8 → Nat → List UInt8 → Prop
  decode : List UInt8 → Nat → Except String (List UInt8)

/-- The decoder only returns outputs of the relation. -/
def CodecEntry.Sound (entry : CodecEntry) : Prop :=
  ∀ input declared output, entry.decode input declared = .ok output →
    entry.Wire input declared output

abbrev CodecCollection := List CodecEntry

def CodecCollection.lookup (collection : CodecCollection) (codec : Nat) : Option CodecEntry :=
  collection.find? (·.codec == codec)

/-- The logical length a length word announces. -/
def LengthPrefix.expandedLength (wire : Buffer) : LengthPrefix → Nat
  | .empty => 0
  | .literal => wire.length - 8
  | .compressed size => size

/-- One buffer under one entry. The length word, the passthrough and the
payload slice are Arrow's; only a compressed payload is delegated. -/
def EntryBufferWire (entry : CodecEntry) (body : KBytes) (wire : Buffer) (mode : LengthPrefix)
    (bytes : KBytes) : Prop :=
  let input := (body.toList.drop (wire.offset + 8)).take (wire.length - 8)
  mode.Wire body wire ∧ bytes.wf = true ∧ bytes.len = mode.expandedLength wire ∧
  match mode with
  | .empty => bytes.toList = []
  | .literal => bytes.toList = input
  | .compressed size => entry.Wire input size bytes.toList

/-- The checked expansion of one buffer under one entry. -/
def expandWith (entry : CodecEntry) (body : KBytes) (wire : Buffer) :
    LengthPrefix → Except String KBytes
  | .empty => .ok KBytes.empty
  | .literal => .ok (payload body wire)
  | .compressed size => do
    let out ← entry.decode (payload body wire).toList size
    if out.length = size then .ok (Internal.pack out) else .error "announced size mismatch"

/-! ## The two existing codecs as entries -/

/-- BUFFER/LZ4_FRAME (`CompressionType` 0) under the per-buffer frame bounds
of `Lz4Frame.frameBounds`. -/
def lz4Entry (limits : Lz4Frame.Limits) : CodecEntry where
  name := "LZ4_FRAME"
  codec := 0
  Wire input size output := Compression.Lz4Frame.Wire
    ⟨input.length, limits.bufferBytes, size, limits.bufferBytes⟩ input output
  decode input size := (Compression.Lz4Frame.decode
    ⟨input.length, limits.bufferBytes, size, limits.bufferBytes⟩ input).mapError fun _ => "lz4"

/-- BUFFER/ZSTD (`CompressionType` 1): one dictionary-free Huffman frame
under `zstdLimits`, within the window limit. -/
def zstdEntry (limits : Limits) : CodecEntry where
  name := "ZSTD"
  codec := 1
  Wire input size output := ∃ header,
    Compression.Zstd.CheckedFrame.Huffman.FrameWire (zstdLimits limits input.length size) input
      output header ∧ header.windowSize ≤ limits.zstdWindow
  decode input size := (Compression.Zstd.CheckedFrame.Huffman.decode
    (zstdLimits limits input.length size) input).mapError fun _ => "zstd"

/-- The collection of the two existing codecs. -/
def standardCodecs (lz4 : Lz4Frame.Limits) (zstd : Limits) : CodecCollection :=
  [lz4Entry lz4, zstdEntry zstd]

end Silmaril.Formats.Arrow.BodyCompression
