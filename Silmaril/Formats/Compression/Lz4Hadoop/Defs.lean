module

public import Silmaril.Formats.Compression.Lz4Raw.Defs

/-! # Legacy Parquet LZ4 (codec 5): Hadoop-framed raw LZ4 blocks

parquet-format `Compression.md` (`04d56f291ff963e98bc37ab8100e2fc133ff583c`)
describes codec 5 only as "loosely based on the LZ4 compression algorithm,
but with an additional undocumented framing scheme" from the Hadoop
compression library. This module fixes one precise profile, taken from the
pinned reference implementations:

- Hadoop `BlockDecompressorStream` (release 3.3.6, SHA-256 `706b229e…70c1`):
  a block is a big-endian 32-bit original size, then one or more chunks, each
  a big-endian 32-bit compressed length followed by that many bytes, read
  until the block's output reaches the original size. An original size of
  zero means end of stream. `rawReadInt` returns a signed Java `int`, and the
  chunk length is documented as "always non-negative". A field with its top
  bit set is negative and is not a Hadoop stream.
- Arrow C++ `Lz4HadoopCodec::TryDecompressHadoop` (`apache-arrow-26.0.1`,
  `cpp/src/arrow/util/compression_lz4.cc`, SHA-256 `29b57497…ae54`), used for
  footer codec 5. It reads a sequence of frames, each a big-endian 32-bit
  decompressed size, a big-endian 32-bit compressed size, and one raw LZ4 block
  decoded on its own to exactly that size. It requires exact consumption of
  the page slice. It reads the fields as `uint32`, but passes the compressed
  size to `LZ4_decompress_safe` through `static_cast<int>`, so a compressed size
  of `2^31` or more fails. When parsing fails it falls back to decoding the
  whole slice as one raw LZ4 block.

**Profile** (`Frames`): zero or more frames, each one single-chunk Hadoop block.
Each frame has:

- a big-endian 4-byte decompressed size `u` with `0 < u < 2^31`;
- a big-endian 4-byte compressed size `c` with `c < 2^31`, so both fields are
  non-negative 32-bit signed integers, the domain of both readers;
- exactly `c` bytes forming one raw LZ4 block. That block satisfies the
  existing spec-backed `Lz4Raw.Wire` grammar and denotes, from empty history
  (`Lz4Raw.Denotes none []`), exactly `u` bytes.

The output is the concatenation in order, and the frames consume the stored
slice exactly.

This is a layout statement: within these bounds both pinned readers parse the
same frames and assign the same bytes. It is not a claim that every such stream
is accepted by every run of those readers. Their operational limits are
resource bounds outside the format:

- Hadoop's `Lz4Decompressor` (SHA-256 `37d7390a…b660`) feeds each chunk through
  direct buffers of `io.compression.codec.lz4.buffersize`, default 256 KiB
  (`CommonConfigurationKeys`, SHA-256 `fc687f8d…e282`), so larger blocks fail
  under that configuration.
- Arrow passes its remaining output-buffer length through `int`.

Cross-reader acceptance is established only for the pinned apache/parquet-testing
fixtures (`scripts/parquet-lz4-hadoop/Check.py`).

Not admitted:
- frames with `u = 0`, which Hadoop treats as end of stream;
- size fields with the top bit set;
- Hadoop blocks with several chunks, which Arrow's reader misparses;
- Arrow's raw-block fallback for older parquet-cpp files;
- the LZ4 frame format.

Codec 5 is not codec 7: LZ4_RAW is a single raw block with no framing. No
resource limit appears here; the reader's output budget is separate. -/

@[expose] public section

namespace Silmaril.Formats.Compression.Lz4Hadoop

/-- An unsigned number stored most significant byte first. -/
def beValue (bytes : List UInt8) : Nat := bytes.foldl (fun acc byte => 256 * acc + byte.toNat) 0

/-- The profile: single-chunk Hadoop blocks of raw LZ4, consuming the input exactly. -/
inductive Frames : List UInt8 → List UInt8 → Prop where
  | nil : Frames [] []
  | cons {size length body rest out more : List UInt8} {block : Lz4Raw.Block}
      (sizeField : size.length = 4) (lengthField : length.length = 4)
      (positive : 0 < beValue size) (sizeSigned : beValue size < 2 ^ 31)
      (lengthSigned : beValue length < 2 ^ 31) (bodyLength : body.length = beValue length)
      (wire : Lz4Raw.Wire body block) (denotes : Lz4Raw.Denotes none [] block out)
      (outLength : out.length = beValue size) :
      Frames rest more → Frames (size ++ length ++ body ++ rest) (out ++ more)

inductive Error where
  | truncatedPrefix
  | emptyBlock
  | signedSize (size length : Nat)
  | outputLimit (remaining declared : Nat)
  | truncatedBlock (declared available : Nat)
  | block (reason : Lz4Raw.Error)
  | fuel
  deriving DecidableEq, Repr

/-- Decode frames under an output budget. Fuel bounds the number of frames. -/
def decodeFrames : Nat → Nat → List UInt8 → Except Error (List UInt8)
  | _, _, [] => .ok []
  | 0, _, _ :: _ => .error .fuel
  | fuel + 1, budget, input@(_ :: _) =>
    if input.length < 8 then .error .truncatedPrefix
    else
      let size := beValue (input.take 4)
      let length := beValue ((input.drop 4).take 4)
      let rest := input.drop 8
      if size = 0 then .error .emptyBlock
      else if 2 ^ 31 ≤ size ∨ 2 ^ 31 ≤ length then .error (.signedSize size length)
      else if budget < size then .error (.outputLimit budget size)
      else if rest.length < length then .error (.truncatedBlock length rest.length)
      else
        match Lz4Raw.decode ⟨length, length, size, size⟩ (rest.take length) with
        | .error reason => .error (.block reason)
        | .ok out =>
          match decodeFrames fuel (budget - size) (rest.drop length) with
          | .error reason => .error reason
          | .ok more => .ok (out ++ more)

/-- Decode a whole codec-5 page payload under an output budget. -/
def decode (budget : Nat) (input : List UInt8) : Except Error (List UInt8) :=
  decodeFrames input.length budget input

end Silmaril.Formats.Compression.Lz4Hadoop
