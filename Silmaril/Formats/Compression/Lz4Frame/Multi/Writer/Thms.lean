module

public import Silmaril.Formats.Compression.Lz4Frame.Multi.Writer.Defs
import Silmaril.Proofs.Formats.Compression.Lz4Frame.Multi.Writer.Roundtrip

public section

namespace Silmaril.Formats.Compression.Lz4Frame.Multi.Writer

/-- A refused preflight exits before any partition, checksum, assembly or readback. -/
theorem preflight_refusal {limits : Limits} {input : ByteArray} {cause : Error}
    (refused : preflight limits input.size = .error cause) : emit limits input = .error cause :=
  Proofs.Formats.Compression.Lz4Frame.Multi.Writer.preflight_refusal refused

/-- The actual emitted bytes decode with the same caps and exact count. -/
theorem emit_readback {limits : Limits} {input : ByteArray} {wire : List UInt8}
    (written : emit limits input = .ok wire) : Readback limits input wire :=
  Proofs.Formats.Compression.Lz4Frame.Multi.Writer.emit_readback written

/-- The public reader consumes the exact frame and recovers the original input in order. -/
theorem emit_wire {limits : Limits} {input : ByteArray} {wire : List UInt8}
    (written : emit limits input = .ok wire) :
    ∃ bounds, preflight limits input.size = .ok bounds ∧
      Multi.CountedWire bounds wire (blockCount input.size) input.data.toList :=
  Proofs.Formats.Compression.Lz4Frame.Multi.Writer.emit_wire written

/-- Exact stored blocks and envelope of the original frame, including the
adjoining size words, payloads and checksum extents. -/
theorem emit_layout {limits : Limits} {input : ByteArray} {wire : List UInt8}
    (written : emit limits input = .ok wire) :
    ∃ frame : Multi.Frame, wire = frame.bytes ∧
      frame.header = Internal.header input.size ∧ frame.trailer = checksum input.data.toList ∧
      StoredBlocks frame.blocks input.data.toList ∧ frame.blocks.length = blockCount input.size ∧
      (frame.blocks.map Block.payload).flatten = input.data.toList ∧
      (frame.blocks.flatMap Block.bytes).length = input.size + 8 * blockCount input.size ∧
      wire.length = frameSize input.size :=
  Proofs.Formats.Compression.Lz4Frame.Multi.Writer.emit_layout written

/-- The block at an ordinal occupies its original interval relative to the end
of the header, and carries exactly the corresponding source slice. -/
theorem StoredBlocks.block_at {blocks : List Block} {input : List UInt8}
    (shape : StoredBlocks blocks input) {index : Nat} {block : Block}
    (selected : blocks[index]? = some block) :
    block.payload = (input.drop (index * blockSize)).take blockSize ∧
    block.bytes.length = block.payload.length + 8 ∧
    ((blocks.flatMap Block.bytes).drop (index * (blockSize + 8))).take block.bytes.length =
      block.bytes :=
  Proofs.Formats.Compression.Lz4Frame.Multi.Writer.storedBlock_at shape selected

end Silmaril.Formats.Compression.Lz4Frame.Multi.Writer
