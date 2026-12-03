module

public import Silmaril.Formats.Compression.Lz4Frame.Multi.Writer.Compress.Defs
import Silmaril.Proofs.Formats.Compression.Lz4Frame.Multi.Writer.Compress.Readback

public section

namespace Silmaril.Formats.Compression.Lz4Frame.Multi.Writer.Compress

/-- The selected payload is measured exactly, and its size is bounded by the source cut. -/
theorem choose_size (source : List UInt8) :
    (Internal.choose source).block.payload.length = (Internal.choose source).encodedSize ∧
    (Internal.choose source).encodedSize ≤ source.length :=
  Proofs.Formats.Compression.Lz4Frame.Multi.Writer.Compress.choose_size source

/-- The preflight extent accounts for every original word, payload and checksum. -/
theorem assemble_size (size : Nat) (chunks : List Internal.Chunk) (source : List UInt8) :
    (Internal.assemble size chunks source).bytes.length = Internal.frameSize chunks :=
  Proofs.Formats.Compression.Lz4Frame.Multi.Writer.Compress.assemble_size size chunks source

/-- The same public reader and limits consume the exact emitted frame. -/
theorem emit_readback {limits : Limits} {input : ByteArray} {wire : List UInt8}
    (written : emit limits input = .ok wire) : Readback limits input wire :=
  Proofs.Formats.Compression.Lz4Frame.Multi.Writer.Compress.emit_readback written

/-- A carrier's measured frame has the same exact readback guarantee. -/
theorem emitPrepared_readback {limits : Limits} {input : ByteArray} {plan : Prepared input}
    {wire : List UInt8} (written : emitPrepared limits plan = .ok wire) :
    Readback limits input wire :=
  Proofs.Formats.Compression.Lz4Frame.Multi.Writer.Compress.emitPrepared_readback written

theorem emit_wire {limits : Limits} {input : ByteArray} {wire : List UInt8}
    (written : emit limits input = .ok wire) :
    work input.size wire.length ≤ limits.workLimit ∧
    Multi.CountedWire (readerBounds limits input.size wire.length) wire
      (blockCount input.size) input.data.toList :=
  Proofs.Formats.Compression.Lz4Frame.Multi.Writer.Compress.emit_wire written

/-- A stored block supplies its original bytes. A compressed block has the
raw LZ4 denotation with empty history. -/
theorem BlockWire.output {header : Header} {block : Block} {source : List UInt8}
    (checked : BlockWire header block source) : block.Output source :=
  Proofs.Formats.Compression.Lz4Frame.Multi.Writer.Compress.block_output checked

/-- The original physical blocks expand to the ordered source cuts. -/
theorem BlocksWire.reconstruct {header : Header} {blocks : List Block} {source : List UInt8}
    (checked : BlocksWire header blocks source) :
    ∃ pieces, List.Forall₂ (fun block piece => BlockWire header block piece ∧ block.Output piece)
      blocks pieces ∧ pieces.flatten = source :=
  Proofs.Formats.Compression.Lz4Frame.Multi.Writer.Compress.reconstruct checked

/-- Locate a block by its physical prefix length after the header and its original source cut. -/
theorem BlocksWire.block_at {header : Header} {blocks : List Block} {source : List UInt8}
    (checked : BlocksWire header blocks source) {ordinal : Nat} {block : Block}
    (selected : blocks[ordinal]? = some block) :
    BlockWire header block ((source.drop (ordinal * blockSize)).take blockSize) ∧
    block.bytes.length = 4 + block.payload.length + (if bit header.flags 4 then 4 else 0) ∧
    ((blocks.flatMap Block.bytes).drop ((blocks.take ordinal).flatMap Block.bytes).length).take
      block.bytes.length = block.bytes :=
  Proofs.Formats.Compression.Lz4Frame.Multi.Writer.Compress.block_at checked selected

end Silmaril.Formats.Compression.Lz4Frame.Multi.Writer.Compress
