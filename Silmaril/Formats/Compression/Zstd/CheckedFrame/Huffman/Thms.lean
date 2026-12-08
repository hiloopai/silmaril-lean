module

public import Silmaril.Formats.Compression.Zstd.CheckedFrame.Huffman.Defs
import Silmaril.Proofs.Formats.Compression.Zstd.CheckedFrame.Huffman.Contracts
import Silmaril.Proofs.Formats.Compression.Zstd.CheckedFrame.Huffman.Unique
import Silmaril.Proofs.Formats.Compression.Zstd.CheckedFrame.Huffman.Complete
import Silmaril.Proofs.Formats.Compression.Zstd.CheckedFrame.Huffman.Bounded
import Silmaril.Formats.Compression.Zstd.CompressedBlock.Huffman.Thms

public section

namespace Silmaril.Formats.Compression.Zstd.CheckedFrame.Huffman

open Silmaril.Formats.Compression.Zstd.Huffman
open CompressedBlock.Huffman (State)

/-- Physical raw and RLE blocks preserve both tables and the repeat offsets. -/
theorem plain_state {profile : TreeDescription.Limits} {header : Header} {commands remaining : Nat}
    {prior : State profile} {first second third : UInt8} {bytes : List UInt8} {result : BlockResult profile}
    (kind : (BlockHeader.ofBytes first second third).kind ≠ 2)
    (wire : BlockWire header commands remaining prior (first :: second :: third :: bytes) result) :
    result.next.literals = prior.literals ∧ result.next.block.tables = prior.block.tables ∧
      result.next.block.history.offsets = prior.block.history.offsets :=
  Proofs.Formats.Compression.Zstd.CheckedFrame.Huffman.plain_state kind wire

/-- Every accepted block retains the last window of prior history and output. -/
theorem block_history {profile : TreeDescription.Limits} {header : Header} {commands remaining : Nat}
    {prior : State profile} {input : List UInt8} {result : BlockResult profile}
    (wire : BlockWire header commands remaining prior input result) :
    let joined := prior.block.history.recent.toList ++ result.bytes
    result.next.block.history.recent.toList = joined.drop (joined.length - header.windowSize) :=
  Proofs.Formats.Compression.Zstd.CheckedFrame.Huffman.block_history wire

/-- Dispatch consumes the exact block extent, fits its share of the frame
    budget, and hands off the accepted successor. -/
theorem readBlock_sound {profile : TreeDescription.Limits} {header : Header} {commands remaining : Nat}
    {prior : State profile} {input : List UInt8} {result : BlockResult profile}
    (valid : prior.block.Valid header.windowSize)
    (success : Internal.readBlock header commands remaining prior input = .ok result) :
    BlockWire header commands remaining prior input result ∧
      result.bytes.length ≤ remaining ∧ result.next.block.Valid header.windowSize :=
  Proofs.Formats.Compression.Zstd.CheckedFrame.Huffman.readBlock_sound valid success

/-- The block chain preserves wire order and stops at the first last flag. -/
theorem readBlocks_sound {profile : TreeDescription.Limits} {header : Header} {commands fuel remaining : Nat}
    {prior : State profile} {input trailer : List UInt8} {acc returned : List (List UInt8)}
    (valid : prior.block.Valid header.windowSize)
    (success : Internal.readBlocks header commands fuel remaining prior input acc = .ok (returned, trailer)) :
    ∃ chunks final, BlocksWire header commands remaining prior input chunks trailer final ∧
      chunks.flatten.length ≤ remaining ∧ returned = acc.reverse ++ chunks ∧ final.block.Valid header.windowSize :=
  Proofs.Formats.Compression.Zstd.CheckedFrame.Huffman.readBlocks_sound valid success

/-- One complete bounded frame, including the exact stateful block chain,
    optional declared content size and verified checksum trailer. -/
theorem decode_sound {limits : Limits} {input output : List UInt8}
    (success : decode limits input = .ok output) :
    ∃ header, FrameWire limits input output header ∧ input.length ≤ limits.frame.input ∧
      output.length ≤ limits.frame.output ∧ header.windowSize ≤ limits.frame.window :=
  Proofs.Formats.Compression.Zstd.CheckedFrame.Huffman.decode_sound success

/-- A raw or RLE block (kind 0 or 1) at a given input fixes its last flag,
output and remainder. -/
theorem plainBlock_unique {header : Header} {first second third : UInt8} {body : List UInt8}
    {last last' : Bool} {out out' rest rest' : List UInt8}
    (plain : (BlockHeader.ofBytes first second third).kind ≠ 2)
    (wire : CheckedFrame.BlockWire header (first :: second :: third :: body) last out rest)
    (wire' : CheckedFrame.BlockWire header (first :: second :: third :: body) last' out' rest') :
    last = last' ∧ out = out' ∧ rest = rest' :=
  Proofs.Formats.Compression.Zstd.CheckedFrame.Huffman.Unique.checkedBlock_unique plain wire wire'

/-- Conditional frame determinacy: if single compressed blocks are
determinate (`Task.CompressedBlockDeterminate`, open), then the limits and the
input bytes fix the frame's output and header. The magic, header parse, block
chain with its rolling state and residual budget, raw and RLE blocks, and the
trailer are proved here, unconditionally. -/
theorem FrameWire.unique_of {limits : Limits}
    (determinate : Task.CompressedBlockDeterminate limits.tree) {input output output' : List UInt8}
    {header header' : Header} (wire : FrameWire limits input output header)
    (wire' : FrameWire limits input output' header') : output = output' ∧ header = header' :=
  Proofs.Formats.Compression.Zstd.CheckedFrame.Huffman.Unique.frameWire_unique determinate wire
    wire'

/-- The compressed-block obligation holds for every tree profile. -/
theorem Task.compressedBlockDeterminate (profile : TreeDescription.Limits) :
    Task.CompressedBlockDeterminate profile :=
  fun _ _ _ _ _ wire wire' => CompressedBlock.Huffman.BlockWire.unique wire wire'

/-- A dictionary-free Huffman frame's output and header are determined by the
limits and the input bytes. -/
theorem FrameWire.unique {limits : Limits} {input output output' : List UInt8}
    {header header' : Header} (wire : FrameWire limits input output header)
    (wire' : FrameWire limits input output' header') : output = output' ∧ header = header' :=
  FrameWire.unique_of (Task.compressedBlockDeterminate limits.tree) wire wire'

/-- A raw or RLE block of the relation, within the output budget, is read by
the plain-block reader with its last flag, output and remainder. -/
theorem plainBlock_complete {header : Header} {remaining : Nat} {first second third : UInt8}
    {body : List UInt8} {last : Bool} {out rest : List UInt8}
    (plain : (BlockHeader.ofBytes first second third).kind ≠ 2)
    (wire : CheckedFrame.BlockWire header (first :: second :: third :: body) last out rest)
    (budget : out.length ≤ remaining) :
    CheckedFrame.Internal.readBlock header remaining (first :: second :: third :: body) =
      .ok (last, out, rest) :=
  Proofs.Formats.Compression.Zstd.CheckedFrame.Huffman.Complete.plainBlock_complete plain wire
    budget

/-- Conditional frame-reader completeness. If the compressed-block reader is
complete (`Task.CompressedBlockComplete`, open), the frame reader accepts
every frame of the relation and returns its output, under two reader bounds
that `FrameWire` does not mention: the frame input limit and the window
limit. The magic, header, block chain (with fuel `input.length / 3`), raw and
RLE blocks, output concatenation, content size and checksum trailer are
proved here, unconditionally. -/
theorem decode_complete_of {limits : Limits}
    (complete : Task.CompressedBlockComplete limits.tree) {input output : List UInt8}
    {header : Header} (wire : FrameWire limits input output header)
    (inputBound : input.length ≤ limits.frame.input)
    (windowBound : header.windowSize ≤ limits.frame.window) :
    decode limits input = .ok output :=
  Proofs.Formats.Compression.Zstd.CheckedFrame.Huffman.Complete.decode_complete complete wire
    inputBound windowBound

/-- Frame-reader completeness on the dictionary-free Huffman profile, with no
compressed-block hypothesis. The reader accepts every frame of the relation
and returns its output, under the two reader bounds that `FrameWire` does not
mention: the frame input limit and the window limit.

Along the block chain, every prior state has history within the frame window
and valid repeat offsets. That invariant starts at the dictionary-free
initial state and is preserved by raw, RLE and compressed blocks. Together
with the per-block output bound in `BlockWire` and the block-size bound, it
discharges the premises of `CompressedBlock.compressedBlockCompleteBounded`. -/
theorem decode_complete {limits : Limits} {input output : List UInt8} {header : Header}
    (wire : FrameWire limits input output header)
    (inputBound : input.length ≤ limits.frame.input)
    (windowBound : header.windowSize ≤ limits.frame.window) :
    decode limits input = .ok output :=
  Proofs.Formats.Compression.Zstd.CheckedFrame.Huffman.Bounded.decode_complete wire inputBound
    windowBound

end Silmaril.Formats.Compression.Zstd.CheckedFrame.Huffman
